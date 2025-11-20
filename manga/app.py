import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext, ttk
from PIL import Image, ImageTk, ImageDraw, ImageFont
import pytesseract
import cv2
import numpy as np
from deep_translator import GoogleTranslator
import random
import os
import threading
import fitz  # PyMuPDF
from gtts import gTTS
import pygame
import io
import tempfile
import webbrowser
import json
import re
try:
    from manga_ocr import MangaOcr
    HAS_MANGA_OCR = True
except ImportError:
    HAS_MANGA_OCR = False

import google.generativeai as genai

# --- Configuration ---
CONFIG_FILE = "tesseract_config.txt"
AI_KEY_FILE = "gemini_key.txt"

def load_tesseract_path():
    if os.path.exists(CONFIG_FILE):
        with open(CONFIG_FILE, "r") as f:
            path = f.read().strip()
            if os.path.exists(path):
                return path
    return None

def save_tesseract_path(path):
    with open(CONFIG_FILE, "w") as f:
        f.write(path)

def load_ai_key():
    if os.path.exists(AI_KEY_FILE):
        with open(AI_KEY_FILE, "r") as f:
            return f.read().strip()
    return None

def save_ai_key(key):
    with open(AI_KEY_FILE, "w") as f:
        f.write(key)

def clean_ocr_text(text):
    """
    Cleans OCR text by removing noise, joining broken lines, and fixing common issues.
    """
    if not text: return ""
    
    # Remove single characters that are likely noise (e.g. "|", "f", "J") if they are the ONLY text
    # But keep "I" or "A"
    if len(text) == 1 and text.lower() not in ['i', 'a']:
        return ""
        
    # Join hyphenated words at end of line (basic)
    text = text.replace('-\n', '')
    
    # Replace newlines with spaces
    text = text.replace('\n', ' ')
    
    # Remove multiple spaces
    text = re.sub(r'\s+', ' ', text).strip()
    
    # Remove leading/trailing special chars that might be noise
    text = text.strip('|\\/_.,-')
    
    return text

def clean_text_for_puzzle(text):
    """
    Cleans text for word bank generation:
    1. Attach orphaned ? and ! to previous word.
    2. Remove unwanted punctuation (.,;:"'-_=+<>$%^&*()[]).
    3. Keep ? and !.
    """
    if not text: return []
    
    # 1. Attach orphaned ? and ! (e.g. "Gì ?" -> "Gì?")
    # Look for space followed by one or more ? or !
    text = re.sub(r'\s+([?!]+)', r'\1', text)
    
    # 2. Remove unwanted punctuation
    # Keep alphanumeric, spaces, and ?!
    # We can use a blacklist approach
    # Remove: . , ; : " ' - _ = + < > $ % ^ & * ( ) [ ] { } / \ |
    text = re.sub(r'[.,;:"\'\-_=+<>$%^&*()\[\]{}/\\|]', '', text)
    
    # 3. Normalize spaces
    text = re.sub(r'\s+', ' ', text).strip()
    
    # 4. Split
    words = text.split()
    return words

# Search for Tesseract in common locations
possible_paths = [
    r'C:\Program Files\Tesseract-OCR\tesseract.exe',
    r'C:\Program Files (x86)\Tesseract-OCR\tesseract.exe',
    os.path.expanduser(r'~\AppData\Local\Tesseract-OCR\tesseract.exe'),
    os.path.expanduser(r'~\AppData\Local\Programs\Tesseract-OCR\tesseract.exe')
]

TESSERACT_PATH = load_tesseract_path()
GEMINI_API_KEY = load_ai_key()

if GEMINI_API_KEY:
    genai.configure(api_key=GEMINI_API_KEY)

if not TESSERACT_PATH:
    for p in possible_paths:
        if os.path.exists(p):
            TESSERACT_PATH = p
            break

if TESSERACT_PATH:
    pytesseract.pytesseract.tesseract_cmd = TESSERACT_PATH
else:
    # Fallback to default 'tesseract' command if in PATH
    pass

# Initialize pygame mixer for audio
pygame.mixer.init()

# --- Colors & Styles ---
COLOR_BG = "#131F24"       # Dark background
COLOR_PANEL = "#131F24"
COLOR_BTN_DEFAULT = "#2B3A42" # Dark button (unselected)
COLOR_BTN_TEXT = "#FFFFFF"
COLOR_BTN_PRIMARY = "#58CC02" # Green (Check)
COLOR_BTN_SECONDARY = "#1CB0F6" # Blue (Action)
COLOR_BUBBLE = "#2B3A42"
FONT_MAIN = ("Arial", 12, "bold")
FONT_BUBBLE = ("Arial", 14)

class TextBlock:
    def __init__(self, x, y, w, h, text):
        self.x = x
        self.y = y
        self.w = w
        self.h = h
        self.original_text = text
        self.translated_text = ""
        self.shuffled_words = []
        self.correct_words = []
        self.is_solved = False
        self.idioms = [] # List of dicts: {'phrase': '...', 'meaning': '...'}
        self.page_index = -1 # Track which page this belongs to

    def to_dict(self):
        return {
            'x': self.x, 'y': self.y, 'w': self.w, 'h': self.h,
            'original_text': self.original_text,
            'translated_text': self.translated_text,
            'idioms': self.idioms,
            'is_solved': self.is_solved,
            'page_index': self.page_index
        }

    @staticmethod
    def from_dict(data):
        block = TextBlock(data['x'], data['y'], data['w'], data['h'], data['original_text'])
        block.translated_text = data.get('translated_text', "")
        block.idioms = data.get('idioms', [])
        block.is_solved = data.get('is_solved', False)
        block.page_index = data.get('page_index', -1)
        
        # Re-init puzzle state if needed
        if block.translated_text:
             # Clean tokenization logic duplicated here or just re-run when needed
             # For simplicity, we won't re-shuffle here, just let the app handle it when clicked
             pass
        return block

class DraggableTile(tk.Label):
    def __init__(self, parent, text, index, source_type, app, **kwargs):
        super().__init__(parent, text=text, **kwargs)
        self.text_val = text
        self.index = index
        self.source_type = source_type # 'bank' or 'answer'
        self.app = app
        
        self.bind("<Button-1>", self.on_drag_start)
        self.bind("<B1-Motion>", self.on_drag_motion)
        self.bind("<ButtonRelease-1>", self.on_drag_end)
        self.bind("<Button-3>", self.on_right_click) # Right click to quick move
        
        self._drag_data = {"x": 0, "y": 0, "item": None}

    def on_drag_start(self, event):
        self._drag_data["item"] = self
        self._drag_data["x"] = event.x
        self._drag_data["y"] = event.y
        self._drag_data["start_x"] = event.x_root
        self._drag_data["start_y"] = event.y_root
        
        # Create ghost
        self.ghost = tk.Toplevel(self.app.root)
        self.ghost.overrideredirect(True)
        self.ghost.attributes('-alpha', 0.7)
        self.ghost.attributes('-topmost', True)
        
        lbl = tk.Label(self.ghost, text=self.text_val, font=self.cget("font"), 
                       bg=self.cget("bg"), fg=self.cget("fg"), padx=5, pady=2, relief=tk.SOLID, bd=1)
        lbl.pack()
        
        x = self.winfo_rootx()
        y = self.winfo_rooty()
        self.ghost.geometry(f"+{x}+{y}")

    def on_drag_motion(self, event):
        if not hasattr(self, 'ghost'): return
        x = event.x_root - self._drag_data["x"]
        y = event.y_root - self._drag_data["y"]
        self.ghost.geometry(f"+{x}+{y}")

    def on_drag_end(self, event):
        if hasattr(self, 'ghost'):
            self.ghost.destroy()
            del self.ghost
            
        # Check if it was a click (minimal movement)
        start_x = self._drag_data.get("start_x", 0)
        start_y = self._drag_data.get("start_y", 0)
        if abs(event.x_root - start_x) < 5 and abs(event.y_root - start_y) < 5:
            # It's a click!
            if self.source_type == 'bank':
                self.app.move_to_answer(self.index)
            else:
                self.app.remove_from_answer(self.index)
            return

        # Check drop target
        x_root, y_root = event.x_root, event.y_root
        
        # Check if dropped in Answer Frame
        ans_x = self.app.answer_frame.winfo_rootx()
        ans_y = self.app.answer_frame.winfo_rooty()
        ans_w = self.app.answer_frame.winfo_width()
        ans_h = self.app.answer_frame.winfo_height()
        
        if ans_x <= x_root <= ans_x + ans_w and ans_y <= y_root <= ans_y + ans_h:
            # Calculate insertion index
            insert_idx = len(self.app.current_puzzle_state['answer']) # Default append
            
            # Iterate through children to find position
            # This is a bit hacky with grid, but we can check x coordinates of children
            children = self.app.answer_frame.winfo_children()
            for i, child in enumerate(children):
                if not isinstance(child, DraggableTile): continue
                cx = child.winfo_rootx() + child.winfo_width() / 2
                cy = child.winfo_rooty() + child.winfo_height() / 2
                
                # Simple check: if we are to the left of this child
                if x_root < cx and abs(y_root - cy) < 30: # Same row approx
                    insert_idx = i
                    break
            
            self.app.handle_drop(self.source_type, self.index, 'answer', insert_idx)
            return

        # Check if dropped in Word Bank
        bank_x = self.app.word_bank_frame.winfo_rootx()
        bank_y = self.app.word_bank_frame.winfo_rooty()
        bank_w = self.app.word_bank_frame.winfo_width()
        bank_h = self.app.word_bank_frame.winfo_height()
        
        if bank_x <= x_root <= bank_x + bank_w and bank_y <= y_root <= bank_y + bank_h:
            self.app.handle_drop(self.source_type, self.index, 'bank', -1)
            return
            
        # If dropped nowhere, just return to source (do nothing)

    def on_right_click(self, event):
        # Quick move logic (same as old click)
        if self.source_type == 'bank':
            self.app.move_to_answer(self.index)
        else:
            self.app.remove_from_answer(self.index)

class MangaGameApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Manga Language Game (AI Powered)")
        self.root.geometry("1200x800")
        self.root.configure(bg=COLOR_BG)

        # State
        self.pdf_doc = None
        self.current_page_index = 0
        self.current_image = None 
        self.original_page_image = None
        self.current_cv_image = None
        self.text_blocks = []
        self.current_block_index = -1
        self.view_mode = 1 # 1 = Single, 2 = Double (Vertical)
        
        self.current_puzzle_state = {'available': [], 'answer': []}
        
        self.mocr = None
        self.ocr_language = tk.StringVar(value="English") # English, Japanese
        
        self.pages_map = [] # List of dicts: {'id': i, 'y': start_y, 'h': height, 'image': pil_img, 'cv_image': cv_img}
        
        # Typing Buffer
        self.key_buffer = ""
        self.last_key_time = 0

        self._setup_menu()
        self._setup_ui()
        
        # Lazy load MangaOCR in background if available
        if HAS_MANGA_OCR:
            threading.Thread(target=self.init_manga_ocr, daemon=True).start()

        # Keyboard shortcuts
        self.root.bind_all("<Key>", self.on_key_press)
        self.root.focus_force()

    def _setup_menu(self):
        menubar = tk.Menu(self.root)
        self.root.config(menu=menubar)
        
        file_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="File", menu=file_menu)
        file_menu.add_command(label="Open PDF", command=self.open_pdf)
        file_menu.add_separator()
        file_menu.add_command(label="Save Translations...", command=self.save_translations)
        file_menu.add_command(label="Load Translations...", command=self.load_translations)
        file_menu.add_separator()
        file_menu.add_command(label="Export Image...", command=self.export_image)
        file_menu.add_separator()
        file_menu.add_command(label="Exit", command=self.root.quit)

    def init_manga_ocr(self):
        try:
            print("Loading MangaOCR model...")
            self.mocr = MangaOcr()
            print("MangaOCR loaded!")
        except Exception as e:
            print(f"Failed to load MangaOCR: {e}")

    def _setup_ui(self):
        # Main Split: Left (Image) | Right (Game)
        main_pane = tk.PanedWindow(self.root, orient=tk.HORIZONTAL, bg=COLOR_BG, sashwidth=5)
        main_pane.pack(fill=tk.BOTH, expand=True)

        # --- Left Frame: Image Viewer ---
        self.image_frame = tk.Frame(main_pane, bg="#000000")
        main_pane.add(self.image_frame, minsize=600)
        
        self.canvas = tk.Canvas(self.image_frame, bg="#000000", highlightthickness=0)
        self.canvas.pack(fill=tk.BOTH, expand=True)
        
        # Scrollbars
        h_bar = tk.Scrollbar(self.image_frame, orient=tk.HORIZONTAL, command=self.canvas.xview)
        h_bar.pack(side=tk.BOTTOM, fill=tk.X)
        v_bar = tk.Scrollbar(self.image_frame, orient=tk.VERTICAL, command=self.canvas.yview)
        v_bar.pack(side=tk.RIGHT, fill=tk.Y)
        self.canvas.configure(xscrollcommand=h_bar.set, yscrollcommand=v_bar.set)
        
        # Bind Mouse Wheel for scrolling
        self.canvas.bind_all("<MouseWheel>", self._on_mousewheel) # Windows
        self.canvas.bind_all("<Button-4>", self._on_mousewheel)   # Linux Scroll Up
        self.canvas.bind_all("<Button-5>", self._on_mousewheel)   # Linux Scroll Down

        # --- Right Frame: Game Controls (Dark Theme) ---
        self.game_frame = tk.Frame(main_pane, bg=COLOR_BG, padx=20, pady=20)
        main_pane.add(self.game_frame, minsize=450)

        # 1. Top Navigation (Page Controls)
        nav_frame = tk.Frame(self.game_frame, bg=COLOR_BG)
        nav_frame.pack(fill=tk.X, pady=(0, 20))
        
        # Removed Open PDF button since it's in Menu now, but keeping it for convenience is fine.
        # Let's keep it.
        tk.Button(nav_frame, text="📂 Open PDF", command=self.open_pdf, 
                  bg=COLOR_BTN_SECONDARY, fg="white", font=("Arial", 10, "bold"), relief=tk.FLAT).pack(side=tk.LEFT)
        
        tk.Button(nav_frame, text="💾 Save Image", command=self.export_image, 
                  bg=COLOR_BTN_DEFAULT, fg="white", font=("Arial", 10), relief=tk.FLAT).pack(side=tk.LEFT, padx=5)
        
        self.lbl_page = tk.Label(nav_frame, text="Loaded: 0 pages", bg=COLOR_BG, fg="gray", font=("Arial", 10))
        self.lbl_page.pack(side=tk.LEFT, padx=15)
        
        # AI Key Button
        tk.Button(nav_frame, text="🔑 AI Key", command=self.configure_ai_key, 
                  bg=COLOR_BTN_DEFAULT, fg="yellow", font=("Arial", 10, "bold"), relief=tk.FLAT).pack(side=tk.RIGHT, padx=5)
        
        # Manual Select Button
        tk.Button(nav_frame, text="✂️ Chọn vùng", command=self.activate_manual_select, 
                  bg=COLOR_BTN_SECONDARY, fg="white", font=("Arial", 10, "bold"), relief=tk.FLAT).pack(side=tk.RIGHT, padx=5)

        # Language Selector
        lbl_lang = tk.Label(nav_frame, text="Lang:", bg=COLOR_BG, fg="gray", font=("Arial", 10))
        lbl_lang.pack(side=tk.RIGHT, padx=(10, 2))
        
        lang_combo = ttk.Combobox(nav_frame, textvariable=self.ocr_language, values=["English", "Japanese"], 
                                  state="readonly", width=8)
        lang_combo.pack(side=tk.RIGHT, padx=2)
        lang_combo.bind("<<ComboboxSelected>>", self.on_language_change)

        # 2. Character & Speech Bubble Area
        # Header "Dịch câu này"
        tk.Label(self.game_frame, text="Dịch câu này", bg=COLOR_BG, fg="white", font=("Arial", 16, "bold")).pack(anchor=tk.W, pady=(0, 10))

        bubble_container = tk.Frame(self.game_frame, bg=COLOR_BG)
        bubble_container.pack(fill=tk.X, pady=10)

        # Avatar (Placeholder)
        self.lbl_avatar = tk.Label(bubble_container, text="🤖", font=("Arial", 40), bg=COLOR_BG, fg="white")
        self.lbl_avatar.pack(side=tk.LEFT, anchor=tk.N)

        # Speech Bubble
        self.bubble_frame = tk.Frame(bubble_container, bg=COLOR_BUBBLE, padx=15, pady=15)
        self.bubble_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(10, 0))
        
        # Audio Button inside bubble
        self.btn_listen = tk.Button(self.bubble_frame, text="🔊", command=self.play_audio, 
                                    bg=COLOR_BTN_SECONDARY, fg="white", font=("Arial", 12), 
                                    relief=tk.FLAT, width=3, state=tk.DISABLED)
        self.btn_listen.pack(side=tk.LEFT, anchor=tk.NW)
        
        # English Text (Click to toggle translation) - Changed to Text widget for highlighting
        self.txt_instruction = tk.Text(self.bubble_frame, height=4, width=40, 
                                       bg=COLOR_BUBBLE, fg="white", font=FONT_BUBBLE, 
                                       wrap=tk.WORD, bd=0, highlightthickness=0, cursor="hand2")
        self.txt_instruction.pack(side=tk.LEFT, padx=10, fill=tk.BOTH, expand=True)
        
        # Configure tag for idioms
        self.txt_instruction.tag_config("idiom", foreground="#FFD700", underline=True) # Gold color
        
        # Tooltip Label (Initially hidden)
        self.lbl_tooltip = tk.Label(self.root, text="", bg="#FFFFE0", fg="black", relief=tk.SOLID, bd=1, font=("Arial", 10))
        
        # Bind click to toggle translation
        self.txt_instruction.bind("<Button-1>", self.toggle_bubble_text)
        self.bubble_frame.bind("<Button-1>", self.toggle_bubble_text)
        
        # Edit Button (Small pencil)
        self.btn_edit = tk.Button(self.bubble_frame, text="✏️", command=self.enable_edit_mode,
                                  bg=COLOR_BUBBLE, fg="gray", font=("Arial", 10), relief=tk.FLAT, bd=0)
        self.btn_edit.place(relx=1.0, rely=1.0, anchor=tk.SE, x=-5, y=-5)
        
        # Hint label
        tk.Label(self.bubble_frame, text="(Click to translate)", bg=COLOR_BUBBLE, fg="gray", font=("Arial", 8)).pack(side=tk.BOTTOM, anchor=tk.SW)

        # 3. Answer Area (Lines)
        tk.Label(self.game_frame, text="YOUR ANSWER:", bg=COLOR_BG, fg="gray", font=("Arial", 10, "bold")).pack(pady=(20, 5), anchor=tk.W)
        
        # Visual lines container - Use a Canvas to draw lines
        self.answer_frame = tk.Canvas(self.game_frame, bg=COLOR_BG, height=150, highlightthickness=0)
        self.answer_frame.pack(fill=tk.X, pady=5)
        
        # Draw 3 lines
        w = 400 # Approx width, will update on resize if needed but fixed is fine for now
        self.answer_frame.create_line(10, 50, 390, 50, fill="#2B3A42", width=2)
        self.answer_frame.create_line(10, 100, 390, 100, fill="#2B3A42", width=2)
        self.answer_frame.create_line(10, 140, 390, 140, fill="#2B3A42", width=2)

        # 4. Word Bank Area
        tk.Label(self.game_frame, text="WORD BANK:", bg=COLOR_BG, fg="gray", font=("Arial", 10, "bold")).pack(pady=(20, 5), anchor=tk.W)
        self.word_bank_frame = tk.Frame(self.game_frame, bg=COLOR_BG)
        self.word_bank_frame.pack(fill=tk.X, pady=10)

        # 5. Bottom Actions
        action_frame = tk.Frame(self.game_frame, bg=COLOR_BG, pady=20)
        action_frame.pack(side=tk.BOTTOM, fill=tk.X)

        self.btn_check = tk.Button(action_frame, text="CHECK ANSWER", command=self.check_answer, 
                                   bg=COLOR_BTN_PRIMARY, fg="white", font=("Arial", 14, "bold"), 
                                   relief=tk.FLAT, pady=10)
        self.btn_check.pack(fill=tk.X)

        sub_action_frame = tk.Frame(action_frame, bg=COLOR_BG)
        sub_action_frame.pack(fill=tk.X, pady=10)
        
        tk.Button(sub_action_frame, text="SKIP", command=self.next_block, 
                  bg=COLOR_BTN_DEFAULT, fg="white", font=("Arial", 10, "bold"), relief=tk.FLAT).pack(side=tk.LEFT)
        
        tk.Button(sub_action_frame, text="RESET", command=self.reset_current_puzzle, 
                  bg=COLOR_BTN_DEFAULT, fg="white", font=("Arial", 10, "bold"), relief=tk.FLAT).pack(side=tk.RIGHT)

        self.status_lbl = tk.Label(action_frame, text="Ready", bg=COLOR_BG, fg="#58CC02", font=("Arial", 12, "bold"))
        self.status_lbl.pack(pady=5)
        
        # Canvas Events
        self.canvas.bind("<ButtonPress-1>", self.on_canvas_press)
        self.canvas.bind("<B1-Motion>", self.on_canvas_drag)
        self.canvas.bind("<ButtonRelease-1>", self.on_canvas_release)
        
        self.is_selecting = False
        self.start_x = 0
        self.start_y = 0
        self.rect_id = None

        self.start_x = 0
        self.start_y = 0
        self.rect_id = None

    def on_language_change(self, event):
        lang = self.ocr_language.get()
        if lang == "Japanese" and HAS_MANGA_OCR and self.mocr is None:
             # Trigger load if not already loaded
             pass # It loads on startup anyway
        print(f"Language switched to {lang}")

    def enable_edit_mode(self):
        if self.current_block_index < 0: return
        self.txt_instruction.config(state=tk.NORMAL, bg="#3E4C54")
        self.txt_instruction.focus_set()
        # Unbind toggle while editing
        self.txt_instruction.unbind("<Button-1>")
        
        # Add Save button overlay? Or just save on focus out?
        # Let's add a temporary Save button
        self.btn_save_edit = tk.Button(self.bubble_frame, text="💾", command=self.save_edit_text,
                                       bg=COLOR_BTN_PRIMARY, fg="white", font=("Arial", 10))
        self.btn_save_edit.place(relx=1.0, rely=1.0, anchor=tk.SE, x=-30, y=-5)

    def save_edit_text(self):
        new_text = self.txt_instruction.get("1.0", "end-1c").strip()
        if self.current_block_index >= 0:
            block = self.text_blocks[self.current_block_index]
            block.original_text = new_text
            # Re-translate
            threading.Thread(target=self.translate_block, args=(block,)).start()
            
        self.txt_instruction.config(state=tk.DISABLED, bg=COLOR_BUBBLE)
        self.txt_instruction.bind("<Button-1>", self.toggle_bubble_text)
        if hasattr(self, 'btn_save_edit'):
            self.btn_save_edit.destroy()

    def _on_mousewheel(self, event):
        if self.canvas.winfo_exists():
            # Windows
            if event.delta:
                self.canvas.yview_scroll(int(-1*(event.delta/120)), "units")
            # Linux
            elif event.num == 4:
                self.canvas.yview_scroll(-1, "units")
            elif event.num == 5:
                self.canvas.yview_scroll(1, "units")

    def toggle_view_mode(self):
        if self.view_mode == 1:
            self.view_mode = 2
            self.btn_view_mode.config(text="View: 2 Pages")
        else:
            self.view_mode = 1
            self.btn_view_mode.config(text="View: 1 Page")
        
        # Reload current page to apply
        self.load_page(self.current_page_index)

    def open_pdf(self):
        path = filedialog.askopenfilename(filetypes=[("PDF Files", "*.pdf")])
        if path:
            try:
                self.pdf_doc = fitz.open(path)
                threading.Thread(target=self.load_all_pages).start()
            except Exception as e:
                messagebox.showerror("Error", f"Failed to open PDF: {e}")

    def load_all_pages(self):
        if not self.pdf_doc: return
        
        self.root.after(0, lambda: self.status_lbl.config(text="Loading all pages...", fg="yellow"))
        self.pages_map = []
        self.text_blocks = []
        self.canvas.delete("all")
        
        current_y = 0
        total_pages = len(self.pdf_doc)
        
        # Limit to avoid crash? Let's try loading all but maybe downscale if huge?
        # For now, standard 2x zoom
        
        for i in range(total_pages):
            try:
                page = self.pdf_doc.load_page(i)
                pix = page.get_pixmap(matrix=fitz.Matrix(1.5, 1.5)) # Reduced zoom slightly for performance
                img = Image.open(io.BytesIO(pix.tobytes("png"))).convert("RGB")
                cv_img = cv2.cvtColor(np.array(img), cv2.COLOR_RGB2BGR)
                
                self.pages_map.append({
                    'id': i,
                    'y': current_y,
                    'h': img.height,
                    'w': img.width,
                    'image': img,
                    'cv_image': cv_img,
                    'tk_image': ImageTk.PhotoImage(img) # Keep ref
                })
                
                # Draw on canvas immediately (in main thread)
                # We need to pass data to main thread or use after
                # But ImageTk must be created in main thread usually? 
                # Actually it's safer to do UI updates in main.
                
                # Let's just collect data here and draw in batches or one by one?
                # Doing it all in thread might crash TK.
                pass
            except Exception as e:
                print(f"Error loading page {i}: {e}")
                
            current_y += img.height
            
            # Update progress
            if i % 5 == 0:
                 self.root.after(0, lambda idx=i: self.lbl_page.config(text=f"Loading... {idx}/{total_pages}"))

        self.root.after(0, self.finalize_loading)

    def finalize_loading(self):
        current_y = 0
        max_w = 0
        
        for p in self.pages_map:
            # Re-create PhotoImage in main thread to be safe
            p['tk_image'] = ImageTk.PhotoImage(p['image'])
            self.canvas.create_image(0, current_y, anchor=tk.NW, image=p['tk_image'], tags="bg")
            current_y += p['h']
            max_w = max(max_w, p['w'])
            
        self.canvas.config(scrollregion=(0, 0, max_w, current_y))
        self.lbl_page.config(text=f"Loaded: {len(self.pages_map)} pages")
        self.status_lbl.config(text="Ready. Select text to translate.", fg="#58CC02")
        
        # Disable auto-analysis
        # threading.Thread(target=self.analyze_page).start() 

    def update_canvas_image(self):
        # Not used in continuous mode the same way
        pass

    def analyze_page(self):
        # Disabled for continuous mode
        pass

    def start_game_flow(self):
        pass

    def next_block(self):
        pass

    def highlight_block(self, block):
        self.canvas.delete("highlight")
        self.canvas.create_rectangle(
            block.x, block.y, block.x + block.w, block.y + block.h,
            outline="#58CC02", width=4, tags="highlight"
        )
        # Don't auto scroll in continuous mode unless requested
        # self.canvas.yview_moveto(block.y / total_height)

    def configure_ai_key(self):
        from tkinter import simpledialog
        key = simpledialog.askstring("Gemini API Key", "Enter your Google Gemini API Key:\n(Get one for free at aistudio.google.com)")
        if key:
            save_ai_key(key)
            global GEMINI_API_KEY
            GEMINI_API_KEY = key
            genai.configure(api_key=GEMINI_API_KEY)
            messagebox.showinfo("Success", "AI Key saved! Future translations will use Gemini.")

    def translate_block(self, block):
        try:
            self.root.after(0, lambda: self.status_lbl.config(text="Translating...", fg="yellow"))
            
            translated_text = ""
            
            # Try Gemini first if key exists
            if GEMINI_API_KEY:
                try:
                    model = genai.GenerativeModel('gemini-1.5-flash')
                    # Improved prompt for natural manga translation with JSON output
                    prompt = (f"You are a professional manga translator. Translate the following text to natural, fluent Vietnamese.\n"
                              f"Context: Manga/Comic dialogue.\n"
                              f"Rules:\n"
                              f"1. The input text may have OCR errors (e.g. 'HAPPENEO' -> 'HAPPENED'). Please infer the correct English text.\n"
                              f"2. Translate idioms/slang by meaning, not literally.\n"
                              f"3. Keep the tone consistent with the character.\n"
                              f"Return ONLY a JSON object with this format:\n"
                              f"{{\n"
                              f"  \"corrected_text\": \"<Corrected English text>\",\n"
                              f"  \"translation\": \"<Vietnamese translation>\",\n"
                              f"  \"idioms\": [ {{\"phrase\": \"<English idiom>\", \"meaning\": \"<Vietnamese meaning>\"}} ]\n"
                              f"}}\n"
                              f"Text: '{block.original_text}'")
                    
                    response = model.generate_content(prompt)
                    if response.text:
                        raw_text = response.text.strip()
                        # Clean up markdown code blocks if present
                        if raw_text.startswith("```json"):
                            raw_text = raw_text[7:]
                        if raw_text.endswith("```"):
                            raw_text = raw_text[:-3]
                        
                        try:
                            data = json.loads(raw_text.strip())
                            translated_text = data.get("translation", "")
                            block.idioms = data.get("idioms", [])
                            
                            # Update original text with corrected version if available
                            corrected = data.get("corrected_text", "")
                            if corrected and len(corrected) > 3:
                                block.original_text = corrected
                                # Update UI immediately if this block is showing
                                if self.current_block_index >= 0 and self.text_blocks[self.current_block_index] == block:
                                    self.root.after(0, lambda: self.setup_puzzle(block))
                                    
                        except json.JSONDecodeError:
                            print("JSON Parse Error, falling back to raw text")
                            translated_text = raw_text # Fallback if not JSON
                            
                except Exception as ai_e:
                    print(f"Gemini Error: {ai_e}")
                    # Fallback to standard
            
            # Fallback or if no key
            if not translated_text:
                trans = GoogleTranslator(source='auto', target='vi').translate(block.original_text)
                translated_text = trans
            
            block.translated_text = translated_text
            
            # Simple tokenization for puzzle
            # Use smart cleaning logic
            words = clean_text_for_puzzle(block.translated_text)
            
            # Fallback if empty
            if not words:
                words = [w for w in block.translated_text.split() if w.strip()]
            
            block.correct_words = words
            
            shuffled = words.copy()
            random.shuffle(shuffled)
            block.shuffled_words = shuffled
            
            self.root.after(0, lambda: self.setup_puzzle(block))
        except Exception as e:
            print(f"Translation error: {e}")
            self.root.after(0, lambda: self.next_block())

    def activate_manual_select(self):
        """Enable manual rectangular selection mode on the canvas."""
        self.is_selecting = True
        try:
            self.canvas.config(cursor="cross")
        except Exception:
            pass
        self.status_lbl.config(text="Draw a box around text...", fg="yellow")

    def on_canvas_press(self, event):
        if not self.is_selecting: return
        self.start_x = self.canvas.canvasx(event.x)
        self.start_y = self.canvas.canvasy(event.y)
        if self.rect_id:
            self.canvas.delete(self.rect_id)
        self.rect_id = self.canvas.create_rectangle(self.start_x, self.start_y, self.start_x, self.start_y, outline="red", width=2)

    def on_canvas_drag(self, event):
        if not self.is_selecting or not self.rect_id: return
        cur_x = self.canvas.canvasx(event.x)
        cur_y = self.canvas.canvasy(event.y)
        self.canvas.coords(self.rect_id, self.start_x, self.start_y, cur_x, cur_y)

    def on_canvas_release(self, event):
        if not self.is_selecting or not self.rect_id: return
        self.is_selecting = False
        self.canvas.config(cursor="")
        
        cur_x = self.canvas.canvasx(event.x)
        cur_y = self.canvas.canvasy(event.y)
        
        x1 = min(self.start_x, cur_x)
        y1 = min(self.start_y, cur_y)
        x2 = max(self.start_x, cur_x)
        y2 = max(self.start_y, cur_y)
        
        # Convert to image coordinates
        # Assuming canvas image is at 0,0
        # We need to handle scaling if we added zoom later, but for now 1:1 with tk_img
        
        w = x2 - x1
        h = y2 - y1
        
        if w < 10 or h < 10:
            self.status_lbl.config(text="Selection too small", fg="red")
            return
            
        self.status_lbl.config(text="Processing selection...", fg="yellow")
        
        # Crop from current_cv_image
        try:
            x, y, w, h = int(x1), int(y1), int(w), int(h)
            
            # Find which page this belongs to
            target_page = None
            # Check center point
            cy = y + h/2
            
            for p in self.pages_map:
                if p['y'] <= cy < p['y'] + p['h']:
                    target_page = p
                    break
            
            if not target_page:
                self.status_lbl.config(text="Selection out of bounds", fg="red")
                return
                
            # Calculate relative coordinates
            rel_y = int(y - target_page['y'])
            
            # Ensure bounds
            rel_y = max(0, rel_y)
            h = min(h, target_page['h'] - rel_y)
            
            roi = target_page['cv_image'][rel_y:rel_y+h, x:x+w]
            
            # OCR on ROI
            text = ""
            lang = self.ocr_language.get()
            
            if lang == "Japanese" and HAS_MANGA_OCR and self.mocr:
                try:
                    # MangaOCR expects PIL Image
                    pil_roi = Image.fromarray(cv2.cvtColor(roi, cv2.COLOR_BGR2RGB))
                    text = self.mocr(pil_roi)
                except Exception as e:
                    print(f"MangaOCR failed: {e}")
            
            if not text:
                # Fallback to Tesseract (English/Korean/etc)
                # Use psm 6 for block of text
                config = '--psm 6'
                if lang == "Japanese": config += ' -l jpn' # If user selected Japanese but MangaOCR failed
                
                gray = cv2.cvtColor(roi, cv2.COLOR_BGR2GRAY)
                text = pytesseract.image_to_string(gray, config=config).strip()
            
            # Clean text
            text = clean_ocr_text(text)
            
            if not text:
                self.status_lbl.config(text="No text found in selection", fg="red")
                return
                
            # Create a new block for this (Global coords)
            new_block = TextBlock(x, y, w, h, text)
            new_block.page_index = target_page['id']
            
            # Insert into text_blocks and select it
            self.text_blocks.append(new_block)
            self.current_block_index = len(self.text_blocks) - 1
            
            self.highlight_block(new_block)
            
            # Show OCR text immediately
            self.txt_instruction.config(state=tk.NORMAL)
            self.txt_instruction.delete("1.0", tk.END)
            self.txt_instruction.insert("1.0", new_block.original_text)
            self.txt_instruction.config(fg="white", state=tk.DISABLED)
            
            threading.Thread(target=self.translate_block, args=(new_block,)).start()
            
        except Exception as e:
            print(f"Manual select error: {e}")
            self.status_lbl.config(text="Error processing selection", fg="red")

    def toggle_bubble_text(self, event=None):
        if self.current_block_index < 0: return
        block = self.text_blocks[self.current_block_index]
        
        self.txt_instruction.config(state=tk.NORMAL)
        current_text = self.txt_instruction.get("1.0", "end-1c")
        
        if current_text == block.original_text:
            # Switch to Vietnamese
            self.txt_instruction.delete("1.0", tk.END)
            self.txt_instruction.insert("1.0", block.translated_text)
            self.txt_instruction.config(fg="#58CC02")
        else:
            # Switch to English (restore idioms)
            self.txt_instruction.delete("1.0", tk.END)
            self.txt_instruction.insert("1.0", block.original_text)
            self.txt_instruction.config(fg="white")
            
            # Re-apply idiom highlights
            for idiom in block.idioms:
                phrase = idiom.get('phrase', '')
                if phrase and phrase in block.original_text:
                    start_idx = "1.0"
                    while True:
                        pos = self.txt_instruction.search(phrase, start_idx, stopindex=tk.END)
                        if not pos: break
                        end_pos = f"{pos}+{len(phrase)}c"
                        self.txt_instruction.tag_add("idiom", pos, end_pos)
                        start_idx = end_pos
                        
        self.txt_instruction.config(state=tk.DISABLED)

    def setup_puzzle(self, block):
        self.current_puzzle_state = {
            'available': block.shuffled_words.copy(),
            'answer': []
        }
        
        # Update translation box - SHOW ORIGINAL TEXT (English)
        self.txt_instruction.config(state=tk.NORMAL)
        self.txt_instruction.delete("1.0", tk.END)
        self.txt_instruction.insert("1.0", block.original_text)
        self.txt_instruction.config(fg="white", state=tk.DISABLED)
        
        self.render_puzzle_state()
        self.status_lbl.config(text="Arrange the words to match the translation!", fg="yellow")

    def render_puzzle_state(self):
        # Clear frames
        for widget in self.word_bank_frame.winfo_children():
            widget.destroy()
        for widget in self.answer_frame.winfo_children():
            if isinstance(widget, DraggableTile):
                widget.destroy()

        # Render Available Words (Bank)
        # Use grid for wrapping
        r, c = 0, 0
        max_c = 4 # Columns per row
        
        for i, word in enumerate(self.current_puzzle_state['available']):
            tile = DraggableTile(self.word_bank_frame, text=word, index=i, source_type='bank', app=self,
                                 bg="white", fg="black", font=("Arial", 12), padx=10, pady=5, relief=tk.RAISED)
            tile.grid(row=r, column=c, padx=5, pady=5)
            c += 1
            if c >= max_c:
                c = 0
                r += 1

        # Render Answer Words
        # We place them manually or use grid? 
        # Let's use grid but we need to respect the lines we drew on canvas?
        # Actually, let's just place them in a flow layout on top of the canvas?
        # Or simpler: Just use a Frame ON TOP of the canvas or inside it?
        # The current answer_frame is a Canvas. We can use create_window to put widgets in it.
        
        # Clear canvas items that are windows
        # (We only want to remove tiles, not the lines)
        # Actually, let's just re-create the tiles as windows
        
        # Remove old windows
        # It's hard to track them unless we stored IDs. 
        # Simpler approach: Just clear everything and redraw lines?
        self.answer_frame.delete("all")
        
        # Redraw lines
        self.answer_frame.create_line(10, 50, 390, 50, fill="#2B3A42", width=2)
        self.answer_frame.create_line(10, 100, 390, 100, fill="#2B3A42", width=2)
        self.answer_frame.create_line(10, 140, 390, 140, fill="#2B3A42", width=2)
        
        x_start = 10
        y_start = 20 # First line y=50, so text at ~20-30
        x = x_start
        y = y_start
        
        line_height = 50
        max_w = 380
        
        for i, word in enumerate(self.current_puzzle_state['answer']):
            tile = DraggableTile(self.answer_frame, text=word, index=i, source_type='answer', app=self,
                                 bg="#1CB0F6", fg="white", font=("Arial", 12, "bold"), padx=10, pady=5, relief=tk.RAISED)
            
            # Calculate width
            tile.update_idletasks() # Needed? Maybe just estimate
            req_w = tile.winfo_reqwidth()
            
            if x + req_w > max_w:
                x = x_start
                y += line_height
                
            # Add to canvas
            self.answer_frame.create_window(x, y, window=tile, anchor=tk.NW)
            x += req_w + 10

    def handle_drop(self, source_type, index, target_type, insert_idx):
        state = self.current_puzzle_state
        
        word = ""
        if source_type == 'bank':
            if index < len(state['available']):
                word = state['available'].pop(index)
        else: # answer
            if index < len(state['answer']):
                word = state['answer'].pop(index)
                
        if not word: return
        
        if target_type == 'answer':
            # Insert at specific position
            if insert_idx == -1:
                state['answer'].append(word)
            else:
                # Clamp index
                insert_idx = max(0, min(insert_idx, len(state['answer'])))
                state['answer'].insert(insert_idx, word)
        else: # bank
            # Just append to available
            state['available'].append(word)
            
        self.render_puzzle_state()

    def move_to_answer(self, index):
        if index < len(self.current_puzzle_state['available']):
            word = self.current_puzzle_state['available'].pop(index)
            self.current_puzzle_state['answer'].append(word)
            self.render_puzzle_state()

    def remove_from_answer(self, index):
        if index < len(self.current_puzzle_state['answer']):
            word = self.current_puzzle_state['answer'].pop(index)
            self.current_puzzle_state['available'].append(word)
            self.render_puzzle_state()

    def check_answer(self):
        if self.current_block_index < 0: return
        
        block = self.text_blocks[self.current_block_index]
        user_ans = self.current_puzzle_state['answer']
        
        if user_ans == block.correct_words:
            self.status_lbl.config(text="CORRECT!", fg=COLOR_BTN_PRIMARY)
            # Play success sound?
            block.is_solved = True
            self.overlay_text_on_image(block)
            self.root.after(1000, self.next_block)
        else:
            self.status_lbl.config(text="Incorrect, try again.", fg="#FF4B4B")

    def reset_current_puzzle(self):
        """Reset the current puzzle to its initial shuffled state."""
        if self.current_block_index < 0 or self.current_block_index >= len(self.text_blocks):
            return
        block = self.text_blocks[self.current_block_index]
        # Rebuild shuffled words from correct_words
        try:
            words = block.correct_words if hasattr(block, 'correct_words') and block.correct_words else [w for w in block.translated_text.split() if w.strip()]
        except Exception:
            words = [w for w in (block.translated_text or '').split() if w.strip()]

        block.correct_words = words
        shuffled = words.copy()
        random.shuffle(shuffled)
        block.shuffled_words = shuffled

        self.current_puzzle_state = {'available': shuffled.copy(), 'answer': []}
        # Try to update UI if setup_puzzle exists
        if hasattr(self, 'setup_puzzle'):
            try:
                self.setup_puzzle(block)
            except Exception:
                pass

    def overlay_text_on_image(self, block):
        draw = ImageDraw.Draw(self.current_image)
        draw.rectangle([block.x, block.y, block.x + block.w, block.y + block.h], fill="white")
        
        font_size = 14
        try:
            font = ImageFont.truetype("arial.ttf", font_size)
        except:
            font = ImageFont.load_default()
            
        import textwrap
        chars_per_line = max(5, int(block.w / (font_size * 0.6)))
        lines = textwrap.wrap(block.translated_text, width=chars_per_line)
        
        y = block.y + 5
        for line in lines:
            draw.text((block.x + 5, y), line, font=font, fill="black")
            y += font_size + 2
            
        self.update_canvas_image()

    def save_page(self):
        if self.current_image:
            save_path = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG files", "*.png")])
            if save_path:
                self.current_image.save(save_path)
                messagebox.showinfo("Saved", f"Page saved to {save_path}")

    def _check_tesseract(self):
        # Check if configured path exists OR if 'tesseract' is in PATH
        found = False
        if TESSERACT_PATH and os.path.exists(TESSERACT_PATH):
            found = True
        else:
            import shutil
            if shutil.which("tesseract"):
                found = True
        
        if not found:
            msg = "Tesseract OCR was not found automatically.\n\n1. Did you run the installer?\n2. If yes, please click 'Yes' to locate 'tesseract.exe' manually.\n3. If no, click 'No' to download it."
            ans = messagebox.askyesnocancel("Tesseract Not Found", msg)
            
            if ans is True: # Yes -> Locate manually
                path = filedialog.askopenfilename(title="Select tesseract.exe", filetypes=[("Executable", "*.exe")])
                if path and "tesseract" in path.lower():
                    save_tesseract_path(path)
                    pytesseract.pytesseract.tesseract_cmd = path
                    messagebox.showinfo("Success", "Tesseract path configured! Please restart the app.")
                else:
                    messagebox.showwarning("Invalid", "That didn't look like tesseract.exe.")
            elif ans is False: # No -> Download
                webbrowser.open("https://github.com/UB-Mannheim/tesseract/wiki")
            else:
                pass # Cancel

    def play_audio(self):
        if self.current_block_index < 0: return
        block = self.text_blocks[self.current_block_index]
        
        def _play():
            try:
                tts = gTTS(text=block.original_text, lang='en')
                with tempfile.NamedTemporaryFile(delete=False, suffix='.mp3') as fp:
                    temp_path = fp.name
                tts.save(temp_path)
                pygame.mixer.music.load(temp_path)
                pygame.mixer.music.play()
            except Exception as e:
                print(f"Audio error: {e}")
                self.root.after(0, lambda: messagebox.showerror("Audio Error", str(e)))
                
        threading.Thread(target=_play).start()

    def save_translations(self):
        if not self.text_blocks:
            messagebox.showinfo("Info", "No translations to save.")
            return
            
        path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("JSON Files", "*.json")])
        if path:
            try:
                data = [b.to_dict() for b in self.text_blocks]
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(data, f, ensure_ascii=False, indent=2)
                messagebox.showinfo("Success", f"Saved {len(data)} translations.")
            except Exception as e:
                messagebox.showerror("Error", f"Failed to save: {e}")

    def load_translations(self):
        if not self.pages_map:
            messagebox.showwarning("Warning", "Please open the PDF first.")
            return
            
        path = filedialog.askopenfilename(filetypes=[("JSON Files", "*.json")])
        if path:
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                
                self.text_blocks = []
                self.canvas.delete("highlight")
                
                for item in data:
                    block = TextBlock.from_dict(item)
                    
                    # Re-calculate puzzle words if translated
                    if block.translated_text:
                        # Use smart cleaning logic
                        words = clean_text_for_puzzle(block.translated_text)
                        if not words:
                            words = [w for w in block.translated_text.split() if w.strip()]
                            
                        block.correct_words = words
                        shuffled = words.copy()
                        random.shuffle(shuffled)
                        block.shuffled_words = shuffled
                    
                    self.text_blocks.append(block)
                    # Draw highlight (green if solved or translated, else default?)
                    # Just draw green for all loaded ones
                    self.canvas.create_rectangle(
                        block.x, block.y, block.x + block.w, block.y + block.h,
                        outline="#58CC02", width=4, tags="highlight"
                    )
                
                self.status_lbl.config(text=f"Loaded {len(self.text_blocks)} translations.", fg="#58CC02")
                
                # Select first if exists
                if self.text_blocks:
                    self.current_block_index = 0
                    self.next_block() # Actually this increments, so set to -1 first
                    self.current_block_index = -1
                    self.next_block()
                    
            except Exception as e:
                messagebox.showerror("Error", f"Failed to load: {e}")

    def export_image(self):
        if not self.pages_map:
            messagebox.showwarning("Warning", "No pages loaded.")
            return
            
        path = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG Image", "*.png"), ("JPEG Image", "*.jpg")])
        if not path: return
        
        try:
            # 1. Calculate total dimensions
            total_h = sum(p['h'] for p in self.pages_map)
            max_w = max(p['w'] for p in self.pages_map)
            
            # 2. Create blank canvas
            full_img = Image.new("RGB", (max_w, total_h), "white")
            
            # 3. Paste pages
            current_y = 0
            for p in self.pages_map:
                full_img.paste(p['image'], (0, current_y))
                current_y += p['h']
                
            # 4. Draw translations
            draw = ImageDraw.Draw(full_img)
            
            # Try to load a font that supports Vietnamese
            try:
                font_path = "arial.ttf" # Windows default
                font = ImageFont.truetype(font_path, 14)
            except:
                font = ImageFont.load_default()
            
            for block in self.text_blocks:
                if not block.translated_text: continue
                
                # Draw white box
                draw.rectangle([block.x, block.y, block.x + block.w, block.y + block.h], fill="white", outline="black")
                
                # Wrap text
                text = block.translated_text
                # Simple wrapping logic
                avg_char_width = 7 # Approx for 14px font
                chars_per_line = max(1, int(block.w / avg_char_width))
                
                wrapped_lines = []
                words = text.split()
                current_line = []
                
                for word in words:
                    if sum(len(w) for w in current_line) + len(word) + len(current_line) <= chars_per_line:
                        current_line.append(word)
                    else:
                        wrapped_lines.append(" ".join(current_line))
                        current_line = [word]
                if current_line:
                    wrapped_lines.append(" ".join(current_line))
                
                # Draw text centered
                line_height = 18
                total_text_h = len(wrapped_lines) * line_height
                start_y = block.y + (block.h - total_text_h) / 2
                
                for i, line in enumerate(wrapped_lines):
                    # Center horizontally
                    # text_w = len(line) * avg_char_width 
                    # x_pos = block.x + (block.w - text_w) / 2
                    # Just align left with padding for now to be safe
                    draw.text((block.x + 5, start_y + i*line_height), line, fill="black", font=font)
            
            full_img.save(path)
            messagebox.showinfo("Success", "Image exported successfully!")
            
        except Exception as e:
            messagebox.showerror("Error", f"Failed to export image: {e}")

    def on_key_press(self, event):
        print(f"Key pressed: {event.keysym}, char: {event.char}, widget: {event.widget}")
        # Only handle if puzzle is active
        if self.current_block_index < 0: 
            print("No active block")
            return
        
        # Ignore if typing in a text widget (like the edit box)
        if isinstance(event.widget, tk.Text) or isinstance(event.widget, tk.Entry):
            print("Typing in text widget")
            return

        if not event.char or not event.char.isalpha():
            print("Not alpha char")
            return
            
        import time
        current_time = time.time()
        char = event.char.lower()
        print(f"Processing char: {char}")
        
        # Reset buffer if too slow (e.g. > 0.7s)
        if current_time - self.last_key_time > 0.7:
            self.key_buffer = ""
            
        self.last_key_time = current_time
        self.key_buffer += char
        
        # Search in available words (Bank)
        available = self.current_puzzle_state['available']
        
        # Find all matches that start with the buffer
        matches = []
        for i, word in enumerate(available):
            if word.lower().startswith(self.key_buffer):
                matches.append((i, word))
                
        if len(matches) == 0:
            # No matches for current buffer.
            # Maybe the user started a new word? Reset buffer to just this char
            self.key_buffer = char
            # Re-search
            matches = []
            for i, word in enumerate(available):
                if word.lower().startswith(self.key_buffer):
                    matches.append((i, word))
        
        if len(matches) == 1:
            # Unique match! Move it.
            idx, _ = matches[0]
            self.move_to_answer(idx)
            self.key_buffer = "" # Reset after successful move
            
        elif len(matches) > 1:
            # Ambiguous. Check for EXACT match.
            # e.g. Buffer="the", Matches=["The", "Then"]. "The" is exact.
            exact_match_idx = -1
            for idx, word in matches:
                if word.lower() == self.key_buffer:
                    exact_match_idx = idx
                    break
            
            if exact_match_idx != -1:
                # Found exact match, prioritize it?
                # Or should we wait to see if user types 'n' for 'Then'?
                # Duolingo usually waits if it's ambiguous, UNLESS the user stops typing?
                # But we don't know if they stopped.
                # Let's prioritize exact match if it exists.
                self.move_to_answer(exact_match_idx)
                self.key_buffer = ""
            else:
                # Still ambiguous and no exact match (e.g. "Ap" matching "Apple", "Apply")
                # Do nothing, wait for more input.
                pass

if __name__ == "__main__":
    root = tk.Tk()
    app = MangaGameApp(root)
    root.after(100, app._check_tesseract)
    root.mainloop()
