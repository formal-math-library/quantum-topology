/-
Symbolic chord diagrams and their instances.
-/
import Canon.Lemmas.StableMappingClass.Generation.Diagram

/-!
# Symbolic chord diagrams

Finitely many chords of a diagram cut the rest into segments.  Writing one code for each chord and
one for each segment gives a symbolic diagram on the natural numbers, whose codes below `n` are
chords, and the diagram is an instance of it.  Handles of symbolic diagrams are computed in
freely reduced words, and moves of handles are given by codes.

## Main definitions

* `StableMappingClass.Generation.Sym`: freely reduced words on the natural numbers.
* `StableMappingClass.Generation.instWord`: the instance of a symbolic word.
* `StableMappingClass.Generation.cuts`: all cuts at two chords.
* `StableMappingClass.Generation.applyCode`: a move given by its code.
-/

open FreeGroup

namespace StableMappingClass.Generation

/-- A word on the natural numbers, kept freely reduced by multiplication. -/
structure Sym where
  /-- The letters. -/
  word : List (ℕ × Bool)
deriving DecidableEq

namespace Sym

/-- A letter is put in front of a reduced word. -/
def push (x : ℕ × Bool) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [x]
  | y :: w => if x = flipLetter y then w else x :: y :: w

instance : One Sym := ⟨⟨[]⟩⟩

instance : Mul Sym := ⟨fun u v => ⟨u.word.foldr push v.word⟩⟩

instance : Inv Sym := ⟨fun u => ⟨invRev u.word⟩⟩

/-- A generator. -/
def atom (k : ℕ) : Sym := ⟨[(k, true)]⟩

variable {G : Type*} [Group G] (F : ℕ → G)

/-- The value of a symbolic word. -/
def eval (u : Sym) : G := wordValue F u.word

/-- The value of a generator. -/
@[simp] theorem eval_atom (k : ℕ) : eval F (atom k) = F k := mul_one _

/-- Putting a letter in front multiplies the value. -/
theorem wordValue_push (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    wordValue F (push x w) = letterValue F x * wordValue F w := by
  rcases w with - | ⟨y, w⟩
  · rfl
  · by_cases h : x = flipLetter y
    · subst h
      simp [push]
    · simp [push, h]

/-- The value of a product. -/
@[simp] theorem eval_mul (u v : Sym) : eval F (u * v) = eval F u * eval F v := by
  obtain ⟨u⟩ := u
  change wordValue F (u.foldr push v.word) = wordValue F u * wordValue F v.word
  induction u with
  | nil => simp
  | cons x u ih => rw [List.foldr_cons, wordValue_push, ih, wordValue_cons, mul_assoc]

/-- The value of an inverse. -/
@[simp] theorem eval_inv (u : Sym) : eval F u⁻¹ = (eval F u)⁻¹ := by
  obtain ⟨u⟩ := u
  change wordValue F (invRev u) = (wordValue F u)⁻¹
  induction u with
  | nil => simp [invRev]
  | cons x u ih =>
    have h : invRev (x :: u) = invRev u ++ [flipLetter x] := by simp [invRev, flipLetter]
    rw [h, wordValue_append, ih]
    simp

/-- The value of a letter. -/
theorem eval_letterValue {ι : Type*} (f : ι → Sym) (x : ι × Bool) :
    eval F (letterValue f x) = letterValue (fun i => eval F (f i)) x := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [letterValue]

/-- The value of a word. -/
theorem eval_wordValue {ι : Type*} (f : ι → Sym) (W : List (ι × Bool)) :
    eval F (wordValue f W) = wordValue (fun i => eval F (f i)) W := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    change eval F (letterValue f x * wordValue f W) = _
    rw [eval_mul, eval_letterValue, ih, wordValue_cons]

/-- The value of a handle. -/
theorem eval_handle {ι : Type*} (f : ι → Sym) (e : Cut ι) :
    Prod.map (eval F) (eval F) (e.handle f) = e.handle (fun i => eval F (f i)) := by
  simp [Cut.handle, eval_wordValue, eval_letterValue]

end Sym

section Codes

variable {G : Type*}

section Operations

variable [Mul G] [Inv G]

/-- A move of one handle given by a code below four. -/
def applyOne (c : ℕ) (h : G × G) : G × G :=
  match c with
  | 0 => moveA h
  | 1 => moveAInv h
  | 2 => moveB h
  | 3 => moveBInv h
  | _ => h

/-- A move of two handles given by a code: `0` to `3` on the first, `4` to `7` on the second,
`8` and `9` the twist of both. -/
def applyCode (c : ℕ) : List (G × G) → List (G × G)
  | [h] => [applyOne c h]
  | [h, h'] =>
    if c < 4 then [applyOne c h, h'] else if c < 8 then [h, applyOne (c - 4) h']
    else if c = 8 then [moveLeft (bridgeLoop h h') h, moveRight (bridgeLoop h h') h']
    else [moveLeft (bridgeLoop h h')⁻¹ h, moveRight (bridgeLoop h h')⁻¹ h']
  | H => H

/-- A sequence of moves given by codes. -/
def applyCodes (cs : List ℕ) (H : List (G × G)) : List (G × G) :=
  cs.foldl (fun H c => applyCode c H) H

end Operations

variable [Group G]

/-- A move of one handle relates. -/
theorem related_applyOne (c : ℕ) (h : G × G) : Related [h] [applyOne c h] := by
  rcases c with - | - | - | - | c
  · exact .of_move (Move.twistA [] [] h)
  · refine (Related.of_move ?_).symm
    have := Move.twistA [] [] (moveAInv h)
    rwa [moveA_moveAInv] at this
  · exact .of_move (Move.twistB [] [] h)
  · refine (Related.of_move ?_).symm
    have := Move.twistB [] [] (moveBInv h)
    rwa [moveB_moveBInv] at this
  · exact .refl _

/-- A move given by a code relates. -/
theorem related_applyCode (c : ℕ) (H : List (G × G)) : Related H (applyCode c H) := by
  rcases H with - | ⟨h, - | ⟨h', - | ⟨h'', H⟩⟩⟩
  · exact .refl _
  · exact related_applyOne c h
  · simp only [applyCode]
    split_ifs with h₁ h₂ h₃
    · exact (related_applyOne c h).append [] [h']
    · exact (related_applyOne (c - 4) h').cons h
    · exact .of_move (Move.twistC [] [] h h')
    · exact related_inv h h'
  · exact .refl _

/-- A sequence of moves relates. -/
theorem related_applyCodes : ∀ (cs : List ℕ) (H : List (G × G)), Related H (applyCodes cs H)
  | [], H => .refl H
  | c :: cs, H => (related_applyCode c H).trans (related_applyCodes cs _)

/-- Moves commute with evaluation. -/
theorem map_applyCode (F : ℕ → G) (c : ℕ) (H : List (Sym × Sym)) :
    (applyCode c H).map (Prod.map (Sym.eval F) (Sym.eval F)) =
      applyCode c (H.map (Prod.map (Sym.eval F) (Sym.eval F))) := by
  have h₁ : ∀ (c : ℕ) (h : Sym × Sym), Prod.map (Sym.eval F) (Sym.eval F) (applyOne c h) =
      applyOne c (Prod.map (Sym.eval F) (Sym.eval F) h) := fun c h => by
    rcases c with - | - | - | - | c <;> simp [applyOne, moveA, moveAInv, moveB, moveBInv]
  rcases H with - | ⟨h, - | ⟨h', - | ⟨h'', H⟩⟩⟩
  · rfl
  · simp [applyCode, h₁]
  · simp only [applyCode, List.map_cons, List.map_nil]
    split_ifs <;> simp [h₁, moveLeft, moveRight, bridgeLoop]
  · rfl

/-- Sequences of moves commute with evaluation. -/
theorem map_applyCodes (F : ℕ → G) : ∀ (cs : List ℕ) (H : List (Sym × Sym)),
    (applyCodes cs H).map (Prod.map (Sym.eval F) (Sym.eval F)) =
      applyCodes cs (H.map (Prod.map (Sym.eval F) (Sym.eval F)))
  | [], _ => rfl
  | c :: cs, H => by
    change (applyCodes cs (applyCode c H)).map _ = applyCodes cs (applyCode c _)
    rw [map_applyCodes F cs, map_applyCode]

/-- Symbolic handles related by moves have related values. -/
theorem related_map (F : ℕ → G) (cs : List ℕ) {H H' : List (Sym × Sym)}
    (h : applyCodes cs H = H') :
    Related (H.map (Prod.map (Sym.eval F) (Sym.eval F)))
      (H'.map (Prod.map (Sym.eval F) (Sym.eval F))) := by
  rw [← h, map_applyCodes]
  exact related_applyCodes _ _

end Codes

section Cuts

variable {α : Type*}

/-- All splittings of a list at one of its members. -/
def splits : List α → List (List α × α × List α)
  | [] => []
  | a :: L => ([], a, L) :: (splits L).map fun s => (a :: s.1, s.2.1, s.2.2)

/-- The splittings of a list. -/
theorem mem_splits {L P Q : List α} {a : α} : (P, a, Q) ∈ splits L ↔ P ++ a :: Q = L := by
  induction L generalizing P with
  | nil => simp [splits]
  | cons b L ih =>
    simp only [splits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨P', a', Q', h, rfl, rfl, rfl⟩)
      · rfl
      · rw [List.cons_append, ih.1 h]
    · intro h
      rcases P with - | ⟨c, P⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        exact .inl ⟨rfl, h.1, h.2⟩
      · simp only [List.cons_append, List.cons.injEq] at h
        exact .inr ⟨P, a, Q, ih.2 h.2, by rw [h.1], rfl, rfl⟩

/-- The two letters of a cut are chords. -/
def IsChordCut (n : ℕ) (e : Cut ℕ) : Prop := e.x.1 < n ∧ e.y.1 < n

/-- All cuts of a symbolic word at two chords. -/
def cuts (n : ℕ) (S : List (ℕ × Bool)) : List (Cut ℕ) :=
  (splits S).flatMap fun s => if s.2.1.1 < n then
    (splits s.2.2).flatMap fun t => if t.2.1.1 < n then
      (splits t.2.2).flatMap fun u => if u.2.1 = flipLetter s.2.1 then
        (splits u.2.2).flatMap fun v => if v.2.1 = flipLetter t.2.1 then
          [⟨s.2.1, t.2.1, s.1, t.1, u.1, v.1, v.2.2⟩] else []
      else []
    else []
  else []

/-- The cuts at two chords are those listed. -/
theorem mem_cuts {n : ℕ} {S : List (ℕ × Bool)} {e : Cut ℕ} :
    e ∈ cuts n S ↔ e.word = S ∧ IsChordCut n e := by
  obtain ⟨x, y, P, A, B, C, D⟩ := e
  simp only [cuts, List.mem_flatMap]
  constructor
  · rintro ⟨⟨P', x', Q₁⟩, h₁, h⟩
    split_ifs at h with hx <;> [skip; simp at h]
    rw [List.mem_flatMap] at h
    obtain ⟨⟨A', y', Q₂⟩, h₂, h⟩ := h
    split_ifs at h with hy <;> [skip; simp at h]
    rw [List.mem_flatMap] at h
    obtain ⟨⟨B', x'', Q₃⟩, h₃, h⟩ := h
    split_ifs at h with hx'' <;> [skip; simp at h]
    rw [List.mem_flatMap] at h
    obtain ⟨⟨C', y'', D'⟩, h₄, h⟩ := h
    split_ifs at h with hy'' <;> [skip; simp at h]
    simp only [List.mem_singleton, Cut.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, hx, hy⟩
    rw [mem_splits] at h₁ h₂ h₃ h₄
    simp only at hx'' hy'' h₂ h₃ h₄
    subst hx'' hy''
    simp [Cut.word, ← h₁, ← h₂, ← h₃, ← h₄]
  · rintro ⟨h, hx, hy⟩
    refine ⟨(P, x, A ++ y :: (B ++ flipLetter x :: (C ++ flipLetter y :: D))), ?_, ?_⟩
    · rw [mem_splits, ← h]
      simp [Cut.word]
    rw [if_pos (show x.1 < n from hx), List.mem_flatMap]
    refine ⟨(A, y, B ++ flipLetter x :: (C ++ flipLetter y :: D)), mem_splits.2 rfl, ?_⟩
    rw [if_pos (show y.1 < n from hy), List.mem_flatMap]
    refine ⟨(B, flipLetter x, C ++ flipLetter y :: D), mem_splits.2 rfl, ?_⟩
    rw [if_pos rfl, List.mem_flatMap]
    exact ⟨(C, flipLetter y, D), mem_splits.2 rfl, by simp⟩

/-- The canonical diagrams of `n` chords, numbered by their first letters. -/
def matchings : ℕ → List (List (ℕ × Bool))
  | 0 => [[]]
  | n + 1 => (matchings n).flatMap fun M =>
    (List.range (2 * n + 1)).map fun k =>
      let M' := M.map fun c => (c.1 + 1, c.2)
      (0, true) :: (M'.take k ++ (0, false) :: M'.drop k)

/-- The symbolic word of chords with segments numbered from `k` between them. -/
def symWord : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | k, [] => [(k, true)]
  | k, t :: T => (k, true) :: t :: symWord (k + 1) T

end Cuts

end StableMappingClass.Generation
