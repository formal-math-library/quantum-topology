/-
Checked scripts of isotopies between lists of slices.
-/
import Canon.Lemmas.WebCategory.Slices

/-!
# Scripts of isotopies

An instruction names the index of a slice in a list and one of the elementary moves there; the
move is guessed from the list and then checked against it.  So a successful script proves that its
start is isotopic to its end, and local isotopies can be decided by evaluation.

* `Skein.PlanarWebSignature.LocalMove`: the elementary moves with all their data.
* `Skein.PlanarWebSignature.Instr`: the instructions.
* `Skein.PlanarWebSignature.execScript`: running a script.
* `Skein.PlanarWebSignature.SliceIso.of_execScript`: soundness.
-/

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} [DecidableEq S.Colour] [DecidableEq S.Vertex]

instance : DecidableEq S.Piece
  | .cup a, .cup b => decidable_of_iff (a = b) (by simp)
  | .cap a, .cap b => decidable_of_iff (a = b) (by simp)
  | .vertex a, .vertex b => decidable_of_iff (a = b) (by simp)
  | .cup _, .cap _ => isFalse (by simp)
  | .cup _, .vertex _ => isFalse (by simp)
  | .cap _, .cup _ => isFalse (by simp)
  | .cap _, .vertex _ => isFalse (by simp)
  | .vertex _, .cup _ => isFalse (by simp)
  | .vertex _, .cap _ => isFalse (by simp)

variable (S) in
/-- An elementary move of isotopy with all of its data. -/
inductive LocalMove where
  /-- The exchange of two distant pieces. -/
  | exchange (u : List S.Colour) (p : S.Piece) (m : List S.Colour) (p' : S.Piece)
      (v : List S.Colour)
  /-- The zigzag with the cup on the left. -/
  | zigLeft (u v : List S.Colour) (c : S.Colour)
  /-- The zigzag with the cup on the right. -/
  | zigRight (u v : List S.Colour) (c : S.Colour)
  /-- The turn of a vertex. -/
  | turn (u v : List S.Colour) (w : S.Vertex) (c : S.Colour) (t : List S.Colour)

namespace LocalMove

/-- The word below a move. -/
def word : S.LocalMove → List S.Colour
  | exchange u p m p' v => u ++ p.dom ++ m ++ p'.dom ++ v
  | zigLeft u v c => u ++ [c] ++ v
  | zigRight u v c => u ++ [c] ++ v
  | turn u v _ _ _ => u ++ v

/-- The first side of a move. -/
def lhs : S.LocalMove → List S.Slice
  | exchange u p m p' _ => [(u.length, p), (u.length + p.cod.length + m.length, p')]
  | zigLeft u _ c => [(u.length, .cup c), (u.length + 1, .cap (S.dual c))]
  | zigRight u _ c => [(u.length + 1, .cup (S.dual c)), (u.length, .cap c)]
  | turn u _ w c _ =>
      [(u.length, .cup (S.dual c)), (u.length + 1, .vertex w), (u.length, .cap (S.dual c))]

/-- The second side of a move. -/
def rhs : S.LocalMove → List S.Slice
  | exchange u p m p' _ => [(u.length + p.dom.length + m.length, p'), (u.length, p)]
  | zigLeft _ _ _ => []
  | zigRight _ _ _ => []
  | turn u _ w _ _ => [(u.length, .vertex (S.turn w))]

/-- The condition on the data of a move. -/
def Valid : S.LocalMove → Prop
  | turn _ _ w c t => S.legs w = c :: t
  | _ => True

instance : DecidablePred (Valid (S := S))
  | exchange .. => isTrue trivial
  | zigLeft .. => isTrue trivial
  | zigRight .. => isTrue trivial
  | turn _ _ w c t => inferInstanceAs (Decidable (S.legs w = c :: t))

omit [DecidableEq S.Vertex] in
/-- A valid move is an isotopy. -/
theorem iso {μ : S.LocalMove} (h : μ.Valid) : SliceIso μ.word μ.lhs μ.rhs := by
  cases μ with
  | exchange u p m p' v => exact SliceIso.exchange u p m p' v
  | zigLeft u v c =>
    simpa [word, lhs, rhs, slicesOf, PlanarWebSignature.shift] using
      (SliceMove.mk u v (IsotopyMove.zigzagLeft c)).iso
  | zigRight u v c =>
    simpa [word, lhs, rhs, slicesOf, PlanarWebSignature.shift] using
      (SliceMove.mk u v (IsotopyMove.zigzagRight c)).iso
  | turn u v w c t =>
    simpa [word, lhs, rhs, slicesOf, PlanarWebSignature.shift] using
      (SliceMove.mk u v (IsotopyMove.turn w c t h)).iso

end LocalMove

variable (S) in
/-- The instructions of a script: exchanges with the lower slice moved from the left or from the
right, a straightened or inserted zigzag, a straightened or inserted bend of a vertex. -/
inductive Instr where
  /-- The lower slice is to the left. -/
  | fromLeft
  /-- The lower slice is to the right. -/
  | fromRight
  /-- A zigzag with the cup on the left is removed. -/
  | straightLeft
  /-- A zigzag with the cup on the right is removed. -/
  | straightRight
  /-- A zigzag with the cup on the left is inserted at the strand with the given index. -/
  | bendLeft (i : ℕ)
  /-- A zigzag with the cup on the right is inserted at the strand with the given index. -/
  | bendRight (i : ℕ)
  /-- A bend over a vertex is removed. -/
  | untwist
  /-- A vertex is written as a bend over the vertex with the given name. -/
  | twist (w : S.Vertex)

/-- The move that an instruction means at the head of a list, and whether it goes forwards. -/
def guess (m : List S.Colour) : S.Instr → List S.Slice → Option (S.LocalMove × Bool)
  | .fromLeft, (a, p) :: (b, p') :: _ =>
      some (.exchange (m.take a) p ((m.drop (a + p.dom.length)).take (b - (a + p.cod.length))) p'
        (m.drop (a + p.dom.length + (b - (a + p.cod.length)) + p'.dom.length)), true)
  | .fromRight, (a, p') :: (b, p) :: _ =>
      some (.exchange (m.take b) p ((m.drop (b + p.dom.length)).take (a - (b + p.dom.length))) p'
        (m.drop (a + p'.dom.length)), false)
  | .straightLeft, (a, .cup c) :: _ :: _ => some (.zigLeft (m.take a) (m.drop (a + 1)) c, true)
  | .straightRight, _ :: (a, .cap c) :: _ => some (.zigRight (m.take a) (m.drop (a + 1)) c, true)
  | .bendLeft i, _ => m[i]?.map fun c => (.zigLeft (m.take i) (m.drop (i + 1)) c, false)
  | .bendRight i, _ => m[i]?.map fun c => (.zigRight (m.take i) (m.drop (i + 1)) c, false)
  | .untwist, (a, _) :: (_, .vertex w) :: _ :: _ =>
      (S.legs w).head?.map fun c => (.turn (m.take a) (m.drop a) w c (S.legs w).tail, true)
  | .twist w, (a, _) :: _ =>
      (S.legs w).head?.map fun c => (.turn (m.take a) (m.drop a) w c (S.legs w).tail, false)
  | _, _ => none

/-- The first side of a directed move. -/
def source (μ : S.LocalMove × Bool) : List S.Slice :=
  cond μ.2 μ.1.lhs μ.1.rhs

/-- The second side of a directed move. -/
def target (μ : S.LocalMove × Bool) : List S.Slice :=
  cond μ.2 μ.1.rhs μ.1.lhs

/-- One instruction at the index `k`, if its move is there. -/
def execInstr (w : List S.Colour) (l : List S.Slice) (k : ℕ) (o : S.Instr) :
    Option (List S.Slice) :=
  (run w (l.take k)).bind fun m => (guess m o (l.drop k)).bind fun μ =>
    if μ.1.Valid ∧ μ.1.word = m ∧ (l.drop k).take (source μ).length = source μ then
      some (l.take k ++ target μ ++ (l.drop k).drop (source μ).length)
    else none

/-- A script of instructions with their indices. -/
def execScript (w : List S.Colour) : List (ℕ × S.Instr) → List S.Slice → Option (List S.Slice)
  | [], l => some l
  | (k, o) :: os, l => (execInstr w l k o).bind fun l' => execScript w os l'

/-- An instruction gives an isotopy. -/
theorem SliceIso.of_execInstr {w : List S.Colour} {l l' : List S.Slice} {k : ℕ} {o : S.Instr}
    (h : execInstr w l k o = some l') : SliceIso w l l' := by
  obtain ⟨m, hm, h₁⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨μ, b⟩, -, h₂⟩ := Option.bind_eq_some_iff.1 h₁
  split at h₂
  · next hc =>
    obtain ⟨hv, hw, hs⟩ := hc
    subst hw
    obtain rfl := Option.some.inj h₂
    conv_lhs => rw [← List.take_append_drop k l,
      ← List.take_append_drop (source (μ, b)).length (l.drop k), hs, ← List.append_assoc]
    refine (SliceIso.append_left hm ?_).append_right _
    cases b
    · exact (LocalMove.iso hv).symm
    · exact LocalMove.iso hv
  · simp at h₂

/-- A script gives an isotopy. -/
theorem SliceIso.of_execScript {w : List S.Colour} {os : List (ℕ × S.Instr)}
    {l l' : List S.Slice} (h : execScript w os l = some l') : SliceIso w l l' := by
  induction os generalizing l with
  | nil => exact Option.some.inj h ▸ .refl _ _
  | cons o os ih =>
    obtain ⟨k, o⟩ := o
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    exact (SliceIso.of_execInstr hm).trans (ih h)

end Skein.PlanarWebSignature
