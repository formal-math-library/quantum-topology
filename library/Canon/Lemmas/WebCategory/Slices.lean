/-
Lists of slices of planar webs and their isotopies.
-/
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Cases

/-!
# Slices of planar webs

A layer of a web is recorded by its piece and the number of strands to its left, so that lists of
such slices stand on any word in which they fit.  The elementary moves of isotopy, in any
context, generate isotopy of lists of slices, and a list that is isotopic to another gives an
isotopic web.

* `Skein.PlanarWebSignature.Slice`, `Skein.PlanarWebSignature.slicesOf`: slices.
* `Skein.PlanarWebSignature.run`: the word above a list of slices.
* `Skein.PlanarWebSignature.SliceIso`: isotopy of lists of slices.
* `Skein.PlanarWebSignature.webOf`: the web of a list of slices.
* `Skein.PlanarWebSignature.SliceIso.exchange_list`: lists on disjoint strands commute.
* `Skein.PlanarWebSignature.SliceIso.class_eq`: isotopic lists give one class.
* `Skein.PlanarWebSignature.contains_of_sliceIso`: pictures in lists are pictures in webs.
-/

open PresentedBicategory

namespace Skein.PlanarWebSignature

/-- A piece and the number of strands to its left. -/
abbrev Slice (S : PlanarWebSignature) : Type :=
  ℕ × S.Piece

variable {S : PlanarWebSignature}

/-- The slices of a list of layers. -/
def slicesOf (d : List S.Layer) : List S.Slice :=
  d.map fun x => (x.1.length, x.2.1)

/-- The slices moved to the right of `i` further strands. -/
def shift (i : ℕ) (l : List S.Slice) : List S.Slice :=
  l.map fun s => (i + s.1, s.2)

/-- Shifting twice. -/
theorem shift_shift (i j : ℕ) (l : List S.Slice) : shift i (shift j l) = shift (i + j) l := by
  simp [shift, Function.comp_def, Nat.add_assoc]

/-- Shifting by nothing. -/
@[simp] theorem shift_zero (l : List S.Slice) : shift 0 l = l := by
  simp [shift]

/-- Shifting the empty list. -/
@[simp] theorem shift_nil (i : ℕ) : shift i ([] : List S.Slice) = [] := rfl

/-- Shifting a concatenation. -/
theorem shift_append (i : ℕ) (a b : List S.Slice) : shift i (a ++ b) = shift i a ++ shift i b := by
  simp [shift]

variable [DecidableEq S.Colour]

/-- The word above a slice that stands on the word `w`. -/
def step (w : List S.Colour) (s : S.Slice) : Option (List S.Colour) :=
  if s.1 ≤ w.length ∧ (w.drop s.1).take s.2.dom.length = s.2.dom then
    some (w.take s.1 ++ s.2.cod ++ w.drop (s.1 + s.2.dom.length))
  else none

/-- A slice fits on the part of the word at its position. -/
theorem step_append (u v : List S.Colour) (p : S.Piece) :
    step (u ++ p.dom ++ v) (u.length, p) = some (u ++ p.cod ++ v) := by
  simp [step]

/-- A slice that fits stands at a piece of the word with its lower ends. -/
theorem exists_of_step {w t : List S.Colour} {i : ℕ} {p : S.Piece} (h : step w (i, p) = some t) :
    ∃ u v, u.length = i ∧ w = u ++ p.dom ++ v ∧ t = u ++ p.cod ++ v := by
  unfold step at h
  split at h
  case isTrue hc =>
    simp only at hc h
    refine ⟨w.take i, w.drop (i + p.dom.length), by simp [List.length_take, hc.1], ?_,
      (Option.some.inj h).symm⟩
    conv_lhs => rw [← List.take_append_drop i w,
      ← List.take_append_drop p.dom.length (w.drop i), hc.2, List.drop_drop]
    rw [List.append_assoc]
  case isFalse => simp at h

/-- The word above a list of slices that stands on the word `w`. -/
def run : List S.Colour → List S.Slice → Option (List S.Colour)
  | w, [] => some w
  | w, s :: l => (step w s).bind fun t => run t l

/-- The empty list keeps the word. -/
@[simp] theorem runs_nil (w : List S.Colour) : run w ([] : List S.Slice) = some w := rfl

/-- A list of slices is read from its first slice. -/
theorem runs_cons (w : List S.Colour) (s : S.Slice) (l : List S.Slice) :
    run w (s :: l) = (step w s).bind fun t => run t l := rfl

/-- A concatenation is read in two stages. -/
theorem runs_append (w : List S.Colour) (a b : List S.Slice) :
    run w (a ++ b) = (run w a).bind fun t => run t b := by
  induction a generalizing w with
  | nil => rfl
  | cons s a ih =>
    simp only [List.cons_append, runs_cons, Option.bind_assoc]
    exact congrArg _ (funext ih)

/-- A slice fits beside further strands. -/
theorem step_shift {w t : List S.Colour} {s : S.Slice} (h : step w s = some t)
    (u v : List S.Colour) :
    step (u ++ w ++ v) (u.length + s.1, s.2) = some (u ++ t ++ v) := by
  obtain ⟨a, b, ha, rfl, rfl⟩ := exists_of_step h
  simpa [← ha] using step_append (u ++ a) (b ++ v) s.2

/-- Lists of slices fit beside further strands. -/
theorem runs_shift {w t : List S.Colour} {l : List S.Slice} (h : run w l = some t)
    (u v : List S.Colour) :
    run (u ++ w ++ v) (shift u.length l) = some (u ++ t ++ v) := by
  induction l generalizing w with
  | nil => simp_all [shift]
  | cons s l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    simp only [shift, List.map_cons, runs_cons, step_shift hr u v, Option.bind_some]
    exact ih hl

/-- The slices of a web fit. -/
theorem runs_slicesOf : ∀ {s t : List S.Colour} {d : List S.Layer}, S.IsWeb s t d →
    run s (slicesOf d) = some t
  | s, t, [], h => by
    obtain rfl := isDiag_nil_iff.1 h
    rfl
  | s, t, (l, p, r) :: d, h => by
    obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 h
    change ((step (l ++ p.dom ++ r) (l.length, p)).bind fun m => run m (slicesOf d)) = some t
    rw [step_append]
    exact runs_slicesOf h4

/-- The layers of a list of slices on a word. -/
def layersOf : List S.Colour → List S.Slice → List S.Layer
  | _, [] => []
  | w, (i, p) :: l => (w.take i, p, w.drop (i + p.dom.length)) ::
      layersOf (w.take i ++ p.cod ++ w.drop (i + p.dom.length)) l

/-- The layers of slices that fit form a web. -/
theorem isWeb_layersOf : ∀ {w t : List S.Colour} {l : List S.Slice}, run w l = some t →
    S.IsWeb w t (layersOf w l)
  | w, t, [], h => isDiag_nil_iff.2 (Option.some.inj h)
  | w, t, (i, p) :: l, h => by
    obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := exists_of_step hm
    exact ⟨rfl, rfl, by simp, by simpa using isWeb_layersOf hl⟩

omit [DecidableEq S.Colour] in
/-- The layers of a web are determined by its slices. -/
theorem layersOf_slicesOf : ∀ {s t : List S.Colour} {d : List S.Layer}, S.IsWeb s t d →
    layersOf s (slicesOf d) = d
  | _, _, [], _ => rfl
  | s, t, (l, p, r) :: d, h => by
    obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 h
    have h' := layersOf_slicesOf h4
    simp [slicesOf, layersOf] at h' ⊢
    exact h'

/-- The web of a list of slices that fits. -/
def webOf {w t : List S.Colour} (l : List S.Slice) (h : run w l = some t) : S.Web w t :=
  ⟨layersOf w l, isWeb_layersOf h⟩

/-- The web of the slices of a web is the web. -/
theorem webOf_slicesOf {w t : List S.Colour} (d : S.Web w t) :
    webOf (slicesOf d.1) (runs_slicesOf d.2) = d :=
  Subtype.ext (layersOf_slicesOf d.2)

omit [DecidableEq S.Colour] in
/-- The layers of a slice on a word that is cut at it. -/
theorem layersOf_cons (u v : List S.Colour) (p : S.Piece) (l : List S.Slice) :
    layersOf (u ++ p.dom ++ v) ((u.length, p) :: l) =
      (u, p, v) :: layersOf (u ++ p.cod ++ v) l := by
  simp [layersOf]

/-- The layers of slices put after others. -/
theorem layersOf_append {w m : List S.Colour} {a : List S.Slice} (h : run w a = some m)
    (b : List S.Slice) : layersOf w (a ++ b) = layersOf w a ++ layersOf m b := by
  induction a generalizing w with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons s a ih =>
    obtain ⟨i, p⟩ := s
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := exists_of_step hr
    rw [List.cons_append, layersOf_cons, layersOf_cons, ih hl, List.cons_append]

omit [DecidableEq S.Colour] in
/-- The layers of shifted slices. -/
theorem layersOf_shift (l r : List S.Colour) :
    ∀ {s t : List S.Colour} {x : List S.Layer}, S.IsWeb s t x →
      layersOf (l ++ s ++ r) (shift l.length (slicesOf x)) = whiskLayers l r x
  | _, _, [], _ => rfl
  | s, t, (a, p, c) :: x, h => by
    obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 h
    have e : l ++ (a ++ p.dom ++ c) ++ r = (l ++ a) ++ p.dom ++ (c ++ r) := by simp
    have e' : (l ++ a) ++ p.cod ++ (c ++ r) = l ++ (a ++ p.cod ++ c) ++ r := by simp
    change layersOf _ ((l.length + a.length, p) :: shift l.length (slicesOf x)) =
      (l ++ a, p, c ++ r) :: whiskLayers l r x
    rw [e, ← List.length_append, layersOf_cons, e', layersOf_shift l r h4]

/-- An elementary isotopy inside a word. -/
inductive SliceMove : List S.Colour → List S.Slice → List S.Slice → Prop
  /-- An elementary move between further strands. -/
  | mk (l r : List S.Colour) {s t : List S.Colour} {x y : List S.Layer}
      (h : S.IsotopyMove s t x y) :
      SliceMove (l ++ s ++ r) (shift l.length (slicesOf x)) (shift l.length (slicesOf y))

omit [DecidableEq S.Colour] in
/-- Both sides of an elementary isotopy are webs. -/
theorem IsotopyMove.isWeb {s t : List S.Colour} {x y : List S.Layer} (h : S.IsotopyMove s t x y) :
    S.IsWeb s t x ∧ S.IsWeb s t y := by
  cases h with
  | exchange a p b p' c => simp [isDiag_cons_iff, isDiag_nil_iff]
  | zigzagLeft c => simp [isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod, S.dual_dual]
  | zigzagRight c => simp [isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod, S.dual_dual]
  | turn v c t h =>
    simp [isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod, h, S.dual_dual, S.legs_turn]

/-- The two sides of an elementary isotopy end at one word. -/
theorem SliceMove.runs_eq {w : List S.Colour} {a b : List S.Slice} (h : SliceMove w a b) :
    ∃ t, run w a = some t ∧ run w b = some t := by
  cases h with
  | mk l r h =>
    exact ⟨_, runs_shift (runs_slicesOf h.isWeb.1) l r, runs_shift (runs_slicesOf h.isWeb.2) l r⟩

omit [DecidableEq S.Colour] in
/-- An elementary isotopy beside further strands. -/
theorem SliceMove.shift {w : List S.Colour} {a b : List S.Slice} (h : SliceMove w a b)
    (u v : List S.Colour) :
    SliceMove (u ++ w ++ v) (PlanarWebSignature.shift u.length a)
      (PlanarWebSignature.shift u.length b) := by
  cases h with
  | mk l r h => simpa [shift_shift] using SliceMove.mk (u ++ l) (r ++ v) h

/-- Isotopy of lists of slices that stand on the word `w`. -/
inductive SliceIso : List S.Colour → List S.Slice → List S.Slice → Prop
  /-- Reflexivity. -/
  | refl (w : List S.Colour) (l : List S.Slice) : SliceIso w l l
  /-- Symmetry. -/
  | symm {w : List S.Colour} {a b : List S.Slice} : SliceIso w a b → SliceIso w b a
  /-- Transitivity. -/
  | trans {w : List S.Colour} {a b c : List S.Slice} :
      SliceIso w a b → SliceIso w b c → SliceIso w a c
  /-- An elementary move inside a list. -/
  | move {w m : List S.Colour} (p : List S.Slice) {a b : List S.Slice} (s : List S.Slice) :
      run w p = some m → SliceMove m a b → SliceIso w (p ++ a ++ s) (p ++ b ++ s)

instance (w : List S.Colour) : Trans (SliceIso (S := S) w) (SliceIso w) (SliceIso w) :=
  ⟨SliceIso.trans⟩

/-- A single move is an isotopy. -/
theorem SliceMove.iso {w : List S.Colour} {a b : List S.Slice} (h : SliceMove w a b) :
    SliceIso w a b := by
  simpa using SliceIso.move (m := w) [] [] rfl h

namespace SliceIso

variable {w : List S.Colour} {a b : List S.Slice}

/-- Isotopic lists end at the same word. -/
theorem runs_eq (h : SliceIso w a b) : run w a = run w b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s hp hm =>
    obtain ⟨t, ha, hb⟩ := hm.runs_eq
    simp [runs_append, hp, ha, hb]

/-- Slices put after isotopic lists. -/
theorem append_right (h : SliceIso w a b) (s : List S.Slice) : SliceIso w (a ++ s) (b ++ s) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s' hp hm => simpa [List.append_assoc] using SliceIso.move p (s' ++ s) hp hm

/-- Slices put before isotopic lists. -/
theorem append_left {m : List S.Colour} {p : List S.Slice} (hp : run w p = some m)
    (h : SliceIso m a b) : SliceIso w (p ++ a) (p ++ b) := by
  induction h generalizing w with
  | refl => exact .refl _ _
  | symm _ ih => exact (ih hp).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hp).trans (ih₂ hp)
  | move p' s' hp' hm =>
    simpa [List.append_assoc] using
      SliceIso.move (w := w) (p ++ p') s' (by rw [runs_append, hp]; exact hp') hm

/-- An isotopy beside further strands. -/
theorem shift (h : SliceIso w a b) (u v : List S.Colour) :
    SliceIso (u ++ w ++ v) (PlanarWebSignature.shift u.length a)
      (PlanarWebSignature.shift u.length b) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s hp hm =>
    simpa [PlanarWebSignature.shift] using
      SliceIso.move (PlanarWebSignature.shift u.length p) (PlanarWebSignature.shift u.length s)
        (runs_shift hp u v) (hm.shift u v)

/-- Two distant slices exchange their heights. -/
theorem exchange (u : List S.Colour) (p : S.Piece) (m : List S.Colour) (p' : S.Piece)
    (v : List S.Colour) :
    SliceIso (u ++ p.dom ++ m ++ p'.dom ++ v)
      [(u.length, p), (u.length + p.cod.length + m.length, p')]
      [(u.length + p.dom.length + m.length, p'), (u.length, p)] := by
  simpa [slicesOf, PlanarWebSignature.shift, Nat.add_assoc] using
    (SliceMove.mk [] [] (IsotopyMove.exchange u p m p' v)).iso

/-- A slice to the left commutes with slices to the right. -/
theorem exchange_slice {u u' v v' : List S.Colour} {s : S.Slice} {b : List S.Slice}
    (hs : step u s = some u') (hb : run v b = some v') :
    SliceIso (u ++ v) (s :: PlanarWebSignature.shift u'.length b)
      (PlanarWebSignature.shift u.length b ++ [s]) := by
  induction b generalizing v with
  | nil => simpa [PlanarWebSignature.shift] using SliceIso.refl _ _
  | cons r b ih =>
    obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨i, j⟩ := s
    obtain ⟨k, l⟩ := r
    obtain ⟨a, c, rfl, rfl, rfl⟩ := exists_of_step hs
    obtain ⟨a', c', rfl, rfl, rfl⟩ := exists_of_step hm
    have h₁ : SliceIso (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        ([(a.length, j), ((a ++ j.cod ++ c).length + a'.length, l)])
        [((a ++ j.dom ++ c).length + a'.length, l), (a.length, j)] := by
      simpa [Nat.add_assoc] using SliceIso.exchange a j (c ++ a') l c'
    have hr : run (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        [((a ++ j.dom ++ c).length + a'.length, l)] =
          some (a ++ j.dom ++ c ++ (a' ++ l.cod ++ c')) := by
      rw [runs_cons, show step (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        ((a ++ j.dom ++ c).length + a'.length, l) = some _ by
          simpa using step_shift (step_append a' c' l) (a ++ j.dom ++ c) []]
      simp
    have h₂ := (ih hl).append_left hr
    have h₃ := h₁.append_right (PlanarWebSignature.shift (a ++ j.cod ++ c).length b)
    simp only [PlanarWebSignature.shift, List.map_cons, List.cons_append, List.nil_append]
      at h₂ h₃ ⊢
    exact h₃.trans h₂

/-- Lists of slices on disjoint sets of strands commute. -/
theorem exchange_list {u u' v v' : List S.Colour} {a b : List S.Slice}
    (ha : run u a = some u') (hb : run v b = some v') :
    SliceIso (u ++ v) (a ++ PlanarWebSignature.shift u'.length b)
      (PlanarWebSignature.shift u.length b ++ a) := by
  induction a generalizing u with
  | nil =>
    obtain rfl := Option.some.inj ha
    simpa using SliceIso.refl _ _
  | cons s a ih =>
    obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.1 ha
    have hs : run (u ++ v) [s] = some (m ++ v) := by
      have h := step_shift hm [] v
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
      rw [runs_cons, h]
      rfl
    have h₁ := (ih hl).append_left hs
    have h₂ := (exchange_slice hm hb).append_right a
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Lists of slices on sets of strands with further strands between them commute. -/
theorem exchange_apart (x : List S.Colour) {u u' v v' : List S.Colour} (y : List S.Colour)
    (z : List S.Colour) {a b : List S.Slice} (ha : run u a = some u') (hb : run v b = some v') :
    SliceIso (x ++ u ++ y ++ v ++ z)
      (PlanarWebSignature.shift x.length a ++
        PlanarWebSignature.shift (x.length + u'.length + y.length) b)
      (PlanarWebSignature.shift (x.length + u.length + y.length) b ++
        PlanarWebSignature.shift x.length a) := by
  have h := (exchange_list ha (runs_shift hb y [])).shift x z
  simpa [shift_append, shift_shift, Nat.add_assoc] using h

/-- Isotopic lists of slices give one class of webs. -/
theorem class_eq {t : List S.Colour} (h : SliceIso w a b) (ha : run w a = some t)
    (hb : run w b = some t) :
    (Quot.mk _ (webOf a ha) : S.WebClass w t) = Quot.mk _ (webOf b hb) := by
  refine Quot.eqvGen_sound ?_
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact (ih hb ha).symm _ _
  | trans h₁ _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ ha (h₁.runs_eq.symm.trans ha)) (ih₂ (h₁.runs_eq.symm.trans ha) hb)
  | @move m p a b s hp hm =>
    cases hm with
    | mk l r h =>
      obtain ⟨hx, hy⟩ := h.isWeb
      refine .rel _ _ ⟨l, r, _, _, _, _, layersOf w p, layersOf (l ++ _ ++ r) s, h, hx, hy,
        isWeb_layersOf hp, isWeb_layersOf ?_, ?_, ?_⟩
      · rw [List.append_assoc, runs_append, hp, Option.bind_some, runs_append,
          runs_shift (runs_slicesOf hx) l r, Option.bind_some] at ha
        exact ha
      · show layersOf _ _ = _
        rw [List.append_assoc, layersOf_append hp,
          layersOf_append (runs_shift (runs_slicesOf hx) l r), layersOf_shift l r hx]
        simp
      · show layersOf _ _ = _
        rw [List.append_assoc, layersOf_append hp,
          layersOf_append (runs_shift (runs_slicesOf hy) l r), layersOf_shift l r hy]
        simp

end SliceIso

/-- A picture among the slices of a web is contained in it. -/
theorem contains_of_sliceIso {s t s' t' l r : List S.Colour} {d : S.Web s t} {P : S.Web s' t'}
    {pre post : List S.Slice} (hpre : run s pre = some (l ++ s' ++ r))
    (h : SliceIso s (slicesOf d.1) (pre ++ shift l.length (slicesOf P.1) ++ post)) :
    Contains d P := by
  have hd := runs_slicesOf d.2
  have hx := runs_shift (runs_slicesOf P.2) l r
  have hall := h.runs_eq.symm.trans hd
  have hpost : run (l ++ t' ++ r) post = some t := by
    rwa [List.append_assoc, runs_append, hpre, Option.bind_some, runs_append, hx,
      Option.bind_some] at hall
  refine ⟨l, r, layersOf s pre, layersOf (l ++ t' ++ r) post, webOf _ hall, isWeb_layersOf hpre,
    isWeb_layersOf hpost, ?_, ?_⟩
  · show layersOf _ _ = _
    rw [List.append_assoc, layersOf_append hpre, layersOf_append hx, layersOf_shift l r P.2]
    simp
  · have e := h.class_eq hd hall
    rw [webOf_slicesOf] at e
    exact Quot.eqvGen_exact e

end Skein.PlanarWebSignature
