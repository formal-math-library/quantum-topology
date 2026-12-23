/-
The parity of the crossings of the pieces of a closed curve cut at the edges of a triangulation.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Order parity of a cut closed curve

A closed curve cut at the edges of a triangulation is recorded by the list of its steps `(f, a, b)`
(it enters the face `f` through the side `a` and leaves through the side `b`) with the position of
each entry on its side.  The boundary of a face is ordered by the side and the position on it.  The
order parity of the list of all ends of pieces is the number, modulo `2`, of pairs of ends in one
face of which the first in the list is the smaller.  It is the crossing number of straight pieces
plus the number of pieces running upwards.

## Main statements

* `Surface.orderParity_ends_rotate`: the parity does not depend on the first piece.
* `Surface.orderParity_ends_merge`: removing a piece which returns to its side changes it by `1`.
* `Surface.orderParity_ends_congr`: it depends on the steps only, not on the positions.
-/

open Classical

noncomputable section

namespace Surface

variable {F : Type*}

/-- An end of a piece: a side of a face and a position on it. -/
abbrev PieceEnd (F : Type*) := (F × Fin 3) × ℝ

/-- A step with the position of its entry. -/
abbrev PlacedStep (F : Type*) := (F × Fin 3 × Fin 3) × ℝ

/-- `1` when both ends lie in one face and `e` comes before `e'` on its boundary. -/
def endLT (e e' : PieceEnd F) : ZMod 2 :=
  if e.1.1 = e'.1.1 ∧ (e.1.2 < e'.1.2 ∨ e.1.2 = e'.1.2 ∧ e.2 < e'.2) then 1 else 0

/-- The parity of the pairs of ends of one face in increasing order. -/
def orderParity : List (PieceEnd F) → ZMod 2
  | [] => 0
  | e :: l => (l.map (endLT e)).sum + orderParity l

/-- The parity of the pairs with one end in each of two lists. -/
def crossParity (l l' : List (PieceEnd F)) : ZMod 2 :=
  (l.map fun x => (l'.map (endLT x)).sum).sum

/-- The order parity of a concatenation. -/
theorem orderParity_append (l l' : List (PieceEnd F)) :
    orderParity (l ++ l') = orderParity l + orderParity l' + crossParity l l' := by
  induction l with
  | nil => simp [orderParity, crossParity]
  | cons a l ih =>
    simp only [List.cons_append, orderParity, List.map_append, List.sum_append, ih, crossParity,
      List.map_cons, List.sum_cons]
    abel

/-- Two different ends of one face are in increasing order one way round. -/
theorem endLT_add_endLT {x y : PieceEnd F} (h : x ≠ y) :
    endLT x y + endLT y x = if x.1.1 = y.1.1 then 1 else 0 := by
  obtain ⟨⟨f, a⟩, z⟩ := x
  obtain ⟨⟨g, b⟩, w⟩ := y
  by_cases hf : f = g
  · subst hf
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [endLT, hab, hab.ne', hab.not_gt]
    · have hzw : z ≠ w := fun e => h (by rw [e])
      rcases hzw.lt_or_gt with hz | hz <;> simp [endLT, hz, hz.not_gt]
    · simp [endLT, hab, hab.ne', hab.not_gt]
  · simp [endLT, hf, Ne.symm hf]

/-- In `ZMod 2` an element added to itself vanishes. -/
theorem add_self_zmod_two (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- The two ends of one piece compare alike with a further end, both ways round. -/
theorem crossParity_pair_comm {x₁ x₂ : PieceEnd F} (hx : x₁.1.1 = x₂.1.1)
    (l : List (PieceEnd F)) (h₁ : x₁ ∉ l) (h₂ : x₂ ∉ l) :
    crossParity [x₁, x₂] l = crossParity l [x₁, x₂] := by
  induction l with
  | nil => simp [crossParity]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at h₁ h₂
    have hl := ih h₁.2 h₂.2
    simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hl ⊢
    have e₁ := endLT_add_endLT h₁.1
    have e₂ := endLT_add_endLT h₂.1
    rw [hx] at e₁
    have key : endLT x₁ y + endLT x₂ y = endLT y x₁ + endLT y x₂ := by
      refine CharTwo.add_eq_zero.1 ?_
      rw [show endLT x₁ y + endLT x₂ y + (endLT y x₁ + endLT y x₂) =
        (endLT x₁ y + endLT y x₁) + (endLT x₂ y + endLT y x₂) by abel, e₁, e₂, add_self_zmod_two]
    calc endLT x₁ y + (l.map (endLT x₁)).sum + (endLT x₂ y + (l.map (endLT x₂)).sum) =
          (endLT x₁ y + endLT x₂ y) + ((l.map (endLT x₁)).sum + (l.map (endLT x₂)).sum) := by abel
      _ = _ := by rw [key, hl]

/-- Moving the ends of one piece from the front to the back. -/
theorem orderParity_pair_append {x₁ x₂ : PieceEnd F} (hx : x₁.1.1 = x₂.1.1)
    (l : List (PieceEnd F)) (h₁ : x₁ ∉ l) (h₂ : x₂ ∉ l) :
    orderParity ([x₁, x₂] ++ l) = orderParity (l ++ [x₁, x₂]) := by
  rw [orderParity_append, orderParity_append, crossParity_pair_comm hx l h₁ h₂]
  abel

/-! ### The ends of a cut closed curve -/

/-- The entry of a placed step. -/
def startEnd (s : PlacedStep F) : PieceEnd F :=
  ((s.1.1, s.1.2.1), s.2)

/-- The exit of a placed step when the next one enters at the position `w`. -/
def stopEnd (s : PlacedStep F) (w : ℝ) : PieceEnd F :=
  ((s.1.1, s.1.2.2), 1 - w)

/-- The position of the entry after a step. -/
def nextPos : List (PlacedStep F) → ℝ → ℝ
  | [], w => w
  | s :: _, _ => s.2

/-- The ends of the pieces of a chain of steps, followed by an entry at the position `w`. -/
def endsFrom : List (PlacedStep F) → ℝ → List (PieceEnd F)
  | [], _ => []
  | s :: l, w => startEnd s :: stopEnd s (nextPos l w) :: endsFrom l w

/-- The ends of the pieces of a closed curve. -/
def ends (l : List (PlacedStep F)) : List (PieceEnd F) :=
  endsFrom l (nextPos l 0)

/-- The ends of a chain with a last step. -/
theorem endsFrom_concat (l : List (PlacedStep F)) (s : PlacedStep F) (w : ℝ) :
    endsFrom (l ++ [s]) w = endsFrom l s.2 ++ [startEnd s, stopEnd s w] := by
  induction l with
  | nil => simp [endsFrom, nextPos]
  | cons a l ih => cases l <;> simp_all [endsFrom, nextPos]

/-- **The order parity does not depend on the first piece.** -/
theorem orderParity_ends_rotate (s : PlacedStep F) (l : List (PlacedStep F))
    (hnd : (ends (s :: l)).Nodup) :
    orderParity (ends (s :: l)) = orderParity (ends (l ++ [s])) := by
  have h : ends (s :: l) = [startEnd s, stopEnd s (nextPos l s.2)] ++ endsFrom l s.2 := rfl
  have h' : ends (l ++ [s]) = endsFrom l s.2 ++ [startEnd s, stopEnd s (nextPos l s.2)] := by
    rw [ends, endsFrom_concat]
    cases l <;> simp [nextPos]
  rw [h, List.nodup_append] at hnd
  rw [h, h']
  refine orderParity_pair_append (x₁ := startEnd s) (x₂ := stopEnd s (nextPos l s.2)) rfl _ ?_ ?_
  · exact fun hm => hnd.2.2 _ (by simp) _ hm rfl
  · exact fun hm => hnd.2.2 _ (by simp) _ hm rfl

/-- `M` pairs the sides which are glued. -/
structure IsPairing (M : F × Fin 3 → F × Fin 3 → Prop) : Prop where
  /-- Gluing is symmetric. -/
  symm : ∀ {p q}, M p q → M q p
  /-- No side is glued to itself. -/
  ne : ∀ {p q}, M p q → p ≠ q
  /-- A side is glued to one side at most. -/
  unique : ∀ {p q q'}, M p q → M p q' → q = q'

/-- The step `s` is followed by the steps `l`, the last of which leaves through the side glued to
`t`. -/
def Follows (M : F × Fin 3 → F × Fin 3 → Prop) :
    (F × Fin 3 × Fin 3) → List (PlacedStep F) → F × Fin 3 → Prop
  | s, [], t => M (s.1, s.2.2) t
  | s, r :: l, t => M (s.1, s.2.2) (r.1.1, r.1.2.1) ∧ Follows M r.1 l t

variable {M : F × Fin 3 → F × Fin 3 → Prop}

/-- Ends on different sides compare alike at all positions. -/
theorem endLT_of_ne {q r : F × Fin 3} (hqr : q ≠ r) (v v' y y' : ℝ) :
    endLT (q, v) (r, y) = endLT (q, v') (r, y') := by
  simp only [endLT]
  by_cases h : q.1 = r.1 ∧ q.2 = r.2
  · exact absurd (Prod.ext h.1 h.2) hqr
  · exact if_congr (and_congr_right fun h1 => or_congr_right
      (and_congr_right fun h2 => absurd ⟨h1, h2⟩ h)) rfl rfl

/-- Ends on one side are ordered by their positions. -/
theorem endLT_self_side (q : F × Fin 3) (v y : ℝ) :
    endLT (q, v) (q, y) = if v < y then 1 else 0 := by
  simp [endLT]

/-- Reversing a side reverses the order of the positions on it. -/
theorem endLT_flip (q r : F × Fin 3) {v y : ℝ} :
    endLT (q, 1 - v) (q, 1 - y) = endLT (r, y) (r, v) := by
  rw [endLT_self_side, endLT_self_side]
  exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- The comparisons of one end with the four ends at two cut points of one edge agree at the two
sides of a further cut point. -/
theorem gapWeight_mirror (hM : IsPairing M) {g f : F × Fin 3} (hgf : M g f) (u u' : ℝ)
    {p p' : F × Fin 3} (hp : M p p') (z : ℝ) (hg : p = g → u ≠ z ∧ u' ≠ z)
    (hf : p = f → 1 - u ≠ z ∧ 1 - u' ≠ z) :
    endLT (g, u) (p, z) + endLT (f, 1 - u) (p, z) + endLT (g, u') (p, z) +
        endLT (f, 1 - u') (p, z) =
      endLT (g, u) (p', 1 - z) + endLT (f, 1 - u) (p', 1 - z) + endLT (g, u') (p', 1 - z) +
        endLT (f, 1 - u') (p', 1 - z) := by
  have base : ∀ q : F × Fin 3, q ≠ g → q ≠ f → ∀ z : ℝ,
      endLT (g, u) (q, z) + endLT (f, 1 - u) (q, z) + endLT (g, u') (q, z) +
        endLT (f, 1 - u') (q, z) = 0 := by
    intro q hg hf z
    rw [endLT_of_ne (Ne.symm hg) u' u z z, endLT_of_ne (Ne.symm hf) (1 - u') (1 - u) z z]
    generalize endLT (g, u) (q, z) = a, endLT (f, 1 - u) (q, z) = b
    revert a b; decide
  have hit : ∀ z : ℝ, u ≠ z → u' ≠ z →
      endLT (g, u) (g, z) + endLT (f, 1 - u) (g, z) + endLT (g, u') (g, z) +
        endLT (f, 1 - u') (g, z) =
      endLT (g, u) (f, 1 - z) + endLT (f, 1 - u) (f, 1 - z) + endLT (g, u') (f, 1 - z) +
        endLT (f, 1 - u') (f, 1 - z) := by
    intro z hu hu'
    rw [endLT_of_ne (hM.ne hgf).symm (1 - u') (1 - u) z z,
      endLT_of_ne (hM.ne hgf) u' u (1 - z) (1 - z), endLT_flip f g, endLT_flip f g,
      endLT_self_side, endLT_self_side, endLT_self_side, endLT_self_side]
    generalize endLT (f, 1 - u) (g, z) = b, endLT (g, u) (f, 1 - z) = a
    rcases hu.lt_or_gt with h | h <;> rcases hu'.lt_or_gt with h' | h' <;>
      simp only [h, h', h.not_gt, h'.not_gt, if_true, if_false] <;> revert a b <;> decide
  by_cases h1 : p = g
  · subst h1
    obtain rfl := hM.unique hgf hp
    exact hit z (hg rfl).1 (hg rfl).2
  by_cases h2 : p = f
  · subst h2
    obtain rfl := hM.unique (hM.symm hgf) hp
    have h := hit (1 - z) (fun e => (hf rfl).1 (by linarith)) fun e => (hf rfl).2 (by linarith)
    rwa [sub_sub_cancel, eq_comm] at h
  have h1' : p' ≠ g := fun e => h2 (hM.unique (hM.symm (e ▸ hp)) hgf)
  have h2' : p' ≠ f := fun e => h1 (hM.unique (hM.symm (e ▸ hp)) (hM.symm hgf))
  rw [base p h1 h2, base p' h1' h2']

/-! ### The ends ordered by the cut points -/

/-- A list of pairs of ends in which the two sides of each cut point are neighbours. -/
inductive IsCutList (M : F × Fin 3 → F × Fin 3 → Prop) :
    List (PieceEnd F × PieceEnd F) → Prop
  /-- The empty list. -/
  | nil : IsCutList M []
  /-- A cut point in two positions on one edge, before a list of cut points. -/
  | cut {q q' : F × Fin 3} (h : M q q') (z z' : ℝ) {P : List (PieceEnd F × PieceEnd F)} :
      IsCutList M P → IsCutList M (((q, z), (q, z')) :: ((q', 1 - z), (q', 1 - z')) :: P)

/-- The ends after the entry of `s`, closed up by the entry at `t` in the position `w`. -/
def cutEnds (s : PlacedStep F) (l : List (PlacedStep F)) (t : F × Fin 3) (w : ℝ) :
    List (PieceEnd F) :=
  stopEnd s (nextPos l w) :: (endsFrom l w ++ [(t, w)])

/-- The ends of a chain in two placements form a list of cut points. -/
theorem isCutList_zip_cutEnds {s s' : PlacedStep F} {l l' : List (PlacedStep F)} {t : F × Fin 3}
    (hs : s.1 = s'.1) (hl : l.map Prod.fst = l'.map Prod.fst) (h : Follows M s.1 l t) (w w' : ℝ) :
    IsCutList M ((cutEnds s l t w).zip (cutEnds s' l' t w')) := by
  induction l generalizing s s' l' with
  | nil =>
    obtain rfl : l' = [] := by simpa using hl.symm
    have := IsCutList.cut (M := M) h (1 - w) (1 - w') IsCutList.nil
    simpa [cutEnds, endsFrom, stopEnd, nextPos, ← hs] using this
  | cons r l ih =>
    obtain _ | ⟨r', l'⟩ := l'
    · simp at hl
    simp only [List.map_cons, List.cons.injEq] at hl
    have := IsCutList.cut (M := M) h.1 (1 - r.2) (1 - r'.2) (ih hl.1 hl.2 h.2)
    simpa [cutEnds, endsFrom, stopEnd, startEnd, nextPos, ← hs, ← hl.1] using this

/-- A function which takes equal values at the two sides of every cut point sums to `0`. -/
theorem IsCutList.sum_map_eq_zero {P : List (PieceEnd F × PieceEnd F)} (hP : IsCutList M P)
    (φ : PieceEnd F → ZMod 2)
    (hφ : ∀ q q' z, M q q' → (q, z) ∈ P.map Prod.fst → φ (q, z) = φ (q', 1 - z)) :
    ((P.map Prod.fst).map φ).sum = 0 := by
  induction hP with
  | nil => rfl
  | @cut q q' h z z' P _ ih =>
    have hP := ih fun a b y hab hy => hφ a b y hab (by simp [hy])
    simp only [List.map_cons, List.sum_cons] at hP ⊢
    rw [hP, add_zero, hφ q q' z h (by simp), add_self_zmod_two]

/-- **Removing a piece which returns to its side changes the order parity by `1`.** -/
theorem orderParity_ends_merge (hM : IsPairing M) {f g : F} {a b c d : Fin 3} {v u u' : ℝ}
    {l : List (PlacedStep F)} (hbc : M (f, b) (g, c)) (hl : Follows M (f, b, d) l (f, a))
    (hnd : (ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l)).Nodup) :
    orderParity (ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l)) =
      orderParity (ends (((f, a, d), v) :: l)) + 1 := by
  set R := stopEnd ((f, b, d), u') (nextPos l v) :: endsFrom l v with hR
  set m : List (PieceEnd F) :=
    [((f, b), 1 - u), ((g, c), u), ((g, c), 1 - u'), ((f, b), u')] with hm
  set e : PieceEnd F := ((f, a), v) with he
  have h1 : ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l) = e :: (m ++ R) := rfl
  have h2 : ends (((f, a, d), v) :: l) = e :: R := rfl
  rw [h1] at hnd ⊢
  rw [h2]
  obtain ⟨hee, hmR⟩ := List.nodup_cons.1 hnd
  obtain ⟨hm', -, hdisj⟩ := List.nodup_append.1 hmR
  have huu : u ≠ 1 - u' := by
    intro heq
    simp [hm, heq] at hm'
  have hgap : orderParity m = 1 := by
    have hsame : endLT ((f, b), 1 - u) ((f, b), u') + endLT ((g, c), u) ((g, c), 1 - u') = 1 := by
      rw [endLT_self_side, endLT_self_side]
      rcases huu.lt_or_gt with h | h
      · rw [if_neg (by linarith : ¬ 1 - u < u'), if_pos h, zero_add]
      · rw [if_pos (by linarith : 1 - u < u'), if_neg h.not_gt, add_zero]
    have hne : ((f, b) : F × Fin 3) ≠ (g, c) := hM.ne hbc
    simp only [hm, orderParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [endLT_of_ne hne (1 - u) (1 - u) (1 - u') u, endLT_of_ne hne.symm u (1 - u') u' u']
    rw [← hsame]
    generalize endLT ((f, b), 1 - u) ((g, c), u) = x, endLT ((g, c), 1 - u') ((f, b), u') = y,
      endLT ((f, b), 1 - u) ((f, b), u') = p, endLT ((g, c), u) ((g, c), 1 - u') = q
    revert x y p q; decide
  set φ : PieceEnd F → ZMod 2 := fun y => (m.map fun x => endLT x y).sum with hφ
  have hcross : ∀ L, crossParity m L = (L.map φ).sum := by
    intro L
    induction L with
    | nil => simp [crossParity, hm]
    | cons y L ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp only [crossParity, hφ, hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      abel
  have hea : (m.map (endLT e)).sum = φ e := by
    have key : ∀ x ∈ m, endLT e x = endLT x e + if (f = x.1.1) then 1 else 0 := by
      intro x hx
      have hxe : e ≠ x := fun h => hee (by simp [h, hx])
      have := endLT_add_endLT hxe
      simp only [he] at this ⊢
      rw [← this, add_left_comm, add_self_zmod_two, add_zero]
    simp only [hφ, hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at key ⊢
    rw [key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp)]
    generalize (if f = f then (1 : ZMod 2) else 0) = x, (if f = g then (1 : ZMod 2) else 0) = y,
      endLT ((f, b), 1 - u) e = p, endLT ((g, c), u) e = q,
      endLT ((g, c), 1 - u') e = r, endLT ((f, b), u') e = k
    revert x y p q r k; decide
  have hsum : (R.map φ).sum + φ e = 0 := by
    have hP := isCutList_zip_cutEnds (s := ((f, b, d), u')) (s' := ((f, b, d), u')) rfl
      (rfl : l.map Prod.fst = _) hl v v
    have hc : cutEnds ((f, b, d), u') l (f, a) v = R ++ [e] := rfl
    rw [hc] at hP
    have := hP.sum_map_eq_zero φ ?_
    · rwa [List.map_fst_zip le_rfl, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at this
    intro q q' z hq hz
    rw [List.map_fst_zip le_rfl] at hz
    have hout : ∀ x ∈ m, x ≠ (q, z) := by
      intro x hx hxz
      rcases List.mem_append.1 hz with hzR | hze
      · exact hdisj x hx _ hzR hxz
      · rw [List.mem_singleton.1 hze] at hxz
        exact hee (by simp [← hxz, hx])
    have key := gapWeight_mirror hM (hM.symm hbc) u (1 - u') hq z
      (fun hqg => ⟨fun hh => hout ((g, c), u) (by simp [hm]) (by rw [hqg, ← hh]),
        fun hh => hout ((g, c), 1 - u') (by simp [hm]) (by rw [hqg, ← hh])⟩)
      (fun hqf => ⟨fun hh => hout ((f, b), 1 - u) (by simp [hm]) (by rw [hqf, ← hh]),
        fun hh => hout ((f, b), u') (by simp [hm]) (by rw [hqf, ← hh, sub_sub_cancel])⟩)
    rw [sub_sub_cancel] at key
    simp only [hφ, hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linear_combination key
  simp only [orderParity, List.map_append, List.sum_append, orderParity_append, hea, hgap, hcross]
  linear_combination hsum

/-- The steps close up to a curve. -/
def IsClosedRoute (M : F × Fin 3 → F × Fin 3 → Prop) : List (PlacedStep F) → Prop
  | [] => True
  | s :: l => Follows M s.1 l (s.1.1, s.1.2.1)

/-- A chain with a last step. -/
theorem follows_concat (l : List (PlacedStep F)) (r : PlacedStep F) (t : F × Fin 3)
    (s : F × Fin 3 × Fin 3) :
    Follows M s (l ++ [r]) t ↔
      Follows M s l (r.1.1, r.1.2.1) ∧ M (r.1.1, r.1.2.2) t := by
  induction l generalizing s with
  | nil => simp [Follows]
  | cons a l ih => simp [Follows, ih, and_assoc]

/-- A closed chain can be read from its second step. -/
theorem IsClosedRoute.rotate {s : PlacedStep F} {l : List (PlacedStep F)}
    (h : IsClosedRoute M (s :: l)) : IsClosedRoute M (l ++ [s]) := by
  cases l with
  | nil => exact h
  | cons r l =>
    rw [List.cons_append]
    exact (follows_concat l s _ _).2 ⟨h.2, h.1⟩

/-- Reading a closed chain from its second step permutes the ends. -/
theorem ends_rotate_perm (s : PlacedStep F) (l : List (PlacedStep F)) :
    List.Perm (ends (s :: l)) (ends (l ++ [s])) := by
  have h' : ends (l ++ [s]) = endsFrom l s.2 ++ [startEnd s, stopEnd s (nextPos l s.2)] := by
    rw [ends, endsFrom_concat]
    cases l <;> simp [nextPos]
  rw [h']
  exact (List.perm_append_comm (l₁ := [startEnd s, stopEnd s (nextPos l s.2)])
    (l₂ := endsFrom l s.2))

/-- The ends stay different after removing a piece which returns to its side. -/
theorem nodup_ends_merge {f g : F} {a b c d : Fin 3} {v u u' : ℝ} {l : List (PlacedStep F)}
    (hnd : (ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l)).Nodup) :
    (ends (((f, a, d), v) :: l)).Nodup := by
  have h1 : ends (((f, a, d), v) :: l) =
      ((f, a), v) :: ((f, d), 1 - nextPos l v) :: endsFrom l v := rfl
  have h2 : ends (((f, a, b), v) :: ((g, c, c), u) :: ((f, b, d), u') :: l) =
      ((f, a), v) :: ([((f, b), 1 - u), ((g, c), u), ((g, c), 1 - u'), ((f, b), u')] ++
        ((f, d), 1 - nextPos l v) :: endsFrom l v) := rfl
  rw [h2] at hnd
  rw [h1]
  exact hnd.sublist (List.Sublist.cons_cons _ (List.sublist_append_right _ _))

/-- A curve of two pieces which both return has the parity `0`. -/
theorem orderParity_ends_two (hM : IsPairing M) {f g : F} {b c : Fin 3} {u u' : ℝ}
    (h : M (f, b) (g, c)) (hnd : (ends [((f, b, b), u'), ((g, c, c), u)]).Nodup) :
    orderParity (ends [((f, b, b), u'), ((g, c, c), u)]) = 0 := by
  have hne : ((f, b) : F × Fin 3) ≠ (g, c) := hM.ne h
  have huu : u' ≠ 1 - u := by
    intro heq
    simp [ends, endsFrom, startEnd, stopEnd, nextPos, heq] at hnd
  have hsame : endLT ((f, b), u') ((f, b), 1 - u) = endLT ((g, c), u) ((g, c), 1 - u') := by
    rw [endLT_self_side, endLT_self_side]
    exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
  simp only [ends, endsFrom, startEnd, stopEnd, nextPos, orderParity, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [endLT_of_ne hne u' (1 - u) (1 - u') u, endLT_of_ne hne u' (1 - u) u u,
    endLT_of_ne hne (1 - u) (1 - u) (1 - u') u, hsame]
  generalize endLT ((f, b), 1 - u) ((g, c), u) = x, endLT ((g, c), u) ((g, c), 1 - u') = y
  revert x y; decide

/-! ### Independence of the positions -/

/-- The change of the order parity between two placements. -/
def placementParity (P : List (PieceEnd F × PieceEnd F)) : ZMod 2 :=
  orderParity (P.map Prod.fst) + orderParity (P.map Prod.snd)

/-- The change of the order of two ends between two placements. -/
def flipParity (x y : PieceEnd F × PieceEnd F) : ZMod 2 :=
  endLT x.1 y.1 + endLT x.2 y.2

/-- Two ends which keep their sides change their order alike both ways round. -/
theorem flipParity_comm {x y : PieceEnd F × PieceEnd F} (hx : x.1.1 = x.2.1) (hy : y.1.1 = y.2.1)
    (h₁ : x.1 ≠ y.1) (h₂ : x.2 ≠ y.2) : flipParity x y = flipParity y x := by
  have e₁ := endLT_add_endLT h₁
  have e₂ := endLT_add_endLT h₂
  rw [← hx, ← hy] at e₂
  simp only [flipParity]
  refine CharTwo.add_eq_zero.1 ?_
  rw [show endLT x.1 y.1 + endLT x.2 y.2 + (endLT y.1 x.1 + endLT y.2 x.2) =
    (endLT x.1 y.1 + endLT y.1 x.1) + (endLT x.2 y.2 + endLT y.2 x.2) by abel, e₁, e₂,
    add_self_zmod_two]

/-- The parity of a list of pairs of ends with a first member. -/
theorem placementParity_cons (x : PieceEnd F × PieceEnd F) (P : List (PieceEnd F × PieceEnd F)) :
    placementParity (x :: P) = (P.map (flipParity x)).sum + placementParity P := by
  rw [show P.map (flipParity x) = P.map fun y => endLT x.1 y.1 + endLT x.2 y.2 from rfl]
  simp only [placementParity, List.map_cons, orderParity, List.map_map, Function.comp_def,
    List.sum_map_add]
  abel

/-- The change between two placements does not depend on the order of the ends. -/
theorem placementParity_perm {P Q : List (PieceEnd F × PieceEnd F)} (h : P.Perm Q)
    (hP : ∀ x ∈ P, x.1.1 = x.2.1) (h₁ : (P.map Prod.fst).Nodup) (h₂ : (P.map Prod.snd).Nodup) :
    placementParity P = placementParity Q := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [placementParity_cons, placementParity_cons, (h.map _).sum_eq,
      ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.1 h₁).2
        (List.nodup_cons.1 h₂).2]
  | swap x y l =>
    simp only [placementParity_cons, List.map_cons, List.sum_cons]
    rw [flipParity_comm (hP y (by simp)) (hP x (by simp))
      (fun e => (List.nodup_cons.1 h₁).1 (by simp [e]))
      (fun e => (List.nodup_cons.1 h₂).1 (by simp [e]))]
    abel
  | trans h h' ih ih' =>
    exact (ih hP h₁ h₂).trans (ih' (fun x hx => hP x (h.mem_iff.2 hx))
      ((h.map _).nodup_iff.1 h₁) ((h.map _).nodup_iff.1 h₂))

/-- An end compares alike, in the two placements, with the two sides of a further cut point. -/
theorem flipParity_cut (hM : IsPairing M) {q q' r r' : F × Fin 3} (hq : M q q') (hr : M r r')
    {z z' w w' : ℝ} (h : q = r → z ≠ w ∧ z' ≠ w') (h' : q = r' → z ≠ 1 - w ∧ z' ≠ 1 - w') :
    flipParity ((q, z), (q, z')) ((r, w), (r, w')) +
        flipParity ((q, z), (q, z')) ((r', 1 - w), (r', 1 - w')) +
      (flipParity ((q', 1 - z), (q', 1 - z')) ((r, w), (r, w')) +
        flipParity ((q', 1 - z), (q', 1 - z')) ((r', 1 - w), (r', 1 - w'))) = 0 := by
  have off : ∀ {s t : F × Fin 3}, s ≠ t → ∀ a a' c c' : ℝ,
      flipParity ((s, a), (s, a')) ((t, c), (t, c')) = 0 := by
    intro s t hst a a' c c'
    rw [flipParity, endLT_of_ne hst a a' c c', add_self_zmod_two]
  have same : ∀ (s t : F × Fin 3) {a a' c c' : ℝ}, a ≠ c → a' ≠ c' →
      flipParity ((s, a), (s, a')) ((s, c), (s, c')) +
        flipParity ((t, 1 - a), (t, 1 - a')) ((t, 1 - c), (t, 1 - c')) = 0 := by
    intro s t a a' c c' h₁ h₂
    simp only [flipParity]
    rw [endLT_flip t s, endLT_flip t s]
    have e₁ := endLT_add_endLT (x := ((s, a) : PieceEnd F)) (y := (s, c)) (by simp [h₁])
    have e₂ := endLT_add_endLT (x := ((s, a') : PieceEnd F)) (y := (s, c')) (by simp [h₂])
    rw [show endLT (s, a) (s, c) + endLT (s, a') (s, c') + (endLT (s, c) (s, a) +
      endLT (s, c') (s, a')) = (endLT (s, a) (s, c) + endLT (s, c) (s, a)) +
        (endLT (s, a') (s, c') + endLT (s, c') (s, a')) by abel, e₁, e₂]
    exact add_self_zmod_two _
  by_cases h1 : q = r
  · subst h1
    obtain rfl := hM.unique hq hr
    rw [off (hM.ne hq), off (hM.ne hq).symm, add_zero, zero_add]
    exact same q q' (h rfl).1 (h rfl).2
  by_cases h2 : q = r'
  · subst h2
    obtain rfl := hM.unique hq (hM.symm hr)
    rw [off (hM.ne hq), off (hM.ne hq).symm, zero_add, add_zero]
    have := same q q' (h' rfl).1 (h' rfl).2
    rwa [sub_sub_cancel, sub_sub_cancel] at this
  have h3 : q' ≠ r := fun e => h2 (hM.unique (hM.symm hq) (e ▸ hr))
  have h4 : q' ≠ r' := fun e => h1 (hM.unique (hM.symm hq) (e ▸ hM.symm hr))
  rw [off h1, off h2, off h3, off h4, add_zero, add_zero]

/-- A list of cut points has equal parities in the two placements. -/
theorem IsCutList.placementParity_eq_zero (hM : IsPairing M) {P : List (PieceEnd F × PieceEnd F)}
    (hP : IsCutList M P) (h₁ : (P.map Prod.fst).Nodup) (h₂ : (P.map Prod.snd).Nodup) :
    placementParity P = 0 := by
  induction hP with
  | nil => simp [placementParity, orderParity]
  | @cut q q' h z z' P hP ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at h₁ h₂
    rw [placementParity_cons, placementParity_cons, ih h₁.2.2 h₂.2.2, List.map_cons, List.sum_cons,
      add_zero, flipParity, endLT_of_ne (hM.ne h) z z' (1 - z) (1 - z'), add_self_zmod_two,
      zero_add]
    have aux : ∀ {Q}, IsCutList M Q → (q, z) ∉ Q.map Prod.fst → (q, z') ∉ Q.map Prod.snd →
        (Q.map (flipParity ((q, z), (q, z')))).sum +
          (Q.map (flipParity ((q', 1 - z), (q', 1 - z')))).sum = 0 := by
      intro Q hQ
      induction hQ with
      | nil => simp
      | @cut r r' hr w w' Q hQ ih =>
        intro n₁ n₂
        simp only [List.map_cons, List.mem_cons, not_or] at n₁ n₂
        have key := flipParity_cut hM h hr (z := z) (z' := z') (w := w) (w' := w')
          (fun e => ⟨fun e' => n₁.1 (by rw [e, e']), fun e' => n₂.1 (by rw [e, e'])⟩)
          (fun e => ⟨fun e' => n₁.2.1 (by rw [e, e']), fun e' => n₂.2.1 (by rw [e, e'])⟩)
        simp only [List.map_cons, List.sum_cons]
        linear_combination key + ih n₁.2.2 n₂.2.2
    exact aux hP h₁.1.2 h₂.1.2

/-- Two placements have as many ends. -/
theorem length_endsFrom (l : List (PlacedStep F)) (w : ℝ) :
    (endsFrom l w).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [endsFrom, ih, mul_add]

/-- Ends paired with those in another placement keep their sides. -/
theorem side_eq_of_mem_zip {l l' : List (PlacedStep F)} (hl : l.map Prod.fst = l'.map Prod.fst)
    (w w' : ℝ) : ∀ x ∈ (endsFrom l w).zip (endsFrom l' w'), x.1.1 = x.2.1 := by
  induction l generalizing l' with
  | nil => simp [endsFrom]
  | cons s l ih =>
    obtain _ | ⟨s', l'⟩ := l'
    · simp at hl
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [endsFrom, List.zip_cons_cons, List.mem_cons]
    rintro x (rfl | rfl | hx)
    · simp [startEnd, hl.1]
    · simp [stopEnd, hl.1]
    · exact ih hl.2 x hx

/-- **The order parity depends on the steps only.** -/
theorem orderParity_ends_congr (hM : IsPairing M) {L L' : List (PlacedStep F)}
    (hL : L.map Prod.fst = L'.map Prod.fst) (h : IsClosedRoute M L) (hnd : (ends L).Nodup)
    (hnd' : (ends L').Nodup) : orderParity (ends L) = orderParity (ends L') := by
  have hlen : (ends L).length = (ends L').length := by
    rw [ends, ends, length_endsFrom, length_endsFrom, ← List.length_map Prod.fst, hL,
      List.length_map]
  have h1 : ((ends L).zip (ends L')).map Prod.fst = ends L := List.map_fst_zip hlen.le
  have h2 : ((ends L).zip (ends L')).map Prod.snd = ends L' := List.map_snd_zip hlen.ge
  refine CharTwo.add_eq_zero.1 ?_
  suffices placementParity ((ends L).zip (ends L')) = 0 by rwa [placementParity, h1, h2] at this
  obtain _ | ⟨s, l⟩ := L
  · simp [ends, endsFrom, placementParity, orderParity]
  obtain _ | ⟨s', l'⟩ := L'
  · simp at hL
  have hL' := hL
  simp only [List.map_cons, List.cons.injEq] at hL'
  have hcut := isCutList_zip_cutEnds hL'.1 hL'.2 h s.2 s'.2
  have hst : startEnd s = ((s.1.1, s.1.2.1), s.2) := rfl
  have hst' : startEnd s' = ((s.1.1, s.1.2.1), s'.2) := by rw [startEnd, hL'.1]
  have hperm : List.Perm ((ends (s :: l)).zip (ends (s' :: l')))
      ((cutEnds s l (s.1.1, s.1.2.1) s.2).zip (cutEnds s' l' (s.1.1, s.1.2.1) s'.2)) := by
    have hlen' : (stopEnd s (nextPos l s.2) :: endsFrom l s.2).length =
        (stopEnd s' (nextPos l' s'.2) :: endsFrom l' s'.2).length := by
      simpa [ends, endsFrom, nextPos] using hlen
    rw [cutEnds, cutEnds, ← List.cons_append, ← List.cons_append, List.zip_append hlen', ← hst,
      ← hst']
    show List.Perm ((startEnd s, startEnd s') :: _) _
    exact (List.perm_append_comm (l₁ := [(startEnd s, startEnd s')]))
  rw [placementParity_perm hperm (side_eq_of_mem_zip hL _ _) (by rwa [h1]) (by rwa [h2])]
  exact hcut.placementParity_eq_zero hM ((hperm.map _).nodup_iff.1 (by rwa [h1]))
    ((hperm.map _).nodup_iff.1 (by rwa [h2]))

end Surface
