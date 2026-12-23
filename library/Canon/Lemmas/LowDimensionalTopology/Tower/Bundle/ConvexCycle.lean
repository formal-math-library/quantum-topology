/-
Convex polygons cut by their diagonals.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.ConvexPosition
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.List.Sublists
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Convex polygons cut by their diagonals

Points of the plane listed in the positive sense are the corners of a convex polygon if every
three of them, in the order of the list, turn to the left.  This passes to sublists and to the
rotated list, and a diagonal cuts the polygon into the polygons of the two sublists, which meet in
the diagonal only.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsConvexCycle`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsConvexCycle.rotate`.
* `LowDimensionalTopology.Tower.Bundle.IsConvexCycle.hull_split`, `hull_inter`.
-/

open Set Jordan LowDimensionalTopology.Tower.Plane

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

attribute [local simp] chordSide_left chordSide_right

/-- The signed side in coordinates. -/
theorem chordSide_eq (a b c : ℂ) :
    chordSide a b c = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := by
  simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring


/-- The left side of a line, the other way round. -/
theorem convex_nonpos_chordSide (a b : ℂ) : Convex ℝ {x | chordSide a b x ≤ 0} := by
  simpa only [chordSide_swap b a, neg_nonpos] using convex_nonneg_chordSide b a

/-- A point of a line through two points is a combination of them. -/
theorem eq_combo_of_chordSide_eq_zero {a b c x : ℂ} (hc : chordSide a b c ≠ 0)
    (hx : chordSide a b x = 0) :
    x = (1 - chordSide c a x / chordSide a b c) • a +
      (chordSide c a x / chordSide a b c) • b := by
  simp only [chordSide_eq] at hc hx ⊢
  refine Complex.ext ?_ ?_ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    field_simp
  · linear_combination (c.re - a.re) * hx
  · linear_combination (c.im - a.im) * hx

variable {V : Type*} (p : V → ℂ) {l l₁ l₂ : List V} {a b : V}

/-- Every three of the listed points, in their order, turn to the left. -/
def IsConvexCycle (l : List V) : Prop :=
  ∀ a b c, List.Sublist [a, b, c] l → 0 < chordSide (p a) (p b) (p c)

/-- The hull of the listed points. -/
def polygonOf (l : List V) : Set (ℂ) :=
  convexHull ℝ (p '' {v | v ∈ l})

variable {p}

theorem mem_hullOf {v : V} (h : v ∈ l) : p v ∈ polygonOf p l :=
  subset_convexHull ℝ _ (mem_image_of_mem p h)

/-- A convex set with the corners has the polygon. -/
theorem polygonOf_subset {S : Set (ℂ)} (hS : Convex ℝ S) (h : ∀ v ∈ l, p v ∈ S) :
    polygonOf p l ⊆ S :=
  convexHull_min (image_subset_iff.2 h) hS

theorem polygonOf_mono (h : ∀ v ∈ l₁, v ∈ l₂) : polygonOf p l₁ ⊆ polygonOf p l₂ :=
  convexHull_mono (image_mono h)

theorem polygonOf_congr (h : ∀ v, v ∈ l₁ ↔ v ∈ l₂) : polygonOf p l₁ = polygonOf p l₂ :=
  (polygonOf_mono fun v hv => (h v).1 hv).antisymm (polygonOf_mono fun v hv => (h v).2 hv)

namespace IsConvexCycle

theorem sublist (h : IsConvexCycle p l₂) (hl : List.Sublist l₁ l₂) : IsConvexCycle p l₁ :=
  fun _ _ _ ht => h _ _ _ (ht.trans hl)

/-- The list may start at the next corner. -/
theorem rotate (h : IsConvexCycle p (a :: l)) : IsConvexCycle p (l ++ [a]) := by
  intro x y z ht
  obtain ⟨s₁, s₂, he, h₁, h₂⟩ := List.sublist_append_iff.1 ht
  rcases s₂ with _ | ⟨w, s₂⟩
  · rw [List.append_nil] at he
    exact h x y z ((he ▸ h₁).cons a)
  obtain ⟨rfl, rfl⟩ : w = a ∧ s₂ = [] := by
    simpa [List.sublist_cons_iff, List.cons_eq_cons] using h₂
  rcases s₁ with _ | ⟨x', _ | ⟨y', _ | ⟨z', s₁⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq, reduceCtorEq, and_false,
      List.nil_eq, List.append_eq_nil_iff] at he
  obtain ⟨rfl, rfl, rfl, -⟩ := he
  rw [← chordSide_rotate (p x) (p y) (p z), ← chordSide_rotate (p y) (p z) (p x)]
  exact h _ _ _ (h₁.cons_cons z)

/-- The list may start at any corner. -/
theorem rotate_append : ∀ {l₁ l₂ : List V}, IsConvexCycle p (l₁ ++ l₂) →
    IsConvexCycle p (l₂ ++ l₁)
  | [], l₂, h => by simpa using h
  | a :: l₁, l₂, h => by
    have h' : IsConvexCycle p (l₁ ++ (l₂ ++ [a])) := by simpa using rotate h
    simpa using rotate_append h'

/-- The part before a diagonal. -/
theorem left_part (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) :
    IsConvexCycle p (a :: (l₁ ++ [b])) :=
  h.sublist ((List.Sublist.append (List.Sublist.refl l₁)
    ((List.nil_sublist l₂).cons_cons b)).cons_cons a)

/-- The part after a diagonal, as a list from its start. -/
theorem right_part (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) :
    IsConvexCycle p (b :: (l₂ ++ [a])) := by
  have h' : IsConvexCycle p (a :: b :: l₂) :=
    h.sublist ((List.sublist_append_right l₁ (b :: l₂)).cons_cons a)
  simpa using h'.rotate

/-- Corners before the diagonal are to its right. -/
theorem chordSide_neg_left (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) {c : V} (hc : c ∈ l₁) :
    chordSide (p a) (p b) (p c) < 0 := by
  have := h a c b ((List.Sublist.append (List.singleton_sublist.2 hc)
    ((List.nil_sublist l₂).cons_cons b)).cons_cons a)
  rw [← chordSide_rotate (p a) (p b) (p c), chordSide_swap, chordSide_rotate]
  linarith

/-- Corners after the diagonal are to its left. -/
theorem chordSide_pos_right (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) {c : V} (hc : c ∈ l₂) :
    0 < chordSide (p a) (p b) (p c) :=
  h a b c (((List.singleton_sublist.2 hc).cons_cons b).trans
    (List.sublist_append_right l₁ _) |>.cons_cons a)

/-- A point of the polygon on a diagonal's line is on the diagonal. -/
theorem mem_segment (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) (hne : l₂ ≠ [])
    {x : ℂ} (hx : x ∈ polygonOf p (a :: (l₁ ++ b :: l₂)))
    (h0 : chordSide (p a) (p b) x = 0) : x ∈ segment ℝ (p a) (p b) := by
  obtain ⟨c, l₃, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨l₄, d, hd⟩ : ∃ l₄ d, c :: l₃ = l₄ ++ [d] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil c l₃)).symm⟩
  have hbc : 0 < chordSide (p a) (p b) (p c) := h.chordSide_pos_right List.mem_cons_self
  have hdl : d ∈ c :: l₃ := by simp [hd]
  have had : 0 < chordSide (p a) (p b) (p d) := h.chordSide_pos_right hdl
  -- all corners are inside the side after `b` and the side before `a`
  have hside₁ : 0 ≤ chordSide (p b) (p c) x := by
    refine polygonOf_subset (convex_nonneg_chordSide _ _) (fun v hv => ?_) hx
    show 0 ≤ chordSide (p b) (p c) (p v)
    have hrot : IsConvexCycle p (b :: c :: (l₃ ++ a :: l₁)) := by
      have h' : IsConvexCycle p ((a :: l₁) ++ b :: c :: l₃) := by simpa using h
      simpa using rotate_append h'
    have hv' : v = b ∨ v = c ∨ v ∈ l₃ ++ a :: l₁ := by
      simp only [List.mem_cons, List.mem_append] at hv ⊢
      tauto
    rcases hv' with rfl | rfl | hv'
    · simp
    · simp
    · exact (hrot _ _ _ ((List.singleton_sublist.2 hv').cons_cons c |>.cons_cons b)).le
  have hside₂ : 0 ≤ chordSide (p d) (p a) x := by
    refine polygonOf_subset (convex_nonneg_chordSide _ _) (fun v hv => ?_) hx
    show 0 ≤ chordSide (p d) (p a) (p v)
    have hrot : IsConvexCycle p (d :: a :: (l₁ ++ b :: l₄)) := by
      have h' : IsConvexCycle p ((a :: (l₁ ++ b :: l₄)) ++ [d]) := by simpa [hd] using h
      simpa using rotate_append h'
    have hv' : v = d ∨ v = a ∨ v ∈ l₁ ++ b :: l₄ := by
      simp only [hd, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv ⊢
      tauto
    rcases hv' with rfl | rfl | hv'
    · simp
    · simp
    · exact (hrot _ _ _ ((List.singleton_sublist.2 hv').cons_cons a |>.cons_cons d)).le
  have hc0 := hbc.ne'
  have hxe := eq_combo_of_chordSide_eq_zero hc0 h0
  set s := chordSide (p c) (p a) x / chordSide (p a) (p b) (p c) with hs
  have e₁ : chordSide (p b) (p c) x = (1 - s) * chordSide (p a) (p b) (p c) := by
    conv_lhs => rw [hxe]
    rw [chordSide_combination _ _ _ _ (sub_add_cancel 1 s), chordSide_left, chordSide_rotate]
    ring
  have e₂ : chordSide (p d) (p a) x = s * chordSide (p a) (p b) (p d) := by
    conv_lhs => rw [hxe]
    rw [chordSide_combination _ _ _ _ (sub_add_cancel 1 s), chordSide_right,
      ← chordSide_rotate (p d) (p a)]
    ring
  rw [e₁] at hside₁
  rw [e₂] at hside₂
  exact ⟨1 - s, s, nonneg_of_mul_nonneg_left hside₁ hbc, nonneg_of_mul_nonneg_left hside₂ had,
    sub_add_cancel 1 s, hxe.symm⟩

/-- The corners before a diagonal and its ends are on one side. -/
theorem chordSide_nonpos_of_mem_left (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) {x : ℂ}
    (hx : x ∈ polygonOf p (a :: (l₁ ++ [b]))) : chordSide (p a) (p b) x ≤ 0 := by
  refine polygonOf_subset (convex_nonpos_chordSide _ _) (fun v hv => ?_) hx
  show chordSide (p a) (p b) (p v) ≤ 0
  simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | hv | rfl
  · simp
  · exact (h.chordSide_neg_left hv).le
  · simp

/-- The corners after a diagonal and its ends are on the other side. -/
theorem chordSide_nonneg_of_mem_right (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) {x : ℂ}
    (hx : x ∈ polygonOf p (b :: (l₂ ++ [a]))) : 0 ≤ chordSide (p a) (p b) x := by
  refine polygonOf_subset (convex_nonneg_chordSide _ _) (fun v hv => ?_) hx
  show 0 ≤ chordSide (p a) (p b) (p v)
  simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | hv | rfl
  · simp
  · exact (h.chordSide_pos_right hv).le
  · simp

theorem segment_subset_left : segment ℝ (p a) (p b) ⊆ polygonOf p (a :: (l₁ ++ [b])) :=
  (convex_convexHull ℝ _).segment_subset (mem_hullOf (by simp)) (mem_hullOf (by simp))

theorem segment_subset_right : segment ℝ (p a) (p b) ⊆ polygonOf p (b :: (l₂ ++ [a])) :=
  (convex_convexHull ℝ _).segment_subset (mem_hullOf (by simp)) (mem_hullOf (by simp))

/-- **A diagonal cuts the polygon in two.** -/
theorem hull_split (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) :
    polygonOf p (a :: (l₁ ++ b :: l₂)) =
      polygonOf p (a :: (l₁ ++ [b])) ∪ polygonOf p (b :: (l₂ ++ [a])) := by
  have hA : ∀ v ∈ a :: (l₁ ++ [b]), v ∈ a :: (l₁ ++ b :: l₂) := fun v hv => by
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv ⊢; tauto
  have hB : ∀ v ∈ b :: (l₂ ++ [a]), v ∈ a :: (l₁ ++ b :: l₂) := fun v hv => by
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv ⊢; tauto
  refine (union_subset (polygonOf_mono hA) (polygonOf_mono hB)).antisymm' ?_
  rcases eq_or_ne l₂ [] with rfl | hne
  · exact subset_union_left
  have hsub : polygonOf p (a :: (l₁ ++ b :: l₂)) ⊆
      convexJoin ℝ (polygonOf p (a :: (l₁ ++ [b]))) (polygonOf p (b :: (l₂ ++ [a]))) := by
    refine polygonOf_subset ((convex_convexHull ℝ _).convexJoin (convex_convexHull ℝ _))
      fun v hv => ?_
    by_cases hv' : v ∈ a :: (l₁ ++ [b])
    · exact subset_convexJoin_left ⟨p b, mem_hullOf (by simp)⟩ (mem_hullOf hv')
    · refine subset_convexJoin_right ⟨p a, mem_hullOf (by simp)⟩ (mem_hullOf ?_)
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv hv' ⊢
      tauto
  intro x hx
  obtain ⟨u, hu, w, hw, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 (hsub hx)
  have hfu := h.chordSide_nonpos_of_mem_left hu
  have hfw := h.chordSide_nonneg_of_mem_right hw
  rcases (add_nonneg hfw (neg_nonneg.2 hfu)).eq_or_lt with h0 | h0
  · refine .inl ((convex_convexHull ℝ _) hu (segment_subset_left ?_) hs ht hst)
    exact h.mem_segment hne (polygonOf_mono hB hw) (by linarith)
  set fu := chordSide (p a) (p b) u
  set fw := chordSide (p a) (p b) w
  set r := fw / (fw + -fu) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one h0).2 (by linarith)
  have hq : r • u + (1 - r) • w ∈ segment ℝ (p a) (p b) := by
    refine h.mem_segment hne
      ((convex_convexHull ℝ _) (polygonOf_mono hA hu) (polygonOf_mono hB hw) hr0
        (sub_nonneg.2 hr1)
        (add_sub_cancel r 1)) ?_
    rw [chordSide_combination _ _ _ _ (add_sub_cancel r 1)]
    show r * fu + (1 - r) * fw = 0
    rw [hr]
    field_simp
    ring
  obtain rfl : t = 1 - s := eq_sub_of_add_eq' hst
  rcases le_total r s with hrs | hrs
  · refine .inl ((convex_convexHull ℝ _).segment_subset hu (segment_subset_left hq) ?_)
    rcases hr1.eq_or_lt with e | e
    · obtain rfl : s = 1 := le_antisymm (by linarith) (e ▸ hrs)
      simpa using left_mem_segment ℝ u _
    refine ⟨(s - r) / (1 - r), (1 - s) / (1 - r), div_nonneg (sub_nonneg.2 hrs) (by linarith),
      div_nonneg ht (by linarith), ?_, ?_⟩
    · field_simp; ring
    · have : (1 - r) ≠ 0 := by linarith
      match_scalars <;> (field_simp; try ring)
  · refine .inr ((convex_convexHull ℝ _).segment_subset (segment_subset_right hq) hw ?_)
    rcases hr0.eq_or_lt with e | e
    · obtain rfl : s = 0 := le_antisymm (e ▸ hrs) hs
      simpa using right_mem_segment ℝ _ w
    refine ⟨s / r, 1 - s / r, div_nonneg hs hr0, sub_nonneg.2 ((div_le_one e).2 hrs), by ring, ?_⟩
    match_scalars <;> (field_simp; try ring)

/-- **The two parts meet in the diagonal only.** -/
theorem hull_inter (h : IsConvexCycle p (a :: (l₁ ++ b :: l₂))) (hne : l₂ ≠ []) :
    polygonOf p (a :: (l₁ ++ [b])) ∩ polygonOf p (b :: (l₂ ++ [a])) = segment ℝ (p a) (p b) := by
  refine Subset.antisymm (fun x hx => ?_) (subset_inter segment_subset_left segment_subset_right)
  refine h.mem_segment hne (polygonOf_mono (fun v hv => ?_) hx.1)
    ((h.chordSide_nonpos_of_mem_left hx.1).antisymm (h.chordSide_nonneg_of_mem_right hx.2))
  simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv ⊢; tauto

end IsConvexCycle

end LowDimensionalTopology.Tower.Bundle
