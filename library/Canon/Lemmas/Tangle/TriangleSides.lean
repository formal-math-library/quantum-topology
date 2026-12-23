/-
The two sides of a triangle of three strands can be exchanged.
-/
import Canon.Lemmas.Tangle.LocalChangeWindows
import Canon.Lemmas.Tangle.TriangleCorners

/-!
# The two sides of a triangle

A triangle change (`TangleB.IsTriangleChange`) is symmetric in its two tangles
(`TangleB.IsTriangleChange.symm`): the crossings of the three windows are met in opposite orders
on the two sides, the crossings keep their senses, and the triangle turns the other way.  The
file also records, on one side, which of two windows is in front at their crossing
(`TangleB.IsTriangleChange.inFront_iff`), that the crossing of two windows has the same sense on
the two sides (`TangleB.IsTriangleChange.det2_pos_iff`), and that two of the three crossings
over one point of the plane are the same crossing (`TangleB.IsTriangleChange.eq_of_proj_eq`).
-/

open Set

namespace TangleB

variable {k l : ℕ} {T T' : TangleB k l} {x : Fin 3 → Fin k ⊕ Fin l} {lo hi : Fin 3 → ℝ}
  {p p' : Fin 3 → Fin 3 → ℝ}

namespace IsTriangleChange

/-- On each window the two crossings are met in opposite orders in the two tangles. -/
theorem sub_mul_sub_neg (h : IsTriangleChange T T' x lo hi p p') {i j m : Fin 3} (hij : i ≠ j)
    (him : i ≠ m) (hjm : j ≠ m) : (p i m - p i j) * (p' i m - p' i j) < 0 := by
  rcases lt_or_gt_of_ne (h.param_ne hij him hjm) with h1 | h1
  · exact mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 ((h.flip i j m hij him hjm).1 h1))
  · exact mul_neg_of_neg_of_pos (sub_neg.2 h1) (sub_pos.2 ((h.flip i m j him hij hjm.symm).1 h1))

/-- **The two sides of a triangle can be exchanged.** -/
theorem symm (h : IsTriangleChange T T' x lo hi p p') : IsTriangleChange T' T x lo hi p' p where
  base := h.base.symm
  injOn := h.injOn'
  injOn' := h.injOn
  mem := h.mem'
  mem' := h.mem
  proj_eq := h.proj_eq'
  proj_eq' := h.proj_eq
  unique := h.unique'
  unique' := h.unique
  front := h.front'
  front' := h.front
  det_mul_pos i j hij := by
    rw [mul_comm]
    exact h.det_mul_pos i j hij
  flip i j m hij him hjm := (h.flip i m j him hij hjm.symm).symm
  turn₀ := by
    have ha := h.sub_mul_sub_neg (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
    have hb := h.sub_mul_sub_neg (i := 1) (j := 0) (m := 2) (by decide) (by decide) (by decide)
    have hc := h.sub_mul_sub_neg (i := 2) (j := 0) (m := 1) (by decide) (by decide) (by decide)
    have h1 := h.det_mul_pos 0 1 (by decide)
    have h2 := h.det_mul_pos 0 2 (by decide)
    have ht := h.turn₀
    refine (pos_iff_pos_of_mul_pos ?_).1 ht
    have key := mul_pos (mul_pos (mul_pos_of_neg_of_neg ha ha) (mul_pos_of_neg_of_neg hb hc))
      (mul_pos h1 h2)
    calc (0 : ℝ) < _ := key
      _ = _ := by ring
  turn₁ := by
    have ha := h.sub_mul_sub_neg (i := 0) (j := 1) (m := 2) (by decide) (by decide) (by decide)
    have hb := h.sub_mul_sub_neg (i := 1) (j := 0) (m := 2) (by decide) (by decide) (by decide)
    have hc := h.sub_mul_sub_neg (i := 2) (j := 0) (m := 1) (by decide) (by decide) (by decide)
    have h1 := h.det_mul_pos 0 1 (by decide)
    have h3 := h.det_mul_pos 1 2 (by decide)
    have ht := h.turn₁
    refine (pos_iff_pos_of_mul_pos ?_).1 ht
    have key := mul_pos (mul_pos (mul_pos_of_neg_of_neg hb hb) (mul_pos_of_neg_of_neg ha hc))
      (mul_pos h1 h3)
    calc (0 : ℝ) < _ := key
      _ = _ := by ring

/-- Two of the three crossings of the windows over one point of the plane are the same
crossing. -/
theorem eq_of_proj_eq (h : IsTriangleChange T T' x lo hi p p') {w u w' u' : Fin 3} (hwu : w ≠ u)
    (hwu' : w' ≠ u') (he : proj (T.curve (x w) (p w u)) = proj (T.curve (x w') (p w' u'))) :
    (w = w' ∧ u = u') ∨ (w = u' ∧ u = w') := by
  by_cases hww : w = w'
  · subst hww
    refine Or.inl ⟨rfl, ?_⟩
    by_contra huu
    exact h.param_ne hwu hwu' huu (h.injOn w (Ioo_subset_Icc_self (h.mem w u hwu))
      (Ioo_subset_Icc_self (h.mem w u' hwu')) he)
  · have h3 := h.unique w w' hww (p w u) (Ioo_subset_Icc_self (h.mem w u hwu)) (p w' u')
      (Ioo_subset_Icc_self (h.mem w' u' hwu')) he
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hne
      exact h.param_ne hwu' (Ne.symm hww) (fun e => hne e.symm) h3.2
    · by_contra hne
      exact h.param_ne hwu hww hne h3.1

/-- At the crossing of two windows the one with the smaller index is in front. -/
theorem inFront_iff (h : IsTriangleChange T T' x lo hi p p') {w u : Fin 3} (hwu : w ≠ u) :
    InFront (T.curve (x w) (p w u)) (T.curve (x u) (p u w)) ↔ w < u := by
  constructor
  · rintro ⟨-, h1⟩
    by_contra hlt
    exact lt_asymm h1 (h.front u w (lt_of_le_of_ne (not_lt.1 hlt) hwu.symm))
  · intro h1
    exact ⟨h.proj_eq w u hwu, h.front w u h1⟩

/-- The crossing of two windows has the same orientation in the two tangles. -/
theorem det2_pos_iff (h : IsTriangleChange T T' x lo hi p p') {w u : Fin 3} (hwu : w ≠ u) :
    0 < det2 (proj (deriv (T.curve (x w)) (p w u))) (proj (deriv (T.curve (x u)) (p u w))) ↔
      0 < det2 (proj (deriv (T'.curve (x w)) (p' w u)))
        (proj (deriv (T'.curve (x u)) (p' u w))) := by
  rcases lt_or_gt_of_ne hwu with h1 | h1
  · exact pos_iff_pos_of_mul_pos (h.det_mul_pos w u h1)
  · have h2 := h.det_mul_pos u w h1
    rw [det2_antisymm (proj (deriv (T.curve (x w)) (p w u))),
      det2_antisymm (proj (deriv (T'.curve (x w)) (p' w u)))] at h2
    rw [← neg_neg_iff_pos, ← neg_neg_iff_pos (a := det2 (proj (deriv (T'.curve (x w)) (p' w u))) _)]
    exact neg_iff_neg_of_mul_pos h2

end IsTriangleChange

end TangleB
