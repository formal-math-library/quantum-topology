/-
The direction of an arc of a tangle at its end points.
-/
import Canon.Lemmas.TangleSkeleton.Ends

/-!
# The direction of an arc of a tangle at its end points

An arc of a tangle lies between the bottom and the top face of the box.  So at an end on the
bottom face its velocity does not point downwards when the arc starts there and does not point
upwards when the arc ends there, and the other way round on the top face.

## Main statements

* `Tangle.nonneg_of_hasDerivAt_of_le_right`, `Tangle.nonpos_of_hasDerivAt_of_le_left`: the sign
  of the derivative of a function at a point where it is smallest on one side.
* `Tangle.deriv_arc_apply_two_bottom`, `Tangle.deriv_arc_apply_two_top`: the third coordinate
  of the velocity of an arc at an end on the bottom face and at an end on the top face.
-/

open Set

namespace Tangle

variable {X : TangleSkeleton}

/-- A function of the line that is nowhere smaller, shortly after `a`, than at `a` has a
derivative at `a` that is not negative. -/
theorem nonneg_of_hasDerivAt_of_le_right {f : ℝ → ℝ} {a f' : ℝ} (h : HasDerivAt f f' a)
    (hr : ∀ s ∈ Ioo a (a + 1), f a ≤ f s) : 0 ≤ f' := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 (h.hasDerivWithinAt (s := Ioi a))
  rw [sdiff_singleton_eq_self (by simp)] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show a < a + 1 by linarith)] with s hs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hr s hs)) (sub_nonneg.2 hs.1.le)

/-- A function of the line that is nowhere smaller, shortly before `a`, than at `a` has a
derivative at `a` that is not positive. -/
theorem nonpos_of_hasDerivAt_of_le_left {f : ℝ → ℝ} {a f' : ℝ} (h : HasDerivAt f f' a)
    (hl : ∀ s ∈ Ioo (a - 1) a, f a ≤ f s) : f' ≤ 0 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 (h.hasDerivWithinAt (s := Iio a))
  rw [sdiff_singleton_eq_self (by simp)] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show a - 1 < a by linarith)] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hl s hs)) (sub_nonpos.2 hs.2.le)

/-- At an end on the bottom face the velocity of an arc does not point downwards when the arc
starts there, and does not point upwards when the arc ends there. -/
theorem deriv_arc_apply_two_bottom (T : Tangle X) (j : Fin X.arcs) (b : Bool)
    {k : Fin X.bottom} (h : X.ends (j, b) = .inr k) :
    0 ≤ (if b then -1 else 1) * deriv (T.arc j) (if b then 1 else 0) 2 := by
  have hend := T.arc_end j b
  rw [h] at hend
  have hz : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ T.arc j s 2 := fun s hs => (T.arc_mem j s hs).2.2.1.le
  cases b
  · have h0 : T.arc j 0 2 = 0 := congrArg (· 2) hend
    have hd := nonneg_of_hasDerivAt_of_le_right (T.hasDerivAt_arc_apply j 2 0) fun s hs => by
      rw [h0]
      exact hz s ⟨hs.1, by linarith [hs.2]⟩
    simpa using hd
  · have h1 : T.arc j 1 2 = 0 := congrArg (· 2) hend
    have hd := nonpos_of_hasDerivAt_of_le_left (T.hasDerivAt_arc_apply j 2 1) fun s hs => by
      rw [h1]
      exact hz s ⟨by linarith [hs.1], hs.2⟩
    simpa using hd

/-- At an end on the top face the velocity of an arc does not point downwards when the arc ends
there, and does not point upwards when the arc starts there. -/
theorem deriv_arc_apply_two_top (T : Tangle X) (j : Fin X.arcs) (b : Bool)
    {k : Fin X.top} (h : X.ends (j, b) = .inl k) :
    0 ≤ (if b then 1 else -1) * deriv (T.arc j) (if b then 1 else 0) 2 := by
  have hend := T.arc_end j b
  rw [h] at hend
  have hz : ∀ s ∈ Ioo (0 : ℝ) 1, T.arc j s 2 ≤ T.height := fun s hs =>
    (T.arc_mem j s hs).2.2.2.le
  cases b
  · have h0 : T.arc j 0 2 = T.height := congrArg (· 2) hend
    have hd := nonneg_of_hasDerivAt_of_le_right (T.hasDerivAt_arc_apply j 2 0).neg fun s hs => by
      show -(T.arc j 0 2) ≤ -(T.arc j s 2)
      rw [h0]
      exact neg_le_neg (hz s ⟨hs.1, by linarith [hs.2]⟩)
    simpa using hd
  · have h1 : T.arc j 1 2 = T.height := congrArg (· 2) hend
    have hd := nonpos_of_hasDerivAt_of_le_left (T.hasDerivAt_arc_apply j 2 1).neg fun s hs => by
      show -(T.arc j 1 2) ≤ -(T.arc j s 2)
      rw [h1]
      exact neg_le_neg (hz s ⟨by linarith [hs.1], hs.2⟩)
    simpa using hd

end Tangle
