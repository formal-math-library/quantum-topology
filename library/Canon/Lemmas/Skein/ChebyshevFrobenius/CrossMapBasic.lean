/-
The heights of the model of a thickened crossing, and the three formulas of the model map over
the cross.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossMapInjective

/-!
# The heights of the cross model and the formulas of the model map

The model map `Skein.KCF.crossMap` over the cross of the plane is given by three formulas: the
ball after `Skein.KCF.slabPoint` over the window, and the two tubes over the arms.  This file
collects what the study of this map needs about its ingredients.

## Main results

* `Skein.KCF.contDiff_level`, `Skein.KCF.hasDerivAt_level`, `Skein.KCF.deriv_level_pos`: the
  level `t ↦ r t / √(1 + t²)` is smooth, with positive derivative.
* `Skein.KCF.contDiff_tilt`, `Skein.KCF.tilt_of_le`, `Skein.KCF.tilt_of_ge`: the tilt is smooth,
  with its constant values at the two ends.
* `Skein.KCF.slabHeight_of_one_le_abs_left`, `Skein.KCF.slabHeight_of_one_le_abs_right`: the
  height of the slab is the level away from the crossing.
* `Skein.KCF.abs_sub_round_le_abs_sub`, `Skein.KCF.sub_round_eq_of_abs_lt`: the difference of a
  real number from the nearest half-integer.
* `Skein.KCF.crossMap_eq_ball`, `Skein.KCF.IsCrossData.crossMap_eq_tube₁`,
  `Skein.KCF.IsCrossData.crossMap_eq_tube₂`: the values of the model map over the window and
  near the two lines of the cross.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-! ### The level -/

/-- The level is smooth. -/
theorem contDiff_level (r : ℝ) : ContDiff ℝ ∞ (level r) := by
  have h : ∀ t : ℝ, 1 + t * t ≠ 0 := fun t => by nlinarith [mul_self_nonneg t]
  have hs : ∀ t : ℝ, Real.sqrt (1 + t * t) ≠ 0 := fun t =>
    (Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg t])).ne'
  exact (contDiff_const.mul contDiff_id).div
    ((contDiff_const.add (contDiff_id.mul contDiff_id)).sqrt h) hs

/-- The derivative of the level. -/
theorem hasDerivAt_level (r t : ℝ) :
    HasDerivAt (level r) (r / ((1 + t * t) * Real.sqrt (1 + t * t))) t := by
  have h0 : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
  have hs : 0 < Real.sqrt (1 + t * t) := Real.sqrt_pos.2 h0
  have h1 : HasDerivAt (fun t : ℝ => r * t) r t := by
    simpa using (hasDerivAt_id t).const_mul r
  have h2 : HasDerivAt (fun t : ℝ => 1 + t * t) (t + t) t := by
    simpa using ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add 1
  have h4 := h1.div (h2.sqrt h0.ne') hs.ne'
  refine h4.congr_deriv ?_
  have hsq2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [hsq2]
  ring

/-- The derivative of the level is positive. -/
theorem deriv_level_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < deriv (level r) t := by
  rw [(hasDerivAt_level r t).deriv]
  have h0 : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
  have hs : 0 < Real.sqrt (1 + t * t) := Real.sqrt_pos.2 h0
  positivity

/-! ### The tilt -/

/-- The tilt is smooth. -/
theorem contDiff_tilt : ContDiff ℝ ∞ tilt :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).add
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const

/-- The tilt is `-1` on `(-∞, -2/3]`. -/
theorem tilt_of_le {t : ℝ} (ht : t ≤ -(2 / 3)) : tilt t = -1 := by
  rw [tilt, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The tilt is `1` on `[2/3, ∞)`. -/
theorem tilt_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : tilt t = 1 := by
  rw [tilt, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-! ### The height of the slab -/

/-- Where `|X| ≥ 1` the height of the slab is the level. -/
theorem slabHeight_of_one_le_abs_left (r : ℝ) {X : ℝ} (hX : 1 ≤ |X|) (Y t : ℝ) :
    slabHeight r X Y t = level r t := by
  rw [slabHeight, hill_of_one_le hX, zero_mul, mul_zero, add_zero]

/-- Where `|Y| ≥ 1` the height of the slab is the level. -/
theorem slabHeight_of_one_le_abs_right (r X : ℝ) {Y : ℝ} (hY : 1 ≤ |Y|) (t : ℝ) :
    slabHeight r X Y t = level r t := by
  rw [slabHeight, hill_of_one_le hY, mul_zero, mul_zero, add_zero]

/-! ### The difference from the nearest half-integer -/

/-- The difference of `z` from the nearest half-integer is at most its distance to any
half-integer. -/
theorem abs_sub_round_le_abs_sub (z : ℝ) (k : ℤ) :
    |z - 1 / 2 - round (z - 1 / 2)| ≤ |z - 1 / 2 - k| :=
  round_le (z - 1 / 2) k

/-- A half-integer at distance less than `1/2` from `z` is the nearest one. -/
theorem sub_round_eq_of_abs_lt {z : ℝ} {k : ℤ} (h : |z - 1 / 2 - k| < 1 / 2) :
    z - 1 / 2 - round (z - 1 / 2) = z - 1 / 2 - k := by
  have h1 := Skein.Punctured.Squeeze.round_add_eq k h
  rw [add_sub_cancel] at h1
  rw [h1]

/-! ### The formulas of the model map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An adapted tube does not change when its first variable moves by an integer. -/
theorem IsAdaptedTube.apply_add_intCast {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {F : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ × ℝ → M} {S : ℝ → ℝ} {e r : ℝ} {π : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsAdaptedTube o φ F c S e r π) (x u z : ℝ) (n : ℤ) :
    π !₂[x + n, u, z] = π !₂[x, u, z] := by
  refine (h.cover.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
  ext j
  fin_cases j <;> simp

omit [TopologicalSpace M] in
/-- Over the window the model map is the ball after the model of the thickened crossing. -/
theorem crossMap_eq_ball {φ π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hx : |q 0 - 1 / 2 - round (q 0 - 1 / 2)| ≤ 5 / 16)
    (hy : |q 1 - 1 / 2 - round (q 1 - 1 / 2)| ≤ 5 / 16) :
    crossMap φ π₁ π₂ r q = φ (slabPoint r (1 / 2 + (q 0 - 1 / 2 - round (q 0 - 1 / 2)))
      (1 / 2 + (q 1 - 1 / 2 - round (q 1 - 1 / 2))) (q 2)) := by
  rw [crossMap, if_pos ⟨hx, hy⟩]

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {c₁ c₂ : ℝ × ℝ → M}
  {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}

/-- At distance at most `6 r` from the first line of the cross and at least `1/8` from the
second, the model map is the first tube at the height of the level; this holds inside the window
too, where the tube is adapted to the ball and the hill vanishes. -/
theorem IsCrossData.crossMap_eq_tube₁ (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    {q : EuclideanSpace ℝ (Fin 3)} (hy : |q 1 - 1 / 2 - round (q 1 - 1 / 2)| ≤ 6 * r)
    (hx : 1 / 8 ≤ |q 0 - 1 / 2 - round (q 0 - 1 / 2)|) :
    crossMap φ π₁ π₂ r q = π₁ !₂[q 0, q 1 - 1 / 2 - round (q 1 - 1 / 2), level r (q 2)] := by
  have h6 : 6 * r ≤ 1 / 32 := by linarith [h.radius_le]
  have hr := h.radius_pos
  rw [crossMap]
  split_ifs with h1 h2
  · have e : q 0 = 1 / 2 + (q 0 - 1 / 2 - round (q 0 - 1 / 2)) + round (q 0 - 1 / 2) := by ring
    have hper : π₁ !₂[q 0, q 1 - 1 / 2 - round (q 1 - 1 / 2), level r (q 2)] =
        π₁ !₂[1 / 2 + (q 0 - 1 / 2 - round (q 0 - 1 / 2)), q 1 - 1 / 2 - round (q 1 - 1 / 2),
          level r (q 2)] := by
      rw [← h.tube₁.apply_add_intCast (1 / 2 + (q 0 - 1 / 2 - round (q 0 - 1 / 2))) _ _
        (round (q 0 - 1 / 2)), ← e]
    have hl : |level r (q 2)| ≤ 6 * r := by
      have := abs_level_lt hr (q 2)
      linarith
    rw [hper, h.tube₁.adapted _ _ _ (by rw [add_sub_cancel_left]; exact h1.1) hy hl]
    have hX : (1 : ℝ) ≤ |8 * (1 / 2 + (q 0 - 1 / 2 - round (q 0 - 1 / 2)) - 1 / 2)| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    rw [slabPoint, alongFirst, slabHeight_of_one_le_abs_left r hX, hill_of_one_le hX,
      zero_add, add_sub_cancel_left, add_sub_cancel_left]
  · rfl
  · exact absurd (by linarith : |q 1 - 1 / 2 - round (q 1 - 1 / 2)| <
      |q 0 - 1 / 2 - round (q 0 - 1 / 2)|) h2

/-- At distance at most `6 r` from the second line of the cross and at least `1/8` from the
first, the model map is the second tube at the height of the level; this holds inside the window
too, where the tube is adapted to the ball and the hill vanishes. -/
theorem IsCrossData.crossMap_eq_tube₂ (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    {q : EuclideanSpace ℝ (Fin 3)} (hx : |q 0 - 1 / 2 - round (q 0 - 1 / 2)| ≤ 6 * r)
    (hy : 1 / 8 ≤ |q 1 - 1 / 2 - round (q 1 - 1 / 2)|) :
    crossMap φ π₁ π₂ r q = π₂ !₂[q 1, -(q 0 - 1 / 2 - round (q 0 - 1 / 2)), level r (q 2)] := by
  have h6 : 6 * r ≤ 1 / 32 := by linarith [h.radius_le]
  have hr := h.radius_pos
  rw [crossMap]
  split_ifs with h1 h2
  · have e : q 1 = 1 / 2 + (q 1 - 1 / 2 - round (q 1 - 1 / 2)) + round (q 1 - 1 / 2) := by ring
    have hper : π₂ !₂[q 1, -(q 0 - 1 / 2 - round (q 0 - 1 / 2)), level r (q 2)] =
        π₂ !₂[1 / 2 + (q 1 - 1 / 2 - round (q 1 - 1 / 2)), -(q 0 - 1 / 2 - round (q 0 - 1 / 2)),
          level r (q 2)] := by
      rw [← h.tube₂.apply_add_intCast (1 / 2 + (q 1 - 1 / 2 - round (q 1 - 1 / 2))) _ _
        (round (q 1 - 1 / 2)), ← e]
    have hl : |level r (q 2)| ≤ 6 * r := by
      have := abs_level_lt hr (q 2)
      linarith
    rw [hper, h.tube₂.adapted _ _ _ (by rw [add_sub_cancel_left]; exact h1.2)
      (by rw [abs_neg]; exact hx) hl]
    have hY : (1 : ℝ) ≤ |8 * (1 / 2 + (q 1 - 1 / 2 - round (q 1 - 1 / 2)) - 1 / 2)| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    rw [slabPoint, alongSecond, slabHeight_of_one_le_abs_right r _ hY, hill_of_one_le hY,
      neg_zero, zero_add, add_sub_cancel_left, mul_neg, neg_neg]
  · exact absurd h2 (not_lt.2 (by linarith))
  · rfl

end Skein.KCF
