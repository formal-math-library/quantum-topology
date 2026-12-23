/-
The points of the saddle of a crossing on an axis of the ball.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface

/-!
# The saddle of a crossing on an axis of the ball

From the middle time on the saddle of `InstantonFloer.CubeExample.turnEquation` meets one axis of
the ball in a point that moves continuously, from the centre of the ball to a point of the second
pair of arcs.

## Main results

* `Supplements.exists_axisPoint`: the path of this point.
-/

open InstantonFloer.CubeExample Set

namespace Supplements

/-- From the middle time on the saddle contains a point of an axis of the ball that moves
continuously. -/
theorem exists_axisPoint (j : ZMod 3) :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin 3), Continuous q ∧
      (∀ t, 1 / 2 ≤ t → ‖q t‖ ≤ 1 ∧ turnEquation j (t, q t) = 0) ∧
        q (7 / 8) = Knot.saddleTurn j (EuclideanSpace.single 2 (√3)⁻¹) := by
  set τ : ℝ → ℝ := fun t => max (saddleTime t) 0 with hτ
  have hτ0 (t : ℝ) : 0 ≤ τ t := le_max_right _ _
  have hτ1 (t : ℝ) : τ t ≤ 1 := max_le ((le_abs_self _).trans (abs_saddleTime_le t)) zero_le_one
  have hτc : Continuous τ := contDiff_saddleTime.continuous.max continuous_const
  set b : ℝ → ℝ := fun t => √(2 * τ t / (1 + τ t)) with hb
  have hbc : Continuous b :=
    ((continuous_const.mul hτc).div (continuous_const.add hτc) fun t =>
      (show (0 : ℝ) < 1 + τ t by linarith [hτ0 t]).ne').sqrt
  have hb2 (t : ℝ) : b t ^ 2 = 2 * τ t / (1 + τ t) :=
    Real.sq_sqrt (div_nonneg (by linarith [hτ0 t]) (by linarith [hτ0 t]))
  have hb1 (t : ℝ) : b t ^ 2 ≤ 1 := by
    rw [hb2, div_le_one (by linarith [hτ0 t])]
    linarith [hτ1 t]
  have hs (c : ℝ) : EuclideanSpace.single (2 : Fin 3) c = c • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  refine ⟨fun t => Knot.saddleTurn j (EuclideanSpace.single 2 ((√3)⁻¹ * b t)), ?_, fun t ht => ?_,
    ?_⟩
  · refine (Knot.saddleTurn j).continuous.comp ?_
    rw [funext fun t => hs ((√3)⁻¹ * b t)]
    exact (continuous_const.mul hbc).smul continuous_const
  · have hτt : saddleTime t = τ t := by
      refine (max_eq_left ?_).symm
      rcases ht.eq_or_lt with rfl | h
      · rw [saddleTime_of_sq_le (by norm_num)]
        norm_num
      · exact (saddleTime_pos h).le
    constructor
    · rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      have h1 : b t ≤ 1 := (sq_le_one_iff₀ (Real.sqrt_nonneg _)).1 (hb1 t)
      have h2 : (√3)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
      exact mul_le_one₀ h2 (Real.sqrt_nonneg _) h1
    · have h0 : √3 • EuclideanSpace.single (2 : Fin 3) ((√3)⁻¹ * b t) =
          EuclideanSpace.single 2 (b t) := by
        rw [hs, hs (b t), smul_smul, mul_inv_cancel_left₀ (by positivity)]
      rw [turnEquation, ballEquation, LinearIsometryEquiv.symm_apply_apply, h0,
        saddleEquation_eq_zero]
      have h4 : radSq (EuclideanSpace.single (2 : Fin 3) (b t)) = b t ^ 2 := by simp [radSq]
      refine ⟨by simp [planeEquation], ?_⟩
      rw [levelEquation, h4, bend_of_ge (by linarith [hb1 t]), hτt]
      have h5 := hb2 t
      have h6 : (1 : ℝ) + τ t ≠ 0 := by linarith [hτ0 t]
      field_simp at h5
      simp
      linarith
  · have h1 : τ (7 / 8) = 1 := by
      rw [hτ]
      simp [saddleTime_of_ge le_rfl]
    have h2 : b (7 / 8) = 1 := by
      rw [hb]
      norm_num [h1]
    simp only [h2, mul_one]

end Supplements
