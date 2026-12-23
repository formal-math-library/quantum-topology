/-
Measures in a ball are determined by functions with compact support.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Measures in a ball

Finite measures in an open ball are equal if they have the same integrals of continuous functions
with compact support in the ball.

* `MeasureTheory.eq_of_forall_integral_eq_of_ball`
-/

open Filter Metric Set Topology BoundedContinuousFunction

namespace MeasureTheory

/-- Finite measures in a ball are equal if the integrals of all continuous functions with compact
support in the ball are equal. -/
theorem eq_of_forall_integral_eq_of_ball {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : ℝ} (hμ : μ (ball 0 r)ᶜ = 0) (hν : ν (ball 0 r)ᶜ = 0)
    (h : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 r →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  let χ (j : ℕ) (x : E) : ℝ := max 0 (min 1 ((j + 1) * (r - ‖x‖) - 1))
  have hχc (j : ℕ) : Continuous (χ j) := by fun_prop
  have hχs (j : ℕ) : tsupport (χ j) ⊆ closedBall 0 (r - 1 / (j + 1)) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hx'
    refine hx (max_eq_left ((min_le_right _ _).trans ?_))
    rw [mem_closedBall_zero_iff, not_le, sub_lt_comm] at hx'
    have : (0 : ℝ) < j + 1 := by positivity
    rw [lt_div_iff₀ this] at hx'
    linarith
  have hlim (f : E →ᵇ ℝ) (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ (ball 0 r)ᶜ = 0) :
      Tendsto (fun j => ∫ x, f x * χ j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun j =>
      (f.continuous.mul (hχc j)).aestronglyMeasurable) (integrable_const _) (fun j =>
        .of_forall fun x => ?_) ?_
    · rw [norm_mul]
      refine (mul_le_mul (f.norm_coe_le_norm x) ?_ (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_one _)
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
      have hx' : 0 < r - ‖x‖ := sub_pos.2 (mem_ball_zero_iff.1 (of_not_not hx))
      have h₁ : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (r - ‖x‖) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop).atTop_mul_const hx')
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₁.eventually_ge_atTop 1] with j hj
      simp [χ, min_eq_left hj]
  have hs (f : E →ᵇ ℝ) (j : ℕ) :
      tsupport (fun x => f x * χ j x) ⊆ closedBall 0 (r - 1 / (j + 1)) :=
    (tsupport_mul_subset_right (f := f) (g := χ j)).trans (hχs j)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (hlim f μ hμ)
    ((hlim f ν hν).congr fun j => (h _ (f.continuous.mul (hχc j))
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hs f j))
        ((hs f j).trans (closedBall_subset_ball (sub_lt_self r (by positivity))))).symm)

end MeasureTheory
