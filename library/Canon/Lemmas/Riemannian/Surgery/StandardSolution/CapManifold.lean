/-
The standard cap as a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The standard cap on `ℝⁿ`

* `Riemannian.StandardCap.capMetric n`: the smooth metric of `ℝⁿ` whose expression is `capCoord`.
* `Riemannian.StandardCap.isComplete_capMetric`: it is complete, as `½ log (1 + |x|²)` is proper
  and does not increase distances.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle
open InnerProductSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.StandardCap

variable {n : ℕ}

/-- The cap in the single chart of `ℝⁿ` is a local metric. -/
theorem isLocalMetric_capCoord :
    LocalModels.IsLocalMetric (X := EuclideanSpace ℝ (Fin n)) 
      (fun _ => capCoord (E := EuclideanSpace ℝ (Fin n))) where
  contDiffOn _ _ := isMetricOn_capCoord.contDiffOn.mono (Set.subset_univ _)
  symm _ _ y _ u v := isMetricOn_capCoord.symm y u v
  pos _ _ y _ u hu := isMetricOn_capCoord.pos y (Set.mem_univ y) u hu
  compat e he e' he' x _ _ u v := by
    rw [chartedSpaceSelf_atlas] at he he'
    subst he
    subst he'
    simp

/-- The standard cap as a metric of `ℝⁿ`. -/
noncomputable def capMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
  LocalModels.metric isLocalMetric_capCoord

/-- The inner products of the cap. -/
theorem capMetric_inner (x : EuclideanSpace ℝ (Fin n)) : (capMetric n).inner x = capCoord x := rfl

/-- In the chart of `ℝⁿ` the cap is `capCoord`. -/
theorem chartMetric_capMetric (x : EuclideanSpace ℝ (Fin n)) :
    chartMetric (capMetric n).inner (chartAt (EuclideanSpace ℝ (Fin n)) x) x = capCoord x :=
  isLocalMetric_capCoord.chartMetric_metric (chart_mem_atlas _ x)
    (by simp only [chartAt_self_eq]; trivial)

/-- The conformal factor dominates `2 / (1 + |x|²)`. -/
theorem two_div_le_factor (s : ℝ) (hs : 0 ≤ s) : 2 / (1 + s) ≤ 2 * Real.exp (logFactor s) := by
  rcases le_or_gt 1 s with h | h
  · rw [exp_logFactor_of_one_le h, ← div_eq_mul_inv]
    gcongr
    linarith
  · have h0 : 0 ≤ logFactor s :=
      intervalIntegral.integral_nonneg h.le fun t _ => (rate_pos t).le
    calc 2 / (1 + s) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      _ ≤ 2 * Real.exp (logFactor s) := by linarith [Real.one_le_exp h0]

/-- The standard cap is complete. -/
theorem isComplete_capMetric : IsComplete (capMetric n) := by
  set β : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.log (1 + ‖x‖ ^ 2) / 2 with hβdef
  have hne : ∀ x : (EuclideanSpace ℝ (Fin n)), (1 + ‖x‖ ^ 2) ≠ 0 := fun x => by positivity
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt β ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x :=
      fun x => by
    have h := ((Real.hasDerivAt_log (hne x)).comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).mul_const (2⁻¹ : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp [hβdef, div_eq_mul_inv]
    · ext v
      simp
      ring
  have hcd : ContDiff ℝ 1 β :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log hne).div_const 2
  refine IsComplete.of_lipschitz_proper (capMetric n) β hcd.contMDiff (fun x v => ?_) fun c => ?_
  · rw [mfderiv_eq_fderiv, (hd x).fderiv]
    set w : EuclideanSpace ℝ (Fin n) := v with hw
    show |((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) w| ≤ √(capCoord x w w)
    set w : (EuclideanSpace ℝ (Fin n)) := v with hw
    rw [capCoord_apply, real_inner_self_eq_norm_sq,
      show ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) w = (1 + ‖x‖ ^ 2)⁻¹ * ⟪x, w⟫ from rfl]
    refine Real.abs_le_sqrt ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (two_div_le_factor _ (sq_nonneg _))
      (sq_nonneg _))
    have hcs : ⟪x, w⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x w) 2
    rw [mul_pow, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcs (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity),
      sq_nonneg ‖x‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖x‖)]
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcd.continuous continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := Real.exp c)).subset fun x hx => ?_)
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : 1 + ‖x‖ ^ 2 ≤ Real.exp (c * 2) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      have : Real.log (1 + ‖x‖ ^ 2) / 2 ≤ c := hx
      linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos c).le two_ne_zero).1 ?_
    rw [← Real.exp_nat_mul, mul_comm]
    push_cast
    linarith

end Riemannian.StandardCap
