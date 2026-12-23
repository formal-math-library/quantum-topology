/-
Integrals of smooth families against an integrable weight of bounded support.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted parametric integrals

An integral of a smooth family against an integrable weight that vanishes outside a compact set,
such as a power of a logarithm on a bounded interval, is smooth in the parameter and is
differentiated under the integral sign.

## Main results

* `QuantisationTheory.BVBFV.hasFDerivAt_integral_weight_smul`
* `QuantisationTheory.BVBFV.contDiff_integral_weight_smul`
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {w : X → ℝ} {K : Set X}

/-- A continuous section times the weight is integrable. -/
theorem integrable_weight_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hw : Integrable w μ) (hK : IsCompact K) (hwK : ∀ x ∉ K, w x = 0) {g : X → W}
    (hg : Continuous g) : Integrable (fun x => w x • g x) μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (hw.norm.mul_const C) (hw.1.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
  · simp [hwK x hx]

/-- Differentiation under the integral against a weight. -/
theorem hasFDerivAt_integral_weight_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hw : Integrable w μ) (hK : IsCompact K) (hwK : ∀ x ∉ K, w x = 0) {G : P × X → W}
    (hG : ContDiff ℝ 1 G) (z₀ : P) :
    HasFDerivAt (fun z => ∫ x, w x • G (z, x) ∂μ)
      (∫ x, w x • (fderiv ℝ G (z₀, x)).comp (ContinuousLinearMap.inl ℝ P X) ∂μ) z₀ := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  have hd : Continuous fun y => (fderiv ℝ G y).comp (ContinuousLinearMap.inl ℝ P X) :=
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall z₀ 1).prod hK).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z x => w x • (fderiv ℝ G (z, x)).comp (ContinuousLinearMap.inl ℝ P X))
    (bound := fun x => ‖w x‖ * C) (Metric.closedBall_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_
    (hw.norm.mul_const C) ?_
  · exact Eventually.of_forall fun z =>
      (integrable_weight_smul hw hK hwK (hG.continuous.comp (Continuous.prodMk_right z))).1
  · exact integrable_weight_smul hw hK hwK (hG.continuous.comp (Continuous.prodMk_right z₀))
  · exact (integrable_weight_smul hw hK hwK (hd.comp (Continuous.prodMk_right z₀))).1
  · refine Eventually.of_forall fun x z hz => ?_
    by_cases hx : x ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC (z, x) ⟨hz, hx⟩) (norm_nonneg _)
    · simp [hwK x hx]
  · refine Eventually.of_forall fun x z _ => ?_
    exact (((hG.differentiable one_ne_zero (z, x)).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_left z x)).const_smul (w x)

/-- **An integral of a smooth family against a weight is smooth.** -/
theorem contDiff_integral_weight_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hw : Integrable w μ) (hK : IsCompact K) (hwK : ∀ x ∉ K, w x = 0) {G : P × X → W}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun z => ∫ x, w x • G (z, x) ∂μ := by
  rw [contDiff_infty]
  intro m
  induction m generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_integral_weight_smul hw hK hwK (hG.of_le (by simp)) z).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_integral_weight_smul hw hK hwK (hG.of_le (by simp))
      z).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have h : ContDiff ℝ ∞ fun y => (fderiv ℝ G y).comp (ContinuousLinearMap.inl ℝ P X) :=
      (hG.fderiv_right (by simp)).clm_comp contDiff_const
    convert ih h using 1
    funext z
    exact (hasFDerivAt_integral_weight_smul hw hK hwK (hG.of_le (by simp)) z).fderiv

end QuantisationTheory.BVBFV

end
