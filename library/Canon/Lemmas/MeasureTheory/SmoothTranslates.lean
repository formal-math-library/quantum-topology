/-
Integrals of translates of a smooth function.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of translates of a smooth function

The integral of `ψ (x - y t)`, times a function `w` of `t`, is a smooth function of `x`, if `ψ` is
smooth with compact support and `w` is integrable. So a distribution of order zero on any space of
parameters is spread out to a smooth function.

## Main results

* `MeasureTheory.hasFDerivAt_integral_translate`: the derivative.
* `MeasureTheory.contDiff_integral_translate`: smoothness.
* `MeasureTheory.integral_mul_integral_translate`: the integral of a product with such a function.
-/

open Filter Topology
open scoped ContDiff

namespace MeasureTheory

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {E G H : Type u} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : E → G} {y : Ω → E} {w : Ω → F}

omit [NormedSpace ℝ E] in
/-- The integrand is integrable. -/
theorem integrable_translate (B : G →L[ℝ] F →L[ℝ] H) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hy : AEStronglyMeasurable y ν) (hw : Integrable w ν) (x : E) :
    Integrable (fun t => B (ψ (x - y t)) (w t)) ν := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  refine (hw.norm.const_mul (‖B‖ * M)).mono' ?_ (.of_forall fun t => ?_)
  · exact B.aestronglyMeasurable_comp₂ (hψ.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hy)) hw.1
  · refine (B.le_opNorm₂ _ _).trans ?_
    gcongr
    exact hM _

/-- **The derivative** of an integral of translates. -/
theorem hasFDerivAt_integral_translate (B : G →L[ℝ] F →L[ℝ] H) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hy : AEStronglyMeasurable y ν) (hw : Integrable w ν) (x : E) :
    HasFDerivAt (fun x => ∫ t, B (ψ (x - y t)) (w t) ∂ν)
      (∫ t, ((ContinuousLinearMap.compL ℝ E G H).comp B.flip).flip (fderiv ℝ ψ (x - y t)) (w t) ∂ν)
        x := by
  have hψ' := hψ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hψ'.bounded_above_of_compact_support (hc.fderiv ℝ)
  set B' := ((ContinuousLinearMap.compL ℝ E G H).comp B.flip).flip
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => B (ψ (x - y t)) (w t))
    (F' := fun x t => B' (fderiv ℝ ψ (x - y t)) (w t)) (bound := fun t => ‖B'‖ * M * ‖w t‖)
    univ_mem (.of_forall fun x => (integrable_translate B hψ.continuous hc hy hw x).1)
    (integrable_translate B hψ.continuous hc hy hw x)
    (integrable_translate B' hψ' (hc.fderiv ℝ) hy hw x).1 (.of_forall fun t x _ => ?_)
    (hw.norm.const_mul _) (.of_forall fun t x _ => ?_)
  · refine (B'.le_opNorm₂ _ _).trans ?_
    gcongr
    exact hM _
  · exact (B.flip (w t)).hasFDerivAt.comp x ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (y t)))

/-- The derivative in a direction. -/
theorem fderiv_integral_translate (B : G →L[ℝ] F →L[ℝ] H) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hy : AEStronglyMeasurable y ν) (hw : Integrable w ν) (x a : E) :
    Integrable (fun t => B (fderiv ℝ ψ (x - y t) a) (w t)) ν ∧
      fderiv ℝ (fun x => ∫ t, B (ψ (x - y t)) (w t) ∂ν) x a =
        ∫ t, B (fderiv ℝ ψ (x - y t) a) (w t) ∂ν := by
  have h := integrable_translate ((ContinuousLinearMap.compL ℝ E G H).comp B.flip).flip
    (hψ.continuous_fderiv one_ne_zero) (hc.fderiv ℝ) hy hw x
  exact ⟨h.apply_continuousLinearMap a, by
    rw [(hasFDerivAt_integral_translate B hψ hc hy hw x).fderiv,
      ContinuousLinearMap.integral_apply h]
    rfl⟩

/-- **An integral of translates** of a smooth function is smooth. -/
theorem contDiff_integral_translate (B : G →L[ℝ] F →L[ℝ] H) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hy : AEStronglyMeasurable y ν) (hw : Integrable w ν) :
    ContDiff ℝ ∞ fun x => ∫ t, B (ψ (x - y t)) (w t) ∂ν := by
  rw [contDiff_infty]
  intro n
  induction n generalizing G H with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_integral_translate B (hψ.of_le (by simp)) hc hy hw x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h x := hasFDerivAt_integral_translate B (hψ.of_le (by simp)) hc hy hw x
    refine ⟨fun x => (h x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [funext fun x => (h x).fderiv]
    exact ih _ (hψ.fderiv_right (by simp)) (hc.fderiv ℝ)

/-- **Fubini's theorem** for an integral of translates. -/
theorem integral_mul_integral_translate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [SFinite μ] {f ψ : E → ℝ}
    {y : Ω → E} {w : Ω → ℝ} (hf : Integrable f μ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hy : AEStronglyMeasurable y ν) (hw : Integrable w ν) :
    Integrable (fun x => f x * ∫ t, ψ (x - y t) * w t ∂ν) μ ∧
      Integrable (fun t => (∫ x, f x * ψ (x - y t) ∂μ) * w t) ν ∧
      ∫ x, f x * ∫ t, ψ (x - y t) * w t ∂ν ∂μ = ∫ t, (∫ x, f x * ψ (x - y t) ∂μ) * w t ∂ν := by
  have hT := hw.aefinStronglyMeasurable
  set T := hT.sigmaFiniteSet
  have h₀ : ∀ᵐ t ∂ν, t ∉ T → w t = 0 :=
    (ae_restrict_iff' hT.measurableSet.compl).1 hT.ae_eq_zero_compl
  have h₁ (g : Ω → ℝ) : ∫ t in T, g t * w t ∂ν = ∫ t, g t * w t ∂ν :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (h₀.mono fun t ht h => by rw [ht h, mul_zero])
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  have h₂ : Integrable (Function.uncurry fun x t => f x * (ψ (x - y t) * w t))
      (μ.prod (ν.restrict T)) := by
    refine ((hf.norm.mul_prod hw.norm.restrict).const_mul M).mono' ?_ (.of_forall fun p => ?_)
    · exact hf.1.comp_fst.mul ((hψ.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.comp_fst.sub hy.restrict.comp_snd)).mul hw.1.restrict.comp_snd)
    · simp only [Function.uncurry, norm_mul]
      nlinarith [hM (p.1 - y p.2), mul_nonneg (norm_nonneg (f p.1)) (norm_nonneg (w p.2))]
  simp_rw [← h₁, ← integral_const_mul, ← integral_mul_const]
  refine ⟨h₂.integral_prod_left, ?_, ?_⟩
  · refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := T) ?_
      (h₀.mono fun t ht h => by simp [ht h])
    simpa [IntegrableOn, Function.uncurry, mul_assoc] using h₂.integral_prod_right
  · rw [integral_integral_swap h₂]
    simp_rw [mul_assoc]

end MeasureTheory
