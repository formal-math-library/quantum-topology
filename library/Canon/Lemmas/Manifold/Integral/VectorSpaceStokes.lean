/-
Stokes' theorem for compactly supported forms on a vector space.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stokes' theorem for compactly supported forms on a vector space

## Main results

* `Manifold.integral_extDeriv_apply_eq_zero`
-/

open scoped ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

/-- The integral of a component of the exterior derivative of a compactly supported form on a
vector space is zero. -/
theorem integral_extDeriv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {γ : E → E [⋀^Fin k]→L[ℝ] F} (hγ : ContDiff ℝ 1 γ) (hs : HasCompactSupport γ)
    (v : Fin (k + 1) → E) : ∫ z, _root_.extDeriv γ z v ∂μ = 0 := by
  have hf : ∀ w, ContDiff ℝ 1 fun z => γ z w := fun w =>
    (ContinuousAlternatingMap.apply ℝ E F w).contDiff.comp hγ
  have hfs : ∀ w, HasCompactSupport fun z => γ z w := fun w =>
    hs.mono fun z hz h0 => hz (by simp [h0])
  have hc : ∀ w u, Continuous fun z => fderiv ℝ (fun y => γ y w) z u := fun w u =>
    ((hf w).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : ∀ w u, Integrable (fun z => fderiv ℝ (fun y => γ y w) z u) μ := fun w u =>
    (hc w u).integrable_of_hasCompactSupport ((hfs w).fderiv_apply ℝ u)
  have h0 : ∀ w u, ∫ z, fderiv ℝ (fun y => γ y w) z u ∂μ = 0 := fun w u => by
    have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
      (f := fun _ : E => (1 : ℝ)) (g := fun y => γ y w) (v := u) (by simp)
      (by simpa using hi w u)
      (by simpa using (hf w).continuous.integrable_of_hasCompactSupport (hfs w))
      (fun _ _ => differentiableAt_const _) fun x _ => (hf w).differentiable one_ne_zero x
    simpa using key
  have hd : ∀ z, _root_.extDeriv γ z v = ∑ i : Fin (k + 1),
      (-1) ^ (i : ℕ) • fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i) := fun z =>
    _root_.extDeriv_apply (hγ.differentiable one_ne_zero z) v
  simp only [hd]
  have hi' : ∀ i : Fin (k + 1), Integrable (fun z =>
      (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i)) μ := fun i => by
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp only [h, one_smul, neg_smul]
    exacts [hi _ _, (hi _ _).neg]
  rw [integral_finsetSum _ fun i _ => hi' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;>
    simp [h, integral_neg, h0]

end Manifold
