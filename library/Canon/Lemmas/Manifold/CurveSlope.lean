/-
Differential quotients of functions on a manifold along a curve.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Canon.Lemmas.Manifold.ChartMixDeriv

/-!
# Differential quotients along a curve

The derivative of a function on a manifold in the direction of a tangent vector is the limit of the
differential quotients along one curve, the same for all functions.

## Main result

* `Manifold.exists_tendsto_slope`
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Differential quotients** of functions along a curve with a given velocity. -/
theorem exists_tendsto_slope (x : M) (v : TangentSpace I x) :
    ∃ c : ℝ → M, Tendsto c (𝓝[≠] 0) (𝓝 x) ∧ ∀ f : M → F, MDifferentiableAt I 𝓘(ℝ, F) f x →
      Tendsto (fun t => t⁻¹ • (f (c t) - f x)) (𝓝[≠] 0) (𝓝 (mvfderiv I f x v)) := by
  obtain ⟨c, hc0, hc⟩ := exists_curve_hasMFDerivAt (I := I) x v
  refine ⟨c, by simpa only [ContinuousAt, hc0] using
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, fun f hf => ?_⟩
  let L : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have h1 : HasMFDerivAt I 𝓘(ℝ, F) f (c 0) L := hc0.symm ▸ hf.hasMFDerivAt
  have h2 : HasFDerivAt (f ∘ c) (L ∘L (ContinuousLinearMap.id ℝ ℝ).smulRight (v : E)) 0 :=
    (h1.comp 0 hc).hasFDerivAt
  have h3 := HasDerivAt.tendsto_slope_zero h2.hasDerivAt
  simp only [zero_add, Function.comp_apply, hc0] at h3
  have h4 : (L ∘L (ContinuousLinearMap.id ℝ ℝ).smulRight (v : E)) 1 = mvfderiv I f x v :=
    congrArg L (one_smul ℝ (v : E))
  rwa [h4] at h3

end Manifold
