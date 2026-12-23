/-
Metrics on compact manifolds are complete.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete

/-!
# Compact manifolds are complete

* `Riemannian.IsComplete.of_compactSpace`: every Riemannian metric on a compact manifold is
  complete.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A metric on a compact manifold is complete. -/
theorem IsComplete.of_compactSpace [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) :
    IsComplete g :=
  IsComplete.of_lipschitz_proper g (fun _ => 0) contMDiff_const
    (fun x v => by rw [mfderiv_const]; exact (le_of_eq abs_zero).trans (Real.sqrt_nonneg _)) fun c =>
      (isClosed_le continuous_const continuous_const).isCompact

end Riemannian
