/-
Two-dimensional kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Main
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Main

/-!
# Kappa solutions on surfaces

A connected two-dimensional kappa solution lives on a closed surface and each of its slices has
constant positive curvature.

* `Riemannian.KappaSolutions.IsKappaSolution.compactSpace_of_surface`: the surface is compact.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_hasConstantCurvature`: the slices are round.
-/

open scoped Manifold ContDiff
open Bundle

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- **A surface kappa solution lives on a compact surface.** -/
theorem IsKappaSolution.compactSpace_of_surface (h : IsKappaSolution κ g) : CompactSpace M := by
  by_contra hM
  have : NoncompactSpace M := not_compactSpace_iff.1 hM
  exact h.false_of_noncompact_surface

/-- **Kappa solutions on surfaces are round.** -/
theorem IsKappaSolution.exists_hasConstantCurvature (h : IsKappaSolution κ g) {t : ℝ}
    (ht : t ≤ 0) : ∃ k, 0 < k ∧ HasConstantCurvature (g t) k := by
  have := h.compactSpace_of_surface
  exact h.exists_hasConstantCurvature_of_compactSpace ht

end Riemannian.KappaSolutions
