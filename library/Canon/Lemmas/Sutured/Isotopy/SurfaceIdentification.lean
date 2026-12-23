/-
Two balanced diagrams with the same surface in the manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap

/-!
# Diagrams with the same surface

Two balanced diagrams of a sutured manifold whose surfaces are the same subset of the manifold
may carry different complex structures and different fields.  The identity of the manifold gives
a diffeomorphism of their surfaces, and it preserves orientation.

## Main results

* `Sutured.BalancedDiagram.exists_diffeomorph_of_range_eq`: the identification.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Diagrams with the same surface.**  Two balanced diagrams with the same image of their
surfaces have their surfaces identified over the manifold by a diffeomorphism which preserves
orientation. -/
theorem exists_diffeomorph_of_range_eq (D D' : BalancedDiagram γ)
    (h : range D'.inclusion = range D.inclusion) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      FloerAnalysis.IsOrientationPreservingOn e univ ∧
        ∀ x, D'.inclusion (e x) = D.inclusion x := by
  obtain ⟨e, he⟩ := exists_surfaceDiffeomorph D D' (Diffeomorph.refl (𝓡∂ 3) M ∞)
    (by rw [h]; exact image_id _)
  refine ⟨e, fun z _ => det_mfderiv_pos_of_maps_diagram (Diffeomorph.refl (𝓡∂ 3) M ∞)
    (fun x => o.preservesAt_id x) (image_id _) (fun i => image_id _) e he z, he⟩

end Sutured.BalancedDiagram

end
