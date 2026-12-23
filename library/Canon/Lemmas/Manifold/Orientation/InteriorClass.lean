/-
The interior of an oriented 3-manifold with boundary is oriented in homology.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold.Orientation
import Canon.TopManifold.Boundary
import Canon.TopManifold.ROrientation

/-!
# The orientation of the interior

An oriented atlas of a 3-manifold with boundary restricts to the interior, which has no boundary,
and there gives an orientation in local homology.

## Main results

* `Manifold3.nonempty_rOrientation_compl_boundary`: the interior of an orientable manifold with
  boundary is orientable.
-/

open Set Topology TopologicalSpace TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The interior of an orientable smooth 3-manifold with boundary has a `ℤ`-orientation. -/
theorem nonempty_rOrientation_compl_boundary {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) N) :
    Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) N)ᶜ) := by
  let U : Opens N := ⟨(TopManifold.boundary 3 N)ᶜ, by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
    exact ModelWithCorners.isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun z => by
    have hz : (z : N) ∈ (𝓡∂ 3).interior N := by
      rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary]
      exact z.2
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2 (by
      obtain ⟨e, he⟩ :=
        (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (z : N)).1 hz
      exact ⟨e.subtypeRestr ⟨z⟩, by simpa using he⟩)⟩
  obtain ⟨o⟩ := hor
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡∂ 3) (M := U)).1
    ⟨o.restrictOpens U⟩
  rwa [finrank_euclideanSpace_fin] at h

end Manifold3

end
