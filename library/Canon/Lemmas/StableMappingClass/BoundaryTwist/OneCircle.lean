/-
The boundary of a surface with one boundary circle is connected.
-/
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# The boundary of a surface with one boundary circle

## Main results

* `StableMappingClass.isPathConnected_boundary_model_of_isOfType`: the boundary is connected.
-/

open Set Surface
open scoped Manifold ContDiff

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {g : ℕ}

/-- The boundary of a surface of type `(g, 1, 0)` is connected and not empty. -/
theorem isPathConnected_boundary_model_of_isOfType (hS : IsOfType S g 1 0) :
    IsPathConnected ((𝓡∂ 2).boundary S) := by
  have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
  rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt,
    ← boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at h

end StableMappingClass
