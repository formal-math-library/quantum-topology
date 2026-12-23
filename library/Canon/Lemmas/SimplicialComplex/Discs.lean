/-
Two triangulated discs on four vertices.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Two triangulated discs on four vertices

Two abstract complexes of dimension `2` on the vertices `0, 1, 2, 3`, for examples of boundaries
and links:

* `Geometry.SimplicialComplex.twoTriangles`: two triangles glued along an edge, a square cut
  along a diagonal, all of whose vertices are on the boundary;
* `Geometry.SimplicialComplex.conedTriangle`: the cone over the boundary of a triangle, a disc
  with one interior vertex.

The file depends on Mathlib alone.
-/

namespace Geometry.SimplicialComplex

/-- The abstract complex of the two triangles `{0, 1, 2}` and `{1, 2, 3}`, glued along the edge
`{1, 2}`: a square cut along a diagonal. -/
def twoTriangles : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {1, 2, 3})}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- The abstract complex of the three triangles `{0, 1, 3}`, `{0, 2, 3}` and `{1, 2, 3}`: the
cone with apex `3` over the boundary of the triangle `{0, 1, 2}`, a disc with one interior
vertex. Its faces are the nonempty sets of vertices other than the set of all four and the base
`{0, 1, 2}`. -/
def conedTriangle : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ ∧ s ≠ {0, 1, 2}}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_, ?_⟩⟩
    · rintro rfl
      exact hs.2.1 (Finset.univ_subset_iff.1 hts)
    · rintro rfl
      revert hs hts
      revert s
      decide

end Geometry.SimplicialComplex
