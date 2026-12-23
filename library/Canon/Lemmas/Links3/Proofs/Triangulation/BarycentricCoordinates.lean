import Canon.Trisection.Proofs.ChainMail.Velocity

/-!
# Barycentric coordinates in a triangulated space

The proofs about triangulated 4-manifolds read the barycentric coordinates of a point off the
homeomorphism of the triangulation with the geometric realisation of its complex.

## Main results

* `Published3.Links.BarycentricCoordinates.coord_eq_iff`
-/

namespace Published3.Links.BarycentricCoordinates

/-- **Barycentric coordinates.** The coordinates of the point `y` of a triangulated space are the
point `x` of the geometric realisation that the homeomorphism of the triangulation sends to `y`. -/
theorem coord_eq_iff {X : Type} [TopologicalSpace X] (T : TriangulationB X) (y : X)
    (x : Fin T.numVertices → ℝ) :
    HandleCalculus.ChainMail.coord T y = x ↔
      ∃ h : x ∈ ⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s,
        T.toHomeomorph ⟨x, h⟩ = y := by
  constructor
  · rintro rfl
    exact ⟨(T.toHomeomorph.symm y).2, T.toHomeomorph.apply_symm_apply y⟩
  · rintro ⟨h, rfl⟩
    exact congrArg Subtype.val (T.toHomeomorph.symm_apply_apply ⟨x, h⟩)

end Published3.Links.BarycentricCoordinates
