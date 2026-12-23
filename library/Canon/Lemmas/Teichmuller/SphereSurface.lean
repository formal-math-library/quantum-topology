/-
The sphere with three punctures as a surface without boundary.
-/
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Surface.IdealRealization.Boundary

/-!
# The sphere with three punctures has no boundary

The space glued from two ideal triangles along their three sides, with the side labelling
`Hyperbolic.Pleated.sphereSide`, is a surface without boundary: every side is glued to a side
of the other triangle.
-/

open scoped Manifold

namespace Teichmuller

open Hyperbolic.Pleated Surface

instance instFactSideLeTwoSphereSide : Fact (SideLeTwo sphereSide) :=
  ⟨sideLeTwo_sphereSide⟩

/-- No side of the two triangles of the sphere with three punctures is a boundary side. -/
theorem not_isBoundarySide_sphereSide (g : Fin 2) (j : Fin 3) :
    ¬ IdealRealization.IsBoundarySide sphereSide g j := by
  unfold IdealRealization.IsBoundarySide sphereSide
  revert g j
  decide

/-- The sphere with three punctures is a surface without boundary. -/
instance instBoundarylessManifoldSphere :
    BoundarylessManifold (𝓡∂ 2) (IdealRealization sphereSide) := by
  rw [← ModelWithCorners.Boundaryless.iff_boundary_eq_empty, IdealRealization.boundary_eq]
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨g, x, j, -, -, hb⟩
  exact not_isBoundarySide_sphereSide g j hb

end Teichmuller
