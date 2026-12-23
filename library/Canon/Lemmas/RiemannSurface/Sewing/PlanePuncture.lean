import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# The plane punctured at the origin

The model on which the conformal sewing is computed: the plane `ℂ` with the puncture `0` and the
identity coordinate.
-/

namespace BoundaryCoordinates

/-- The plane with one puncture, the origin, and the identity coordinate `w`: in the coordinate
`z = 1 / w` of the sources the puncture is the point `z = ∞`, and the closed disc `|w| ≤ 1` around
it is the region `|z| ≥ 1` together with `∞`. -/
noncomputable def planePuncture : BoundaryCoordinates ℂ 1 where
  point _ := 0
  coord _ := OpenPartialHomeomorph.refl ℂ
  coord_mem _ := StructureGroupoid.id_mem_maximalAtlas _
  point_mem _ := Set.mem_univ _
  coord_point _ := rfl
  closedBall_subset _ := Set.subset_univ _
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

end BoundaryCoordinates
