import Canon.Geometry.Manifold.RiemannSurface.ConformalSewing

/-!
# The conformal sewing of two compact surfaces is compact

The space `BoundaryCoordinates.ConformalSewing c i d j` of the conformal sewing of two surfaces
`X` and `Y` is compact when `X` and `Y` are (`BoundaryCoordinates.ConformalSewing.compactSpace`).
-/

open Set Metric Topology

namespace BoundaryCoordinates.ConformalSewing

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n m : ℕ} (c : BoundaryCoordinates X n) (i : Fin n)
  (d : BoundaryCoordinates Y m) (j : Fin m)

/-- The sewing of two compact surfaces is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Y] :
    CompactSpace (ConformalSewing c i d j) := by
  have : CompactSpace (c.discCompl i) :=
    isCompact_iff_compactSpace.1 (c.isClosed_discCompl i).isCompact
  have : CompactSpace (d.discCompl j) :=
    isCompact_iff_compactSpace.1 (d.isClosed_discCompl j).isCompact
  exact inferInstanceAs (CompactSpace (Quot (Rel c i d j)))

end BoundaryCoordinates.ConformalSewing
