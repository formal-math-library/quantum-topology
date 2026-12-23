/-
Pointed curves with some of the further points of a pointed curve.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua

/-!
# Forgetting further points

When some of the further points of a pointed curve still meet, with the marked points, every
component, they make a pointed curve of which the given one is an extension.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.keepPoints`: the curve with the chosen further points.
-/

noncomputable section

open scoped Manifold ContDiff
open BordismB CFT Function

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m m' : ℕ}

/-- The pointed curve with the further points of index `j k` of `c`, when these and the marked
points meet every component. -/
def keepPoints (c : PointedCurve S m') (j : Fin m ↪ Fin m')
    (h : ∀ x, ∃ i : PointIndex S m, c.point (i.map id j) ∈
      connectedComponent (α := S.surface.carrier) x) : PointedCurve S m where
  complexStructure := c.complexStructure
  insertion := ⟨⟨((Embedding.refl S.points).sumMap j).trans c.insertion.1.1,
    fun i => c.insertion.coord (i.map id j)⟩, fun i => c.insertion.2 (i.map id j)⟩
  point_inl p := c.point_inl p
  exists_point_mem := h
  coord_ray := c.coord_ray

/-- A pointed curve extends the curves with some of its further points. -/
theorem isExtension_keepPoints (c : PointedCurve S m') (j : Fin m ↪ Fin m')
    (h : ∀ x, ∃ i : PointIndex S m, c.point (i.map id j) ∈
      connectedComponent (α := S.surface.carrier) x) :
    IsExtension j (c.keepPoints j h) c :=
  ⟨mdifferentiable_id, fun _ => ⟨rfl, Filter.EventuallyEq.rfl⟩⟩

end FarTopology.ConformalBlocks.PointedCurve

end
