import Canon.Lemmas.Supergeometry.Points
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Regular

/-!
# The reduced manifold

## Main definitions

* `Supermanifold.chartedSpace`: the reduced manifold of a supermanifold of dimension `p|q` is
  locally homeomorphic to `ℝ^p`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable (M : Supermanifold.{u})

/-- The reduced manifold of a supermanifold of dimension `p|q` is locally homeomorphic to `ℝ^p`. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin M.evenDim)) M.space :=
  let e (x : M.space) : OpenPartialHomeomorph M.space (EuclideanSpace ℝ (Fin M.evenDim)) :=
    (((M.chartDomain x).openPartialHomeomorphSubtypeCoe ⟨⟨x, M.mem_chartDomain x⟩⟩).symm.trans
      (M.chartMap x).toOpenPartialHomeomorph).trans
        ((M.chartImage x).openPartialHomeomorphSubtypeCoe ⟨M.chartMap x ⟨x, M.mem_chartDomain x⟩⟩)
  { atlas := range e
    chartAt := e
    mem_chart_source := fun x => by
      simp [e, M.mem_chartDomain x]
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }

instance : LocallyCompactSpace M.space :=
  let := M.chartedSpace
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin M.evenDim)) M.space

end Supermanifold

end
