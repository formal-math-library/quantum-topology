import Canon.Lemmas.Port.Manifold.EuclideanPlane
import Canon.Lemmas.Port.Manifold.Disc.Orientation
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Embedded plane domains and isotopy

An embedded open set of the plane in an oriented surface is positive at a point when its chart
expression there has local degree one. A smooth embedding with a positive frame is positive,
positivity is unchanged along isotopies, and two positive parametrisations differ by a map of
local degree one.
-/

noncomputable section

open Filter Topology Metric Set Module
open scoped Manifold ContDiff unitInterval

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

variable {o : ManifoldOrientation (𝓡∂ 2) M} {γ : EuclideanPlane → M} {U : Set EuclideanPlane}
  {p : EuclideanPlane}

omit [IsManifold (𝓡∂ 2) 1 M] in
/-- An injective continuous plane domain avoids the boundary of the surface. -/
theorem isInteriorPoint_of_plane_injOn {γ : EuclideanPlane → M} {U : Set EuclideanPlane}
    {p : EuclideanPlane} (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U) (hp : p ∈ U) :
    (𝓡∂ 2).IsInteriorPoint (γ p) := by
  set e := extChartAt (𝓡∂ 2) (γ p)
  have hV : IsOpen (U ∩ γ ⁻¹' e.source) :=
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hW := isOpen_image_of_continuousOn_injOn hV
    ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2)
    fun v hv w hw h => hi hv.1 hw.1 (e.injOn hv.2 hw.2 h)
  refine ModelWithCorners.isInteriorPoint_iff.2 (mem_interior.2
    ⟨_, ?_, hW, p, ⟨hp, mem_extChartAt_source _⟩, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact e.map_source hv.2

end Port

end
