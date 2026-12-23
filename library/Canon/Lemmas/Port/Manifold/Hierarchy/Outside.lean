import Canon.Lemmas.Port.Manifold.FlowCollar
import Canon.Lemmas.Port.Manifold.Hierarchy.CompactSideTopology
import Canon.Lemmas.Port.Manifold.Hierarchy.DiscStep
import Canon.Lemmas.Port.Manifold.Hierarchy.SideManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Sides with connected outside

In a simply connected manifold each component of a compact side with connected outside has
connected edge, and a cut along a meridian disc keeps the outside connected.

## Main results

* `Port.Chartwise.IsCompactSide.exists_zero_mem_component`
* `Port.Chartwise.IsCompactSide.isConnected_edge_component`
* `Port.Chartwise.IsHandleCut.isPreconnected_neg`
* `Port.Chartwise.IsCompactSide.isPreconnected_neg_of_nonpos`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Port.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ}

/-- A component of a compact side without a point of the edge is open and closed in the manifold. -/
theorem IsCompactSide.isClopen_component [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsCompactSide h) {x : N} (hx : 0 ≤ h x)
    (hno : ∀ z ∈ connectedComponentIn {y | 0 ≤ h y} x, h z ≠ 0) :
    IsClopen (connectedComponentIn {y | 0 ≤ h y} x) := by
  have := hh.locallyPathConnectedSpace
  set X := {y | 0 ≤ h y}
  set C := connectedComponentIn X x
  refine ⟨closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hh.isCompact.isClosed)), ?_⟩
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have hOX : O ∩ X = C := by
    rw [show C = connectedComponentIn X x from rfl,
      connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc, Subtype.image_preimage_coe,
      inter_comm]
  convert hO.inter hh.isOpen_pos using 1
  exact Subset.antisymm (fun y hy => ⟨(hOX.ge hy).1,
    lt_of_le_of_ne (show y ∈ X from (hOX.ge hy).2) (hno y hy).symm⟩)
    fun y hy => hOX.le ⟨hy.1, show 0 ≤ h y from le_of_lt hy.2⟩

variable [PreconnectedSpace N]

/-- Every component of a proper compact side in a connected manifold meets its edge. -/
theorem IsCompactSide.exists_zero_mem_component [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsCompactSide h)
    (hne : {x | 0 ≤ h x} ≠ univ) {x : N} (hx : 0 ≤ h x) :
    ∃ z ∈ connectedComponentIn {y | 0 ≤ h y} x, h z = 0 := by
  by_contra! hno
  exact hne (univ_subset_iff.1 (((hh.isClopen_component hx hno).eq_univ
    ⟨x, mem_connectedComponentIn hx⟩).ge.trans (connectedComponentIn_subset _ _)))

end Port.Chartwise

end
