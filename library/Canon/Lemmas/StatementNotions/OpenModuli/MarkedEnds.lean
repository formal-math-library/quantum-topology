/-
Locally constant functions on the boundary of a surface with ends.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.CutSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Locally constant functions on the boundary of a surface with ends

## Main results

* `StatementNotions.OpenModuli.IsEnds.eq_of_isEmpty`: without ends, such a function on the boundary of
  a simply connected surface is constant.
-/

open Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] {V : Type*}
  {v : (𝓡∂ 2).boundary S → V} {v' : (𝓡∂ 2).boundary S' → V}

/-- A locally constant function on the boundary is constant on its components. -/
theorem eq_of_mem_connectedComponentIn (hv : IsLocallyConstant v) {x y : (𝓡∂ 2).boundary S}
    (h : y.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x.1) : v x = v y :=
  hv.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 (mem_connectedComponentIn_iff.1 h).symm)

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] {ι : Type} {R R' c : ℝ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {e : ι → EuclideanHalfSpace 2 → S} {e' : ι → EuclideanHalfSpace 2 → S'}

/-- The edge of an end lies in the boundary. -/
theorem IsEnds.edge_mem_boundary (h : IsEnds R o e) (i : ι) {u : ℝ} (hu : 1 < |u|) (hR : |u| < R) :
    e i (edgePoint u) ∈ (𝓡∂ 2).boundary S := by
  rw [← norm_edgePoint] at hu hR
  exact ((h.isLocalDiffeomorphAt i _ hu hR).isBoundaryPoint_iff (by simp)).1
    ((HalfSpace.mem_boundary_iff (z := edgePoint u)).2 rfl)

variable [T2Space S] [T2Space S']

/-- Without ends, the boundary of a simply connected surface is connected. -/
theorem IsEnds.eq_of_isEmpty [IsEmpty ι] [SimplyConnectedSpace S] (h : IsEnds R o e) (hR : 1 < R)
    (hv : IsLocallyConstant v) (x y : (𝓡∂ 2).boundary S) : v x = v y := by
  obtain ⟨c, hc, hcR⟩ := exists_between hR
  have : CompactSpace S := ⟨by simpa using h.isCompact c hc hcR⟩
  have h1 := (Nat.card_eq_one_iff_unique.1
    (card_boundary_of_simplyConnectedSpace o ⟨x, x.2⟩).1).1
  exact eq_of_mem_connectedComponentIn hv (mem_connectedComponentIn_iff.2 (Subsingleton.elim _ _))

end StatementNotions.OpenModuli
