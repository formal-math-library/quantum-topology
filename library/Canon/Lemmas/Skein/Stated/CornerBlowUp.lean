import Canon.Lemmas.Skein.Stated.CornerCharts
import Canon.Lemmas.Skein.Stated.SquareEdgeChart

/-!
# Blowing up a puncture on the boundary of a disc

The square `[-1,1]²` with one puncture, the corner `(-1,-1)`, is a disc with one boundary
puncture. Its marked surface is the square with one edge, which runs along three sides and leaves
the bottom side unmarked: the map `collapse` contracts the bottom side to the puncture, is a
homeomorphism elsewhere, and inside is smooth with positive Jacobian determinant.
-/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace CornerBlowUp

open SquareEdgeChart (Square mem_boundary)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The marked surface: the square with that one edge. -/
def markedSurface : ArcMarkedSurface SquareEdgeChart.model Square where
  Edge := Unit
  edge _ := edgeMap
  injective := fun p q h => Prod.ext rfl (injective_edgeMap h)
  edge_mem _ t := by
    rw [mem_boundary]
    rcases (mem_range_edgeMap_iff _).1 (mem_range_self t) with h | h | h
    exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl (Or.inr h)]
  finrank_eq := SquareEdgeChart.fact_finrank.out
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The square punctured at its corner. -/
def punctured : PuncturedSurface SquareEdgeChart.model Square where
  punctures := {corner}
  meets_boundary := fun _ hx =>
    ⟨corner, Finset.mem_singleton_self _, corner_mem_connectedComponentIn hx⟩
  finrank_eq := SquareEdgeChart.fact_finrank.out
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The edge follows the boundary orientation. -/
theorem isPositive_markedSurface : markedSurface.IsPositive squareOrientation := fun _ =>
  let ⟨T, hT, hc, hv, hb⟩ := exists_chart_edgeMap
  ⟨T, hT, hc, hv, fun t => hb _ t rfl⟩

/-- The square with one edge is associated to the square punctured at its corner. -/
theorem isBlowUp_collapse :
    punctured.IsBlowUp markedSurface collapse squareOrientation squareOrientation := by
  have hp : (↑punctured.punctures : Set Square) = {corner} := Finset.coe_singleton _
  refine ⟨⟨isPositive_markedSurface, surjective_collapse⟩, ?_, fun p h => ?_, ?_, ?_,
    fun β hβ _ => ?_⟩
  · rw [hp, preimage_corner]
    exact closure_unmarked.symm
  · rw [Finset.mem_singleton.1 h, preimage_corner]
    exact isConnected_bottom
  · rw [hp, preimage_corner]
    exact injOn_collapse
  · rw [hp, preimage_corner]
    exact isOpenMap_collapse
  · exact ⟨_, collapse_comp_mem hβ, SkeinCube.mem_isotopicBalls_self
      (SkeinCube.isTameBall_of_mem_orientedCharts _ (collapse_comp_mem hβ))⟩

end CornerBlowUp
