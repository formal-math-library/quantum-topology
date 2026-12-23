/-
The simple graph of the circles of a state.
-/
import Canon.Diagram.ReducedStateGraph
import Mathlib.Combinatorics.Graph.Simple

/-!
# The simple graph of the circles of a state

The reduced state graph is a `Graph`, which may have loops.  Its arguments on walks, cycles and
trees are made in the simple graph of its edges between different circles, to which this file
compares it.  For an adequate state there are no other edges.

## Main definitions

* `SkeinStructure.StateGraph.circleGraph D s`: two circles are adjacent when they are different
  and some crossing joins them.
* `SkeinStructure.StateGraph.circleGraphIso`: it is the simple graph of the reduced state graph.

## Main results

* `SkeinStructure.StateGraph.edgeSet_reducedStateGraph_eq`: without loops the edges agree.
-/

open Diagram

namespace SkeinStructure.StateGraph

variable (D : PD) (s : D.State)

/-- Two circles of a state are adjacent when they are different and some crossing joins them. -/
def circleGraph : SimpleGraph (D.Circle s) where
  Adj u v := u ≠ v ∧ ∃ c, (D.stateGraph s).IsLink c u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hc => hc.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {D s}

/-- Adjacency in the simple graph of the circles is that of the reduced state graph between
different circles. -/
theorem circleGraph_adj_iff {u v : D.Circle s} :
    (circleGraph D s).Adj u v ↔ u ≠ v ∧ (D.reducedStateGraph s).Adj u v :=
  and_congr_right fun _ =>
    ⟨fun h => ⟨s(u, v), rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

variable (D s) in
/-- The simple graph of the reduced state graph is the simple graph of the circles. -/
def circleGraphIso : (D.reducedStateGraph s).toSimpleGraph ≃g circleGraph D s where
  toEquiv := Equiv.Set.univ _
  map_rel_iff' {u v} := by
    rw [Graph.toSimpleGraph_adj, circleGraph_adj_iff]
    exact and_congr (not_congr Subtype.ext_iff.symm) Iff.rfl

/-- A state without a crossing on one circle has a reduced state graph without loops. -/
theorem loopless_reducedStateGraph (h : ∀ c, D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    (D.reducedStateGraph s).Loopless := by
  refine Graph.loopless_iff_forall_ne_of_adj.2 fun u v ⟨e, _, c, hc⟩ huv => h c ?_
  subst huv
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hc
  exacts [h1.symm.trans h2, h2.symm.trans h1]

/-- Without loops the edges of the reduced state graph are those of the simple graph of the
circles. -/
theorem edgeSet_reducedStateGraph_eq [(D.reducedStateGraph s).Loopless] :
    (D.reducedStateGraph s).edgeSet = (circleGraph D s).edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | hf u v =>
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
      have hne := hxy.ne
      obtain ⟨he', c, hc⟩ := hxy
      rw [he']
      exact ⟨hne, c, hc⟩
    · exact fun h => Graph.IsLink.edge_mem ⟨rfl, h.2⟩

end SkeinStructure.StateGraph
