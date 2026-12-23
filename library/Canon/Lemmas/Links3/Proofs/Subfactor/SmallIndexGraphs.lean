/-
The graphs of the proofs on subfactors of index below five.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Haagerup
import Canon.Lemmas.Links3.Proofs.Subfactor.StringGraph
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableData
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Graphs
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Haagerup

/-!
# The graphs of the proofs on subfactors of index below five

The constructions of the extended Haagerup subfactor and of Izumi's subfactor, and the proof that
the Haagerup subfactor is unique, give the graphs by tables.  These are the official graphs.

## Main results

* `Published3.Links.isStringGraphOf_extendedHaagerup`: the first extended Haagerup graph.
* `Published3.Links.extendedHaagerupDual_adj_eq_count`: the neighbours in the second one.
* `Published3.Links.izumi2221_adj_eq`, `Published3.Links.isStringGraphOf_izumi2221`: the graph of
  Izumi's subfactor.
* `Published3.Links.isomorphic_haagerupDual`: the second Haagerup graph.
-/

namespace Published3.Links

open SmallIndexSubfactors

/-- **The first extended Haagerup graph.**  The string graph of the proof has the edges of the
official graph, and starts at its base vertex. -/
theorem isStringGraphOf_extendedHaagerup :
    IsStringGraphOf PointedGraph.extendedHaagerup ExtendedHaagerup.graph (Equiv.refl (Fin 14)) where
  adj_eq := by decide +kernel
  start_base := by decide +kernel

/-- The weight of this string graph is `1` at the base vertex. -/
theorem extendedHaagerup_weight_base :
    ExtendedHaagerup.graph.μ PointedGraph.extendedHaagerup.base = 1 := by
  change ExtendedHaagerup.weightOf ExtendedHaagerup.weightTable ExtendedHaagerup.isEvenVertex 0 = 1
  simp [ExtendedHaagerup.weightOf, ExtendedHaagerup.isEvenVertex, ExtendedHaagerup.weightTable,
    ExtendedHaagerup.polyValue]

/-- **The second extended Haagerup graph.**  The list of the neighbours of a vertex in the proof
contains every vertex as often as it is joined to the first in the official graph. -/
theorem extendedHaagerupDual_adj_eq_count (v w : Fin 12) :
    PointedGraph.extendedHaagerupDual.adj v w =
      (ExtendedHaagerup.dualNeighbours v).count (w : ℕ) := by
  revert v w
  decide +kernel

/-- The lists of neighbours contain vertices only. -/
theorem lt_of_mem_dualNeighbours {v w : ℕ} (h : w ∈ ExtendedHaagerup.dualNeighbours v) :
    v < 12 ∧ w < 12 := by
  unfold ExtendedHaagerup.dualNeighbours at h
  split at h <;> simp at h <;> omega

/-- **The table of the graph of Izumi's subfactor** is the official graph. -/
theorem izumi2221_adj_eq (a b : Fin 8) :
    PointedGraph.izumi2221.adj a b = if Izumi2221.adjTable a b = true then 1 else 0 := by
  revert a b
  decide

/-- **The graph of Izumi's subfactor.**  The string graph of the proof has the edges of the
official graph, and starts at its base vertex. -/
theorem isStringGraphOf_izumi2221 :
    IsStringGraphOf PointedGraph.izumi2221 Izumi2221.graph (Equiv.refl (Fin 8)) where
  adj_eq := izumi2221_adj_eq
  start_base := by decide

/-- The weight of this string graph is `1` at the base vertex. -/
theorem izumi2221_weight_base : Izumi2221.graph.μ PointedGraph.izumi2221.base = 1 := by
  change Izumi2221.weight 0 = 1
  rw [Izumi2221.weight, if_pos (by decide), Izumi2221.toReal_apply]
  simp [Izumi2221.weightTable]

/-- The graph on the disjoint union of two sets of vertices with the given edges between them, and
a base vertex in the second set. -/
def bipartiteGraph {Y U : Type} (E : Y → U → Bool) (u₀ : U) : PointedGraph (Y ⊕ U) where
  adj
    | .inl y, .inr u => if E y u then 1 else 0
    | .inr u, .inl y => if E y u then 1 else 0
    | _, _ => 0
  adj_comm := by rintro (_ | _) (_ | _) <;> rfl
  base := .inr u₀

/-- **The second Haagerup graph.**  With the edges of the second row of the square in the proof of
uniqueness, the graph is the official one. -/
theorem isomorphic_haagerupDual :
    (bipartiteGraph haagerupRes haagerupGraded.u₀).Isomorphic SimpleGraph.haagerupDual :=
  ⟨Equiv.ofBijective (Sum.elim ![1, 3, 6, 7] ![0, 2, 4, 5]) (by decide), by decide, by decide⟩

end Published3.Links
