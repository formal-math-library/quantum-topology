/-
Trivalent loop graphs by their defining conditions.
-/
import Canon.Jacobi.LoopPart

/-!
# Trivalent loop graphs by their defining conditions

The connected trivalent graphs with `n` loops of marked open diagrams are used through the
lemmas of this file.

## Main results

* `SkeinStructure.card_vertices_of_isLoopGraph`: for `n ≥ 2` there are `2 n - 2` vertices.
* `SkeinStructure.isLoopGraph_of_connected`: a connected graph is one.
* `SkeinStructure.isLoopGraph_remark`: marking the edges afresh keeps the number of loops.
-/

open Jacobi

namespace SkeinStructure

variable {k : Type*} [CommRing k] {M : MarkedOpenDiagram k} {n : ℕ}

/-- For `n ≥ 2` a graph with `n` loops has `2 n - 2` trivalent vertices. -/
theorem card_vertices_of_isLoopGraph (_hn : 2 ≤ n) (hM : M.IsLoopGraph n) :
    Fintype.card M.V + 2 = 2 * n :=
  hM.2

/-- A graph that is connected with one leg on every edge has as many loops as its vertices
give. -/
theorem isLoopGraph_of_connected
    (hconn : (M.attachGraph fun _ => 1).Connected) (hcard : Fintype.card M.V + 2 = 2 * n) :
    M.IsLoopGraph n :=
  ⟨hconn, hcard⟩

/-- The graph with the same gluing and other marks has as many loops. -/
theorem isLoopGraph_remark {R : Type*} [CommRing R] (hM : M.IsLoopGraph n)
    (f : M.E → PowerSeries R) :
    MarkedOpenDiagram.IsLoopGraph
      { V := M.V, E := M.E, fintypeV := M.fintypeV, decEqV := M.decEqV, fintypeE := M.fintypeE,
        decEqE := M.decEqE, glue := M.glue, glue_glue := M.glue_glue, glue_slot := M.glue_slot,
        glue_end := M.glue_end, series := f } n :=
  hM

end SkeinStructure
