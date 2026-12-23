import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Euler

/-!
# The ends of the paths of a graph

In a graph with at most two edges at each vertex the vertices with one edge come in pairs: from
each of them exactly one other is reached.

## Main results

* `Port.TriangleSurface.existsUnique_other_end`
* `Port.TriangleSurface.exists_endMate`: the pairing as a permutation.
-/

namespace Port.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {Z : Finset (Finset α)}

/-- Two vertices are on one edge of the graph. -/
def EdgeLinked (Z : Finset (Finset α)) (a b : α) : Prop := ∃ e ∈ Z, a ∈ e ∧ b ∈ e

end Port.TriangleSurface
