/-
The graph of neighbouring triangles and the dual graph.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SurfaceCollapse
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.Links2.PureComplex
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Neighbouring triangles and the dual graph

The proofs about collapsing surfaces join two triangles of a finite set when they have an edge in
common.  This is the official dual graph of the two-dimensional complex, as a graph on all finite
sets of vertices in which only the triangles of the complex have neighbours.

## Main results

* `Published3.Links.TriangleDualGraph.dualGraph_eq_map`
-/

namespace Published3.Links.TriangleDualGraph

open Published2.Pseudomanifold Published2.PureComplex Published2.SimplicialComplex

variable {α : Type*}

/-- **The graph of neighbouring triangles** is the official dual graph of the complex that the
triangles generate, with the other finite sets as isolated vertices. -/
theorem dualGraph_eq_map {K : Finset (Finset α)} (hK : ∀ s ∈ K, s.card = 3) :
    LowDimensionalTopology.Tower.dualGraph K =
      (dualGraph (generatedBy (K : Set (Finset α))) 2).map (Function.Embedding.subtype _) := by
  have hf := facets_generatedBy (T := (K : Set (Finset α))) (d := 2) hK
  ext s u
  rw [LowDimensionalTopology.Tower.dualGraph_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨hne, hs, hu, e, he, hes, heu⟩
    exact ⟨⟨s, hf.ge hs⟩, ⟨u, hf.ge hu⟩, ⟨fun h => hne (congrArg Subtype.val h), e,
      ⟨⟨s, hf.ge hs, hes⟩, he⟩, hes, heu⟩, rfl, rfl⟩
  · rintro ⟨⟨s, hs⟩, ⟨u, hu⟩, ⟨hne, r, hr, hrs, hru⟩, rfl, rfl⟩
    exact ⟨fun e => hne (Subtype.ext e), hf.le hs, hf.le hu, r, hr.2, hrs, hru⟩

end Published3.Links.TriangleDualGraph
