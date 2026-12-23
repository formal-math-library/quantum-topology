/-
The graphs of the proof that there is a 2D2 subfactor.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Pointed
import Canon.Lemmas.Links3.Proofs.Subfactor.StringGraph
import Canon.Lemmas.Subfactor.ADE.EpsilonConnection
import Canon.Published3.Subfactor.TwoDTwoGraph

/-!
# The principal graphs of the 2D2 subfactor

The construction of the 2D2 subfactor numbers the vertices of its two graphs by the classes of the
bipartition, and gives the graphs both as string graphs and as pointed graphs.  These are the
official graphs with other names of the vertices.

## Main results

* `Published3.Links.TwoDTwo.isomorphic_bigPointed`, `isomorphic_smallPointed`: the pointed graphs.
* `Published3.Links.TwoDTwo.isStringGraphOf_bigGraph`, `isStringGraphOf_smallGraph`: the string
  graphs.  In the second one the initial vertices are those of the class without the base vertex.
* `Published3.Links.TwoDTwo.weight_base`: their weights are `1` at the base vertex.
-/

namespace Published3.Links.TwoDTwo

open FarTopology.Subfactor.TwoDTwo Published3.Subfactor

/-- The official numbers of the vertices of the larger graph. -/
def bigEquiv : Fin 10 ≃ Fin 10 where
  toFun := ![0, 2, 5, 6, 7, 8, 1, 3, 4, 9]
  invFun := ![0, 6, 1, 7, 8, 2, 3, 4, 5, 9]
  left_inv := by decide
  right_inv := by decide

/-- The official numbers of the vertices of the smaller graph. -/
def smallEquiv : Fin 8 ≃ Fin 8 where
  toFun := ![0, 2, 5, 7, 1, 3, 4, 6]
  invFun := ![0, 4, 1, 5, 6, 2, 7, 3]
  left_inv := by decide
  right_inv := by decide

/-- **The larger graph**, pointed at the base vertex. -/
theorem isomorphic_bigPointed : bigPointed.Isomorphic twoDTwoGraph :=
  ⟨bigEquiv, rfl, by decide⟩

/-- **The smaller graph**, pointed at the base vertex. -/
theorem isomorphic_smallPointed : smallPointed.Isomorphic twoDTwoDualGraph :=
  ⟨smallEquiv, rfl, by decide⟩

/-- **The string graph of the larger graph** has the edges of the official graph, and starts at its
base vertex. -/
theorem isStringGraphOf_bigGraph : IsStringGraphOf twoDTwoGraph bigGraph bigEquiv where
  adj_eq := by decide
  start_base := by decide

/-- **The string graph of the smaller graph**, with the two classes of vertices exchanged, has the
edges of the official graph, and starts at its base vertex. -/
theorem isStringGraphOf_smallGraph :
    IsStringGraphOf twoDTwoDualGraph smallGraph.swapStart smallEquiv where
  adj_eq := by decide
  start_base := by decide

/-- The weights of the two string graphs are `1` at the base vertex. -/
theorem weight_base :
    bigGraph.μ twoDTwoGraph.base = 1 ∧ smallGraph.μ twoDTwoDualGraph.base = 1 := by
  constructor
  · change colourFactor (bigEven 0) * value (bigWeight 0) = 1
    simp [colourFactor, bigEven, bigWeight]
  · change colourFactor (smallEven 0) * value (smallWeight 0) = 1
    simp [colourFactor, smallEven, smallWeight]

end Published3.Links.TwoDTwo
