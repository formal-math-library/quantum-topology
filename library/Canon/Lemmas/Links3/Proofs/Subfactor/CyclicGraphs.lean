/-
The two graphs of the connection with the cyclic group of order four.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Tabulations
import Canon.Lemmas.Links3.Proofs.Subfactor.StringGraph
import Canon.Published3.PrincipalGraph.Spoke

/-!
# The graphs of the connection with the cyclic group

The proofs about the subfactor `3^(ℤ/4ℤ)` give the two graphs of its connection by tables.  The
upper one is the official spoke graph `S(3, 3, 3, 3)`, the lower one the official graph
`izumiCyclicGraph`.

## Main result

* `Published3.Links.CyclicGraphs.isStringGraphOf_graph`: both graphs.
-/

open FarTopology.Subfactor

namespace Published3.Links.CyclicGraphs

/-- The vertices of the upper graph: the vertices `3 i`, `3 i + 1`, `3 i + 2` are those of the arm
`i`, from its end to the centre, and `12` is the centre. -/
def upperEquiv : Fin 13 ≃ Option (Σ i : Fin 4, Fin (![3, 3, 3, 3] i)) where
  toFun v := if h : v.1 < 12 then
      some ⟨⟨v.1 / 3, by omega⟩, ⟨2 - v.1 % 3, by
        have : ∀ i : Fin 4, ![3, 3, 3, 3] i = 3 := by decide
        rw [this]; omega⟩⟩
    else none
  invFun w := match w with
    | some ⟨i, k⟩ => ⟨3 * i.1 + (2 - k.1), by omega⟩
    | none => 12
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The vertices of the lower graph: `7` is the fork and `10` the leaf at the centre. -/
def lowerEquiv : Fin 11 ≃ Fin 11 :=
  ⟨![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7], ![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9], by decide, by decide⟩

/-- **The graphs of the connection are the official ones.**  The upper graph is the spoke graph
`S(3, 3, 3, 3)`, the lower graph the other graph of the subfactor `3^(ℤ/4ℤ)`. -/
theorem isStringGraphOf_graph :
    IsStringGraphOf (pointedSpokeGraph ![3, 3, 3, 3] 0) Cyclic.graph upperEquiv ∧
      ∀ a b, izumiCyclicGraph.adj (lowerEquiv a) (lowerEquiv b) =
        if Cyclic.dualGraph.adj a b then 1 else 0 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end Published3.Links.CyclicGraphs
