import Canon.PrincipalGraph.AsaedaHaagerup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# The numbers of paths of length two in the Asaeda–Haagerup pair of graphs

In each graph of the Asaeda–Haagerup pair the vertices have two colours, and every edge joins
vertices of different colours. This file records the matrices of the numbers of paths of length
two between the vertices of the first colour: the vertices `0, 2, 4, 6, 8, 10, 11, 13, 14` of the
first graph (the nine irreducible bimodules over `N` and `N` of the Asaeda–Haagerup subfactor
`N ⊆ M`) and the vertices `1, 3, 5, 7, 9, 11` of the second graph (the six irreducible bimodules
over `M` and `N`).

## Main definitions

* `Subfactor.AsaedaHaagerupGram.rightTable`, `Subfactor.AsaedaHaagerupGram.leftTable`: the
  multiplication tables of the nine bimodules with the bimodule `M` over `N` and `N`, on the
  right and on the left.
* `Subfactor.AsaedaHaagerupGram.dualTable`: the matrix of the second graph.

## Main statements

* `Subfactor.AsaedaHaagerupGram.asaedaHaagerup_gram`,
  `Subfactor.AsaedaHaagerupGram.asaedaHaagerupDual_gram`: the tables count the paths of length
  two.
* `Subfactor.AsaedaHaagerupGram.asaedaHaagerup_bipartite`,
  `Subfactor.AsaedaHaagerupGram.asaedaHaagerupDual_bipartite`: the two colourings.
-/

namespace Subfactor.AsaedaHaagerupGram

open PointedGraph

/-- The multiplicities of the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S` in their
products with `G` on the right: the column `a` is `T a ⊗ G`. These are the numbers of paths of
length two between the vertices `0, 2, 4, 6, 8, 10, 11, 13, 14` of the first graph. -/
def rightTable : Matrix (Fin 9) (Fin 9) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 2, 1, 0, 0, 1, 0, 0;
     0, 0, 1, 2, 1, 0, 1, 0, 0;
     0, 0, 0, 1, 2, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 2, 1, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 1]

/-- The table of the products with `G` on the right is symmetric. -/
theorem rightTable_comm (a b : Fin 9) : rightTable a b = rightTable b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The multiplicities of the nine objects in their products with `G` on the left: the column
`a` is `G ⊗ T a`. -/
def leftTable : Matrix (Fin 9) (Fin 9) ℕ :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 2, 1, 0, 0, 1, 0, 0;
     0, 0, 1, 2, 0, 0, 1, 0, 1;
     0, 0, 0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 1;
     0, 0, 1, 1, 1, 0, 2, 1, 0;
     0, 0, 0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 1, 0, 1, 0, 0, 2]

/-- The numbers of paths of length two between the vertices `1, 3, 5, 7, 9, 11` of the second
graph of the Asaeda–Haagerup pair. -/
def dualTable : Matrix (Fin 6) (Fin 6) ℕ :=
  !![2, 1, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0;
     0, 1, 3, 1, 0, 1;
     0, 0, 1, 2, 1, 1;
     0, 0, 0, 1, 1, 0;
     0, 0, 1, 1, 0, 1]

/-- The vertices `0, 2, 4, 6, 8, 10, 11, 13, 14` of the first graph (`∗, b, d, d̃, b̃, ∗̃, f, h,
h̃`), in the order of the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S`. -/
def evenVertex :
    Fin 9 → {v : Fin 15 // v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))} :=
  ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩,
    ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]

/-- Each of the vertices `0, 2, 4, 6, 8, 10, 11, 13, 14` is listed once by `evenVertex`. -/
theorem evenVertex_bijective : Function.Bijective evenVertex := by decide

/-- The numbers of paths of length two between the vertices of the first colour of the first
graph are the entries of `rightTable`. -/
theorem asaedaHaagerup_gram (a b : Fin 9) :
    ∑ u, asaedaHaagerup.adj (evenVertex a).1 u * asaedaHaagerup.adj (evenVertex b).1 u =
      rightTable a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Every edge of the first graph joins a vertex among `0, 2, 4, 6, 8, 10, 11, 13, 14` to a
vertex among `1, 3, 5, 7, 9, 12`. -/
theorem asaedaHaagerup_bipartite (v w : Fin 15) (h : asaedaHaagerup.adj v w ≠ 0) :
    v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15)) ↔
      ¬ w ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15)) := by
  revert v w
  decide

/-- The vertices `1, 3, 5, 7, 9, 11` of the second graph (`a, c, e, g, ã, c̃`), in the order of
the six induced objects `I 𝟙, c, e, I (S Y), I S, c'`. -/
def dualVertex : Fin 6 → {v : Fin 12 // v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))} :=
  ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩,
    ⟨11, by decide⟩]

/-- Each of the vertices `1, 3, 5, 7, 9, 11` is listed once by `dualVertex`. -/
theorem dualVertex_bijective : Function.Bijective dualVertex := by decide

/-- The numbers of paths of length two between the vertices of the first colour of the second
graph are the entries of `dualTable`. -/
theorem asaedaHaagerupDual_gram (i j : Fin 6) :
    ∑ u, asaedaHaagerupDual.adj (dualVertex i).1 u * asaedaHaagerupDual.adj (dualVertex j).1 u =
      dualTable i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every edge of the second graph joins a vertex among `1, 3, 5, 7, 9, 11` to a vertex among
`0, 2, 4, 6, 8, 10`. -/
theorem asaedaHaagerupDual_bipartite (v w : Fin 12) (h : asaedaHaagerupDual.adj v w ≠ 0) :
    v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) ↔
      ¬ w ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) := by
  revert v w
  decide

end Subfactor.AsaedaHaagerupGram
