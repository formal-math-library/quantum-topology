import Canon.Other.Proofs.FiniteType.LMO.CombTree
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Finset.Powerset

/-!
# The forests that replace a solid circle

The element `T^n_m` of Le, Murakami and Ohtsuki: `m` cyclically ordered points are divided into
`n` unordered blocks of two points or more and each block of `b` points carries the tree `T_b`, in
the order of the points.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open LeggedGraph

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The tree `T_b` on any number of legs, zero for fewer than two legs. -/
def treeOn : (b : ℕ) → LeggedSpace R (Fin b)
  | 0 => 0
  | 1 => 0
  | k + 2 => combTree R k

/-- The forest `T^n_m` of Le, Murakami and Ohtsuki: the sum over all divisions of `m` ordered
points into `n` unordered blocks of at least two points of the disjoint union of the trees `T_b` on
the blocks, each with the order of the points.

It is defined by recursion: `n + 1` times `T^{n+1}_m` is the sum over the choices of one block `S`
of the tree on `S` united with `T^n` on the other points.


-/
def forest : (n m : ℕ) → LeggedSpace R (Fin m)
  | 0, 0 => mapLegsCls R (Equiv.equivOfIsEmpty Empty (Fin 0)) (cls R emptyLegged)
  | 0, _ + 1 => 0
  | n + 1, m => algebraMap ℚ R (1 / (n + 1)) •
      ∑ S : Finset (Fin m), mapLegsCls R (finSumEquivOfFinset rfl rfl)
        (unionCls R (treeOn R S.card) (forest n Sᶜ.card))

end Canon.FiniteType.LMO
