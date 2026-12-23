import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Graft
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Logic.Equiv.Fintype

/-!
# The trees that replace points on a solid circle

A comb on `k + 2` numbered legs is a path from the first leg to the last with the other legs
attached in order along it. A weighted sum of combs with the inner legs permuted is the tree
`T_{k+2}` of Le, Murakami and Ohtsuki, which has the symmetries of a solid circle with `k + 2`
points.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open LeggedGraph

variable (R : Type) [CommRing R]

/-- The comb with `k + 2` legs: the leg `0`, then `k` trivalent vertices carrying the legs
`1, …, k` in this order, then the leg `k + 1`. It is built by inserting at each step a vertex with
a new leg on the edge of the last leg.

-/
def comb : (k : ℕ) → LeggedSpace R (Fin (k + 2))
  | 0 => cls R strut
  | k + 1 => graftCls R (Fin.last (k + 1)) (comb k)

/-- The number of descents of a permutation: the `i` with `τ (i + 1) < τ i`. -/
def descents {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℕ :=
  Nat.count (fun i => ∃ h : i + 1 < k, τ ⟨i + 1, h⟩ < τ ⟨i, Nat.lt_of_succ_lt h⟩) k

/-- The weight `(-1) ^ r / ((k + 1) * (k choose r))` of a comb whose `k` inner legs have `r`
descents. -/
def combWeight (k r : ℕ) : ℚ := (-1) ^ r / ((k + 1) * k.choose r)

/-- A permutation of the inner numbers `1, …, k` as one of `0, …, k + 1`. -/
def fixEnds {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 2)) :=
  τ.viaFintypeEmbedding (Fin.castSuccEmb.trans (Fin.succEmb (k + 1)))

variable [Algebra ℚ R]

/-- The tree `T_{k+2}` of Le, Murakami and Ohtsuki: the sum over the permutations `τ` of the `k`
inner legs of the combs with inner legs `τ 1, …, τ k`, each weighted by
`(-1) ^ r / ((k + 1) * (k choose r))` for the number `r` of descents of `τ`.


-/
def combTree (k : ℕ) : LeggedSpace R (Fin (k + 2)) :=
  ∑ τ : Equiv.Perm (Fin k),
    algebraMap ℚ R (combWeight k (descents τ)) • mapLegsCls R (fixEnds τ) (comb R k)

end Canon.FiniteType.LMO
