import Canon.Lemmas.Cluster.LaurentPhenomenon.Pattern
import Canon.RingTheory.ClusterAlgebra.Basic

/-!
# Mutation of columns and matrix mutation

The proof of the Laurent phenomenon keeps the exchange matrix of a seed as a family of columns and
mutates them with `Cluster.LaurentPhenomenon.mutCol`. The official matrix mutation is
`Matrix.mutate`. The two agree for all integer matrices, rows and columns being swapped: a family
of columns is the transpose of the matrix that has them.

## Main results

* `SharedLemmas.mutCol_transpose`: mutating the columns of an integer matrix mutates the matrix.
* `SharedLemmas.mutCol_eq_transpose_mutate`: the same, starting from the family of columns.
-/

namespace SharedLemmas

open Cluster.LaurentPhenomenon Matrix

variable {n m : Type*} [DecidableEq n] [DecidableEq m]

/-- **The columns of the mutated matrix are the mutated columns**, for every integer matrix with
exchangeable columns and any frozen rows. -/
theorem mutCol_transpose (B : Matrix (n ⊕ m) n ℤ) (k : n) : mutCol Bᵀ k = (B.mutate k)ᵀ := by
  ext j l
  by_cases hj : j = k
  · subst hj
    simp [mutCol, mutate]
  · by_cases hl : l = Sum.inl k
    · simp [mutCol, mutate, hj, hl]
    · simp [mutCol, mutate, hj, hl, add_sub_assoc]

/-- The mutation of a family of columns is the official mutation of the matrix with these
columns. -/
theorem mutCol_eq_transpose_mutate (col : n → n ⊕ m → ℤ) (k : n) :
    mutCol col k = ((of col)ᵀ.mutate k)ᵀ :=
  mutCol_transpose (of col)ᵀ k

end SharedLemmas
