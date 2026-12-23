import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Finset.Nat

/-!
# The truncated Clebsch–Gordan rule in two forms

The truncated Clebsch–Gordan rule at level `k` gives, for `i, j ≤ k`, the sum of the terms of
index `i + j - 2 l` for `i + j - k ≤ l ≤ min i j`.  The indices `m = i + j - 2 l` that occur are
those with `|i - j| ≤ m ≤ min (i + j) (2 k - i - j)` and `m ≡ i + j` modulo `2`, each once: these
are the fusion rules of `SU(2)` at level `k`.

## Main results

* `TruncatedClebschGordan.sum_Icc_eq_sum_filter`: the sum over `l` is the sum over the indices
  `m` that occur.
* `TruncatedClebschGordan.basis_mul_eq_sum_Icc`: a basis of a ring whose structure constants
  are `1` at the indices that occur and `0` elsewhere multiplies by the sum over `l`.
-/

namespace TruncatedClebschGordan

open Module

variable {k : ℕ}

/-- The sum of the truncated Clebsch–Gordan rule, reindexed by the indices that occur:
`l` runs over `i + j - k ≤ l ≤ min i j` exactly when `m = i + j - 2 l` runs over the indices
with `|i - j| ≤ m ≤ min (i + j) (2 k - i - j)` and `m ≡ i + j` modulo `2`. -/
theorem sum_Icc_eq_sum_filter {M : Type*} [AddCommMonoid M] (f : Fin (k + 1) → M)
    (i j : Fin (k + 1)) :
    (∑ l ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j),
        if h : (i : ℕ) + j - 2 * l < k + 1 then f ⟨i + j - 2 * l, h⟩ else 0) =
      ∑ m ∈ Finset.univ.filter fun m : Fin (k + 1) =>
        (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧ (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧
          (i : ℕ) + (j : ℕ) + (m : ℕ) ≤ 2 * k ∧ Even ((i : ℕ) + (j : ℕ) + (m : ℕ)), f m := by
  have hi := i.2
  have hj := j.2
  refine Finset.sum_bij'
    (fun l hl => (⟨(i : ℕ) + (j : ℕ) - 2 * l, by have := Finset.mem_Icc.1 hl; omega⟩ : Fin (k + 1)))
    (fun m _ => ((i : ℕ) + (j : ℕ) - (m : ℕ)) / 2) (fun l hl => ?_) (fun m hm => ?_)
    (fun l hl => ?_) (fun m hm => ?_) (fun l hl => ?_)
  · have := Finset.mem_Icc.1 hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by omega, by omega, by omega, ⟨(i : ℕ) + (j : ℕ) - l, by omega⟩⟩
  · obtain ⟨-, h₁, h₂, h₃, h₄, t, ht⟩ := Finset.mem_filter.1 hm
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · have := Finset.mem_Icc.1 hl
    dsimp only
    omega
  · obtain ⟨-, h₁, h₂, h₃, h₄, t, ht⟩ := Finset.mem_filter.1 hm
    apply Fin.ext
    dsimp only
    omega
  · have := Finset.mem_Icc.1 hl
    rw [dif_pos (by omega)]

/-- A basis `V 0, …, V k` of a ring whose structure constants are the fusion coefficients of
`SU(2)` at level `k` multiplies by the truncated Clebsch–Gordan rule. -/
theorem basis_mul_eq_sum_Icc {A : Type*} [Ring A] (V : Basis (Fin (k + 1)) ℤ A)
    (h : ∀ i j m : Fin (k + 1), V.repr (V i * V j) m =
      if (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧
        (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) + (m : ℕ) ≤ 2 * k ∧
        Even ((i : ℕ) + (j : ℕ) + (m : ℕ)) then 1 else 0) (i j : Fin (k + 1)) :
    V i * V j = ∑ l ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j),
      if h : (i : ℕ) + j - 2 * l < k + 1 then V ⟨i + j - 2 * l, h⟩ else 0 := by
  classical
  rw [sum_Icc_eq_sum_filter, ← V.sum_repr (V i * V j), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h i j m]
  split_ifs <;> simp

end TruncatedClebschGordan
