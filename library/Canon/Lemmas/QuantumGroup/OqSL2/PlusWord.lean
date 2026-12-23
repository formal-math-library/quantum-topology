/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Basic

/-!
# Words in the first row of the generators of `O_q(SL(2))`

A word `QuantumGroup.OqSL2.signWord η μ` in the generators whose row signs `η` are all `+` is a
word in the generators `a` and `b` alone.  Since `b a = q a b`, it is an invertible multiple of
the monomial `a ^ p b ^ m`, where `p` and `m` are the numbers of the signs `+` and `-` in `μ`:
a vector of the monomial basis.

## Main statements

* `QuantumGroup.OqSL2.exists_signWord_one_eq_smul`: the word is a unit multiple of
  `a ^ p b ^ m`.
* `QuantumGroup.OqSL2.exists_repr_signWord_one`: its coordinates in the monomial basis.
-/

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The number of the signs `+` in a sequence of signs. -/
def plusCount {n : ℕ} (μ : Fin n → ℤˣ) : ℕ := ∑ j, if μ j = 1 then 1 else 0

/-- The number of the signs `-` in a sequence of signs. -/
def minusCount {n : ℕ} (μ : Fin n → ℤˣ) : ℕ := ∑ j, if μ j = 1 then 0 else 1

/-- The numbers of the signs `+` and `-` add up to the length. -/
theorem plusCount_add_minusCount {n : ℕ} (μ : Fin n → ℤˣ) :
    plusCount μ + minusCount μ = n := by
  unfold plusCount minusCount
  rw [← Finset.sum_add_distrib]
  have : ∀ j : Fin n, ((if μ j = 1 then 1 else 0) + if μ j = 1 then 0 else 1 : ℕ) = 1 := by
    intro j
    split_ifs <;> rfl
  simp [this]

/-- The sum of a sequence of signs is the number of its signs `+` minus the number of its
signs `-`. -/
theorem sum_eq_plusCount_sub_minusCount {n : ℕ} (μ : Fin n → ℤˣ) :
    ∑ j, ((μ j : ℤˣ) : ℤ) = (plusCount μ : ℤ) - (minusCount μ : ℤ) := by
  unfold plusCount minusCount
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Int.units_eq_one_or (μ j) with h | h <;> simp [h]

/-- A sequence of signs whose sum is its length consists of the sign `+`. -/
theorem eq_one_of_sum_eq {n : ℕ} {μ : Fin n → ℤˣ} (h : ∑ j, ((μ j : ℤˣ) : ℤ) = n) (j : Fin n) :
    μ j = 1 := by
  have hm : minusCount μ = 0 := by
    have h1 := sum_eq_plusCount_sub_minusCount μ
    have h2 := plusCount_add_minusCount μ
    omega
  unfold minusCount at hm
  have h3 := (Finset.sum_eq_zero_iff.1 hm) j (Finset.mem_univ j)
  by_contra hne
  rw [if_neg hne] at h3
  exact absurd h3 one_ne_zero

/-- The sum of a sequence of signs is at most its length. -/
theorem sum_le_length {n : ℕ} (μ : Fin n → ℤˣ) : ∑ j, ((μ j : ℤˣ) : ℤ) ≤ n := by
  have h1 := sum_eq_plusCount_sub_minusCount μ
  have h2 := plusCount_add_minusCount μ
  omega

/-- The constant sequence `+` has no sign `-`. -/
theorem minusCount_one (n : ℕ) : minusCount (fun _ : Fin n => (1 : ℤˣ)) = 0 := by
  simp [minusCount]

/-- The constant sequence `+` has as many signs `+` as its length. -/
theorem plusCount_one (n : ℕ) : plusCount (fun _ : Fin n => (1 : ℤˣ)) = n := by
  simp [plusCount]

/-- **A word in the first row is a monomial.**  The word in the generators attached to the
constant sequence `+` of row signs and the sequence `μ` of column signs is a word in `a` and
`b`; it is an invertible multiple of `a ^ p b ^ m`, for the numbers `p` and `m` of the signs `+`
and `-` in `μ`. -/
theorem exists_signWord_one_eq_smul {n : ℕ} (μ : Fin n → ℤˣ) :
    ∃ u : Rˣ, (signWord (fun _ => 1) μ : OqSL2 R q) =
      u • monA R q (0, plusCount μ, minusCount μ) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [signWord_zero, one_smul]
    simp [monA, plusCount, minusCount]
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih fun j => μ j.castSucc
    rw [signWord_succ, hu]
    have hp : plusCount μ = plusCount (fun j => μ j.castSucc) +
        if μ (Fin.last n) = 1 then 1 else 0 := by
      unfold plusCount
      rw [Fin.sum_univ_castSucc]
    have hm : minusCount μ = minusCount (fun j => μ j.castSucc) +
        if μ (Fin.last n) = 1 then 0 else 1 := by
      unfold minusCount
      rw [Fin.sum_univ_castSucc]
    rcases Int.units_eq_one_or (μ (Fin.last n)) with h | h
    · refine ⟨u, ?_⟩
      rw [hp, hm, h, if_pos rfl, if_pos rfl, signGen_one_one, mul_smul_comm]
      unfold monA
      rw [a_mul_monomial]
      simp
    · refine ⟨q ^ plusCount (fun j => μ j.castSucc) * u, ?_⟩
      have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
      rw [hp, hm, h, if_neg hne, if_neg hne, signGen_one_neg_one, mul_smul_comm]
      unfold monA
      rw [b_mul_monomial, smul_smul, mul_comm]
      simp

/-- **The coordinates of a word in the first row**: in the monomial basis, the word attached to
the constant sequence `+` and the sequence `μ` has one nonzero coordinate, an invertible one, at
the monomial `a ^ p b ^ m`. -/
theorem exists_repr_signWord_one {n : ℕ} (μ : Fin n → ℤˣ) :
    ∃ u : Rˣ, (monomialBasis R q).repr (signWord (fun _ => 1) μ) =
      Finsupp.single (Sum.inl (0, plusCount μ, minusCount μ)) (u : R) := by
  obtain ⟨u, hu⟩ := exists_signWord_one_eq_smul (R := R) (q := q) μ
  refine ⟨u, ?_⟩
  have h : monA R q (0, plusCount μ, minusCount μ) =
      monomialBasis R q (Sum.inl (0, plusCount μ, minusCount μ)) := by
    rw [coe_monomialBasis]
    rfl
  rw [hu, h, Units.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one]

end OqSL2

end QuantumGroup
