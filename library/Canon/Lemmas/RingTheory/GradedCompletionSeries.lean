import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Series in an element of a graded completion, written degree by degree

A series `∑ c_n x ^ n` in an element `x` of a graded completion is given, degree by degree, by
finite sums of terms of the powers of `x`. This file shows that such finite sums are the terms
of an element of the graded completion, and writes the logarithm with the index of summation
`n ≥ 1` of the usual formula `log (1 + y) = ∑ (-1) ^ (n - 1) y ^ n / n`.
-/

open PowerSeries

/-- A sum over `1 ≤ n ≤ d` is the sum over `k < d` of the terms with `n = k + 1`. -/
theorem Finset.sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    ∑ n ∈ Finset.Icc 1 d, f n = ∑ k ∈ Finset.range d, f (k + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 d 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc]

namespace GradedCompletion

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `d` of a power of an element of the graded completion lies in the piece
of degree `d`. -/
theorem coeff_coe_pow_mem (x : GradedCompletion 𝒜) (n d : ℕ) :
    coeff d ((x : PowerSeries A) ^ n) ∈ 𝒜 d :=
  SubmonoidClass.coe_pow x n ▸ (x ^ n).2 d

/-- Finite sums `∑ c n • (x ^ n)_d` over sets `s d` of exponents, one for each degree `d`, are
the terms of an element of the graded completion. -/
theorem mk_sum_smul_coeff_pow_mem (x : GradedCompletion 𝒜) (c : ℕ → R) (s : ℕ → Finset ℕ) :
    (PowerSeries.mk fun d => ∑ n ∈ s d, c n • coeff d ((x : PowerSeries A) ^ n)) ∈
      GradedCompletion 𝒜 := fun d => by
  rw [coeff_mk]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (coeff_coe_pow_mem x n d)

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

omit [Algebra ℚ R] in
/-- Finite sums `∑ c n • ((g - 1) ^ n)_d` over sets `s d` of exponents, one for each degree `d`,
are the terms of an element of the graded completion. -/
theorem mk_sum_smul_coeff_sub_one_pow_mem (g : GradedCompletion 𝒜) (c : ℕ → R)
    (s : ℕ → Finset ℕ) :
    (PowerSeries.mk fun d => ∑ n ∈ s d, c n • coeff d (((g : PowerSeries A) - 1) ^ n)) ∈
      GradedCompletion 𝒜 := fun d => by
  have h : ∀ n : ℕ, (((g - 1) ^ n : GradedCompletion 𝒜) : PowerSeries A) =
      ((g : PowerSeries A) - 1) ^ n := fun n => SubmonoidClass.coe_pow (g - 1) n
  rw [coeff_mk]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (h n ▸ ((g - 1) ^ n).2 d)

/-- The logarithm with the index of summation of the usual formula: the term of degree `d` of
`log g` is the sum over `1 ≤ n ≤ d` of the terms of degree `d` of
`(-1) ^ (n - 1) (g - 1) ^ n / n`. -/
theorem coe_log_eq_mk_sum_Icc (g : GradedCompletion 𝒜) :
    ((log g : GradedCompletion 𝒜) : PowerSeries A) =
      PowerSeries.mk fun d => ∑ n ∈ Finset.Icc 1 d,
        algebraMap ℚ R ((-1) ^ (n - 1) / n) • coeff d (((g : PowerSeries A) - 1) ^ n) := by
  ext d
  rw [coeff_log, coeff_mk, Finset.sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

end Ring

end GradedCompletion
