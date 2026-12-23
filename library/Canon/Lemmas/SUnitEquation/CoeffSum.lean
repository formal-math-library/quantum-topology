import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The sum of the absolute values of the coefficients of an integer polynomial

For a polynomial `P` in several variables with integer coefficients, `SUnitEquation.coeffSum P`
is the sum of the absolute values of its coefficients.  It bounds every coefficient, and it is
subadditive and submultiplicative, so the coefficients of polynomials built by substituting
linear forms for the variables are bounded through it.

* `SUnitEquation.natAbs_coeff_le_coeffSum`: every coefficient is at most `coeffSum P`.
* `SUnitEquation.coeffSum_add_le`, `SUnitEquation.coeffSum_sum_le`: subadditivity.
* `SUnitEquation.coeffSum_mul_le`, `SUnitEquation.coeffSum_pow_le`,
  `SUnitEquation.coeffSum_prod_le`: submultiplicativity.
-/

namespace SUnitEquation

open MvPolynomial

variable {σ : Type*}

/-- The sum of the absolute values of the coefficients of a polynomial with integer
coefficients. -/
noncomputable def coeffSum (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ γ ∈ P.support, (P.coeff γ).natAbs

/-- The sum of the absolute values of the coefficients may be taken over any finite set of
exponents that contains the support. -/
theorem coeffSum_eq_sum_of_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffSum P = ∑ γ ∈ s, (P.coeff γ).natAbs := by
  refine Finset.sum_subset h fun γ _ hγ => ?_
  rw [MvPolynomial.notMem_support_iff.mp hγ, Int.natAbs_zero]

/-- Every coefficient is bounded by the sum of the absolute values of all coefficients. -/
theorem natAbs_coeff_le_coeffSum (P : MvPolynomial σ ℤ) (γ : σ →₀ ℕ) :
    (P.coeff γ).natAbs ≤ coeffSum P := by
  by_cases h : γ ∈ P.support
  · exact Finset.single_le_sum (f := fun γ => (P.coeff γ).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp]
theorem coeffSum_zero : coeffSum (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffSum]

theorem coeffSum_monomial (γ : σ →₀ ℕ) (c : ℤ) : coeffSum (monomial γ c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [coeffSum, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem coeffSum_C (c : ℤ) : coeffSum (C c : MvPolynomial σ ℤ) = c.natAbs :=
  coeffSum_monomial 0 c

@[simp]
theorem coeffSum_one : coeffSum (1 : MvPolynomial σ ℤ) = 1 :=
  coeffSum_C 1

theorem coeffSum_C_mul_X (c : ℤ) (i : σ) : coeffSum (C c * X i : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_mul_X_eq_monomial, coeffSum_monomial]

theorem coeffSum_add_le (P Q : MvPolynomial σ ℤ) :
    coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  rw [coeffSum_eq_sum_of_subset (P := P + Q) (s := P.support ∪ Q.support) support_add,
    coeffSum_eq_sum_of_subset (P := P) (Finset.subset_union_left (s₂ := Q.support)),
    coeffSum_eq_sum_of_subset (P := Q) (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun γ _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

theorem coeffSum_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coeffSum (∑ a ∈ s, f a) ≤ ∑ a ∈ s, coeffSum (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffSum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffSum_monomial_mul_le (γ : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    coeffSum (monomial γ c * Q) ≤ c.natAbs * coeffSum Q := by
  classical
  conv_lhs => rw [Q.as_sum, Finset.mul_sum]
  refine (coeffSum_sum_le _ _).trans ?_
  rw [coeffSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun δ _ => ?_
  rw [monomial_mul, coeffSum_monomial, Int.natAbs_mul]

/-- The sum of the absolute values of the coefficients is submultiplicative. -/
theorem coeffSum_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffSum (P * Q) ≤ coeffSum P * coeffSum Q := by
  classical
  conv_lhs => rw [P.as_sum, Finset.sum_mul]
  refine (coeffSum_sum_le _ _).trans ?_
  rw [coeffSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun γ _ => coeffSum_monomial_mul_le _ _ _

theorem coeffSum_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coeffSum (P ^ k) ≤ coeffSum P ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffSum_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeffSum_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coeffSum (∏ a ∈ s, f a) ≤ ∏ a ∈ s, coeffSum (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffSum_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end SUnitEquation
