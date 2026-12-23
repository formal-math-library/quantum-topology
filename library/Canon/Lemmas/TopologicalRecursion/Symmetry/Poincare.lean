/-
The Poincaré lemma for polynomials in infinitely many variables, order by order.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Poincaré lemma for polynomials in the times

Polynomials in times `x i` and in `ħ` are filtered by the order of their monomials, `1` for a time
and `2` for `ħ`.  One-forms of order `r` whose derivatives are symmetric up to order `r` are the
derivatives of a polynomial, up to order `r + 1`.

## Main definition

* `TopologicalRecursion.Symmetry.above`: the polynomials without monomials of order below `r`.

## Main result

* `TopologicalRecursion.Symmetry.exists_pderiv_sub_mem_above`.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open MvPolynomial

variable {I : Type*}

/-- Polynomials in the times `x i`, `i : I`, and in `ħ`, the variable `none`. -/
abbrev Potential (I : Type*) : Type _ := MvPolynomial (Option I) ℂ

/-- The order of a monomial: `1` for each `x i` and `2` for `ħ`. -/
def order : (Option I →₀ ℕ) →+ ℕ := Finsupp.weight fun v => v.elim 2 fun _ => 1

/-- The polynomials without monomials of order below `r`. -/
def above (r : ℕ) : Ideal (Potential I) where
  carrier := {f | ∀ m, order m < r → coeff m f = 0}
  add_mem' hf hg m hm := by rw [coeff_add, hf m hm, hg m hm, add_zero]
  zero_mem' _ _ := coeff_zero _
  smul_mem' f g hg m hm := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := congrArg order (Finset.mem_antidiagonal.1 hp)
    rw [map_add] at h
    rw [hg _ (by omega), mul_zero]

theorem above_antitone {r s : ℕ} (h : r ≤ s) {f : Potential I} (hf : f ∈ above s) : f ∈ above r :=
  fun m hm => hf m (hm.trans_le h)

theorem mul_mem_above {r s : ℕ} {f g : Potential I} (hf : f ∈ above r) (hg : g ∈ above s) :
    f * g ∈ above (r + s) := fun m hm => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := congrArg order (Finset.mem_antidiagonal.1 hp)
  rw [map_add] at h
  rcases lt_or_ge (order p.1) r with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem order_single (v : Option I) (k : ℕ) :
    order (Finsupp.single v k) = k * v.elim 2 fun _ => 1 := by
  rw [order, Finsupp.weight_single, smul_eq_mul]

theorem X_some_mem_above (i : I) : (X (some i) : Potential I) ∈ above 1 := fun m hm => by
  classical
  rw [coeff_X, if_neg]
  rintro rfl
  rw [order_single] at hm
  simp at hm

theorem X_none_mem_above : (X none : Potential I) ∈ above 2 := fun m hm => by
  classical
  rw [coeff_X, if_neg]
  rintro rfl
  rw [order_single] at hm
  simp at hm

theorem pderiv_mem_above {r : ℕ} {f : Potential I} (hf : f ∈ above (r + 1)) (i : I) :
    pderiv (some i) f ∈ above r := fun m hm => by
  rw [coeff_pderiv, hf _ (by rw [map_add, order_single]; simpa using hm), zero_mul]

/-- The degree of a monomial in the times. -/
def timeDegree : (Option I →₀ ℕ) →+ ℕ := Finsupp.weight fun v => v.elim 0 fun _ => 1

/-- The mean over the segment from `x = 0`. -/
def mean : Potential I →ₗ[ℂ] Potential I :=
  (basisMonomials (Option I) ℂ).constr ℂ fun m => monomial m ((timeDegree m + 1 : ℂ)⁻¹)

theorem coeff_mean (m : Option I →₀ ℕ) (f : Potential I) :
    coeff m (mean f) = coeff m f * (timeDegree m + 1 : ℂ)⁻¹ := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n a =>
    have h : monomial n a = a • basisMonomials (Option I) ℂ n := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, mean, Module.Basis.constr_basis, coe_basisMonomials, smul_monomial,
      smul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h1
    · rw [h1, smul_eq_mul, smul_eq_mul, mul_one]
    · rw [zero_mul]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]

theorem mean_mem_above {r : ℕ} {f : Potential I} (hf : f ∈ above r) : mean f ∈ above r :=
  fun m hm => by rw [coeff_mean, hf m hm, zero_mul]

theorem timeDegree_eq_sum {m : Option I →₀ ℕ} {s : Finset I} (h : ∀ i ∉ s, m (some i) = 0) :
    timeDegree m = ∑ i ∈ s, m (some i) := by
  rw [timeDegree, Finsupp.weight_apply, Finsupp.sum_of_support_subset (s := s.insertNone),
    Finset.sum_insertNone]
  · simp
  · intro v hv
    rcases v with - | i
    · exact Finset.none_mem_insertNone
    · exact Finset.some_mem_insertNone.2 (by_contra fun hi => Finsupp.mem_support_iff.1 hv (h i hi))
  · simp

/-- **The Poincaré lemma** for the parts of the lowest order. -/
theorem exists_pderiv_sub_mem_above {r : ℕ} {s : Finset I} {ε : I → Potential I}
    (hs : ∀ i ∉ s, ε i = 0) (hε : ∀ i, ε i ∈ above r)
    (h : ∀ i j, pderiv (some i) (ε j) - pderiv (some j) (ε i) ∈ above r) :
    ∃ B ∈ above (r + 1), ∀ i, pderiv (some i) B - ε i ∈ above (r + 1) := by
  classical
  have hB : ∑ i ∈ s, X (some i) * mean (ε i) ∈ above (r + 1) := Submodule.sum_mem _ fun i _ => by
    rw [add_comm]
    exact mul_mem_above (X_some_mem_above i) (mean_mem_above (hε i))
  refine ⟨_, hB, fun j m hm => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | hm'
  · rw [coeff_sub, pderiv_mem_above hB j m hm', hε j m hm', sub_zero]
  set M := m + Finsupp.single (some j) 1 with hM
  have key : ∀ i, M (some i) ≠ 0 →
      (M (some j) : ℂ) * coeff (M - Finsupp.single (some i) 1) (ε i) =
        M (some i) * coeff m (ε j) := fun i hi => by
    by_cases hij : i = j
    · subst hij
      rw [hM, add_tsub_cancel_right]
    have hmi : m (some i) ≠ 0 := by
      rwa [hM, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simpa using hij), add_zero] at hi
    obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single (some i) 1 :=
      ⟨m - Finsupp.single (some i) 1, (Finsupp.sub_add_single_one_cancel hmi).symm⟩
    have h1 := h j i n (by rw [map_add, order_single] at hm'; simp at hm'; omega)
    rw [coeff_sub, coeff_pderiv, coeff_pderiv, sub_eq_zero] at h1
    have h2 : M - Finsupp.single (some i) 1 = n + Finsupp.single (some j) 1 := by
      rw [hM, add_right_comm, add_tsub_cancel_right]
    rw [h2, mul_comm, mul_comm (M (some i) : ℂ)]
    convert h1 using 2 <;> simp [hM, hij, Ne.symm hij]
  have hM0 : timeDegree M = timeDegree m + 1 := by
    rw [hM, map_add, timeDegree, Finsupp.weight_single]
    simp
  have hD : (timeDegree M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hM0 ▸ Nat.succ_ne_zero _)
  rw [coeff_sub, coeff_pderiv, ← hM, coeff_sum, Finset.sum_mul, sub_eq_zero]
  have hj : (m (some j) : ℂ) + 1 = M (some j) := by simp [hM]
  have h1 : ∀ i ∈ s, coeff M (X (some i) * mean (ε i)) * (m (some j) + 1) =
      M (some i) * (coeff m (ε j) * (timeDegree M : ℂ)⁻¹) := fun i _ => by
    rw [coeff_X_mul', hj]
    split_ifs with hi
    · have hi' := Finsupp.mem_support_iff.1 hi
      have h2 : (timeDegree (M - Finsupp.single (some i) 1) : ℂ) + 1 = timeDegree M := by
        conv_rhs => rw [← Finsupp.sub_add_single_one_cancel hi', map_add, timeDegree,
          Finsupp.weight_single]
        simp [timeDegree]
      rw [coeff_mean, h2, ← mul_assoc, ← key i hi']
      ring
    · rw [Finsupp.notMem_support_iff.1 hi, Nat.cast_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  by_cases h0 : coeff m (ε j) = 0
  · rw [h0, zero_mul, mul_zero]
  · have h2 : timeDegree M = ∑ i ∈ s, M (some i) := timeDegree_eq_sum fun i hi => by
      by_contra h3
      have h4 := key i h3
      rw [hs i hi, coeff_zero, mul_zero, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at h4
      exact h4.elim h3 h0
    rw [← Nat.cast_sum, ← h2]
    field_simp

end TopologicalRecursion.Symmetry
