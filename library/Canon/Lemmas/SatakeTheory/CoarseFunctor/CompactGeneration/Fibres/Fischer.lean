import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Positivity

/-!
# The Fischer form on polynomials

The monomials `x ^ α` are orthogonal for the Fischer form, with square `α !`.  Multiplication by a
variable is adjoint to the derivative in its direction, and the form is positive.
-/

open MvPolynomial Finsupp
open scoped Nat

namespace SatakeTheory.CoarseFunctor.Fibres

variable {σ : Type*} [Fintype σ]

/-- The factorial of an exponent. -/
def multiFactorial (α : σ →₀ ℕ) : ℚ := ∏ s, ((α s)! : ℚ)

theorem multiFactorial_pos (α : σ →₀ ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun s _ => by positivity

theorem multiFactorial_add_single (α : σ →₀ ℕ) (s : σ) :
    multiFactorial (α + single s 1) = (α s + 1) * multiFactorial α := by
  classical
  rw [multiFactorial, multiFactorial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ (fun t => ((α t)! : ℚ)) (Finset.mem_univ s), ← mul_assoc]
  congr 1
  · rw [Finsupp.add_apply, single_eq_same, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  · exact Finset.prod_congr rfl fun t ht => by
      rw [Finsupp.add_apply, single_eq_of_ne (Finset.ne_of_mem_erase ht), add_zero]

/-- The Fischer form. -/
noncomputable def fischer : MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial σ ℚ →ₗ[ℚ] ℚ :=
  (basisMonomials σ ℚ).constr ℚ fun α => multiFactorial α • lcoeff ℚ α

theorem fischer_monomial (α : σ →₀ ℕ) (q : MvPolynomial σ ℚ) :
    fischer (monomial α 1) q = multiFactorial α * coeff α q := by
  have h := (basisMonomials σ ℚ).constr_basis ℚ
    (fun α => multiFactorial α • lcoeff (σ := σ) ℚ α) α
  rw [coe_basisMonomials] at h
  exact DFunLike.congr_fun h q

/-- Multiplication by a variable is adjoint to the derivative in its direction. -/
theorem fischer_X_mul (s : σ) (p q : MvPolynomial σ ℚ) :
    fischer (X s * p) q = fischer p (pderiv s q) := by
  suffices h : fischer ∘ₗ LinearMap.mulLeft ℚ (X s) =
      (fischer (σ := σ)).compl₂ (pderiv s).toLinearMap from
    DFunLike.congr_fun (DFunLike.congr_fun h p) q
  refine (basisMonomials σ ℚ).ext fun α => LinearMap.ext fun q => ?_
  rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.compl₂_apply,
    X, monomial_mul, one_mul, fischer_monomial, fischer_monomial, add_comm,
    multiFactorial_add_single]
  change _ = _ * coeff α (pderiv s q)
  rw [coeff_pderiv]
  ring

theorem fischer_comm (p q : MvPolynomial σ ℚ) : fischer p q = fischer q p := by
  classical
  suffices h : (fischer (σ := σ)) = fischer.flip from DFunLike.congr_fun (DFunLike.congr_fun h p) q
  refine (basisMonomials σ ℚ).ext fun α => (basisMonomials σ ℚ).ext fun β => ?_
  rw [coe_basisMonomials, LinearMap.flip_apply, fischer_monomial, fischer_monomial,
    coeff_monomial, coeff_monomial]
  rcases eq_or_ne α β with rfl | h
  · rfl
  · rw [if_neg h, if_neg h.symm, mul_zero, mul_zero]

theorem fischer_apply (p q : MvPolynomial σ ℚ) :
    fischer p q = ∑ α ∈ p.support, coeff α p * (multiFactorial α * coeff α q) := by
  conv_lhs => rw [p.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_one (coeff α p), ← smul_eq_mul, ← smul_monomial, map_smul, LinearMap.smul_apply,
    fischer_monomial, smul_eq_mul, smul_eq_mul, mul_one]

theorem fischer_self (p : MvPolynomial σ ℚ) :
    fischer p p = ∑ α ∈ p.support, multiFactorial α * coeff α p ^ 2 :=
  (fischer_apply p p).trans (Finset.sum_congr rfl fun α _ => by ring)

/-- The Fischer form is positive. -/
theorem fischer_self_nonneg (p : MvPolynomial σ ℚ) : 0 ≤ fischer p p := by
  rw [fischer_self]
  exact Finset.sum_nonneg fun α _ => mul_nonneg (multiFactorial_pos α).le (sq_nonneg _)

theorem eq_zero_of_fischer_self_eq_zero {p : MvPolynomial σ ℚ} (h : fischer p p = 0) : p = 0 := by
  rw [fischer_self, Finset.sum_eq_zero_iff_of_nonneg fun α _ =>
    mul_nonneg (multiFactorial_pos α).le (sq_nonneg _)] at h
  refine MvPolynomial.ext _ _ fun α => ?_
  by_contra hα
  exact hα (by simpa [(multiFactorial_pos α).ne'] using h α (MvPolynomial.mem_support_iff.2 hα))

end SatakeTheory.CoarseFunctor.Fibres
