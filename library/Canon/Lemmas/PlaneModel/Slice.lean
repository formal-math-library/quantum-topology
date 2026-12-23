/-
Polynomials in two variables at a value of the second.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Slices of a polynomial in two variables

## Main definition

* `PlaneModel.slice`: the polynomial in the first variable for a value of the second.

## Main results

* `PlaneModel.natDegree_slice_le`: its degree is at most that in the first variable.
* `PlaneModel.dvd_of_slice_eq_zero`: it vanishes only if the polynomial has a linear factor.
-/

noncomputable section

namespace PlaneModel

open MvPolynomial

variable {k : Type*} [CommRing k]

/-- The polynomial in the first variable that a polynomial in two variables gives at a value of the
second. -/
def slice (t : k) : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  aeval ![Polynomial.X, Polynomial.C t]

theorem eval_slice (t y : k) (E : MvPolynomial (Fin 2) k) :
    (slice t E).eval y = eval ![y, t] E := by
  have h : (Polynomial.aeval y).comp (slice t) = aeval ![y, t] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp [slice]
  rw [← Polynomial.coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] k => φ E) h

theorem natDegree_slice_le (t : k) (E : MvPolynomial (Fin 2) k) :
    (slice t E).natDegree ≤ degreeOf 0 E := by
  rw [slice, aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have h : (algebraMap k (Polynomial k)) (coeff d E) *
      ∏ i, (![Polynomial.X, Polynomial.C t] : Fin 2 → Polynomial k) i ^ d i =
        Polynomial.C (coeff d E * t ^ d 1) * Polynomial.X ^ d 0 := by
    rw [Fin.prod_univ_two, Polynomial.algebraMap_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
    ring
  rw [h]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (monomial_le_degreeOf 0 hd)

/-- If a slice is zero, the polynomial has a linear factor in the second variable. -/
theorem dvd_of_slice_eq_zero {t : k} {E : MvPolynomial (Fin 2) k} (h : slice t E = 0) :
    X 1 - C t ∣ E := by
  set I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 1 - C t} with hI
  have h1 : ((Ideal.Quotient.mkₐ k I).comp ((Polynomial.aeval (X 0)).comp (slice t))) =
      Ideal.Quotient.mkₐ k I := by
    refine algHom_ext fun i => ?_
    fin_cases i
    · simp [slice]
    · have h2 : Ideal.Quotient.mkₐ k I (X 1 - C t) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_sub, sub_eq_zero] at h2
      exact (congrArg (Ideal.Quotient.mkₐ k I) (by simp [slice, algebraMap_eq])).trans h2.symm
  have h2 := congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] _ => φ E) h1
  simp only [AlgHom.comp_apply, h, map_zero] at h2
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2.symm)

end PlaneModel
