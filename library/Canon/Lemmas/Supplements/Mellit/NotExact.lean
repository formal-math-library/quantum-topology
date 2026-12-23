import Canon.Lemmas.Supplements.Mellit.DegreeZero
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The differences of the variables over the symmetric polynomials

Let `R^S` be the symmetric polynomials in `R = k[x_1, …, x_n]`. In `R ⊗_{R^S} R` every `x_i` is a
root of the polynomial with the roots `x'_1, …, x'_n`, so `x_i - x'_i` kills the product of the
`x_i - x'_j` with `j ≠ i`. For two or more variables the multiplication `R ⊗_{R^S} R → R` does not
kill this product. So the complex with terms `Λ^p V ⊗ R ⊗_{R^S} R`, where `e_i` goes to
`x_i - x'_i`, has a cycle in degree one that is no boundary: it is no resolution of `R`.

## Main results

* `Supplements.Mellit.exists_mul_difference_eq_zero`: the element that `x_i - x'_i` kills.
-/

open Soergel MvPolynomial

noncomputable section

namespace Supplements.Mellit

variable (k : Type) [CommRing k] (n : ℕ)

/-- The polynomial with the roots `x_1, …, x_n`. -/
def rootPolynomial : Polynomial (MvPolynomial (Fin n) k) :=
  ∏ j, (Polynomial.X - Polynomial.C (X j))

variable {k n}

/-- The coefficients of the polynomial with the roots `x_1, …, x_n` are symmetric. -/
theorem isSymmetric_coeff_rootPolynomial (m : ℕ) :
    ((rootPolynomial k n).coeff m).IsSymmetric := by
  intro e
  have h : (rootPolynomial k n).map (rename e : _ →ₐ[k] _).toRingHom = rootPolynomial k n := by
    rw [rootPolynomial, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, rename_X]
    exact Equiv.prod_comp e fun j => (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin n) k))
  conv_rhs => rw [← h]
  exact (Polynomial.coeff_map _ _).symm

/-- The element `x_i` is a root of the polynomial with the roots `x'_1, …, x'_n`. -/
theorem prod_toBimoduleRing (i : Fin n) :
    ∏ j, toBimoduleRing k n (.tmul (X i) 1 - .tmul 1 (X j)) = 0 := by
  let l : MvPolynomial (Fin n) k →+* BimoduleRing k n :=
    Algebra.TensorProduct.includeLeftRingHom (R := symmetricSubalgebra (Fin n) k)
  let r : MvPolynomial (Fin n) k →+* BimoduleRing k n :=
    (Algebra.TensorProduct.includeRight (R := symmetricSubalgebra (Fin n) k)).toRingHom
  have h : (rootPolynomial k n).eval₂ r (l (X i)) = (rootPolynomial k n).eval₂ l (l (X i)) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => congrArg (· * _)
      (toBimoduleRing_tmul_one (isSymmetric_coeff_rootPolynomial m)).symm
  rw [rootPolynomial, Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetProd] at h
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_)
    (h.trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))
  exact map_sub _ _ _

/-- The product of the differences of one variable and the others is not zero. -/
theorem prod_X_sub_X_ne_zero [Nontrivial k] (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (X i - X j : MvPolynomial (Fin n) k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  intro h
  have h' := congrArg (map (Ideal.Quotient.mk m)) h
  rw [map_prod, map_zero, Finset.prod_eq_zero_iff] at h'
  obtain ⟨j, hj, h'⟩ := h'
  rw [map_sub, map_X, map_X, sub_eq_zero] at h'
  exact (Finset.mem_erase.1 hj).1 (X_injective h').symm

/-- In `R ⊗_{R^S} R` the element `x_i - x'_i` kills an element that the multiplication does not
kill. -/
theorem exists_mul_difference_eq_zero [Nontrivial k] (i : Fin n) :
    ∃ s : MellitRing k n, toBimoduleRing k n (s * (.tmul (X i) 1 - .tmul 1 (X i))) = 0 ∧
      multiplication k n s ≠ 0 := by
  refine ⟨∏ j ∈ Finset.univ.erase i, (.tmul (X i) 1 - .tmul 1 (X j)), ?_, ?_⟩
  · rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_prod, prod_toBimoduleRing]
  · rw [map_prod]
    refine fun h => prod_X_sub_X_ne_zero i (Eq.trans (Finset.prod_congr rfl fun j _ => ?_) h)
    rw [map_sub, multiplication_tmul, multiplication_tmul, mul_one, one_mul]

end Supplements.Mellit

end
