import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

/-!
# The Poisson bracket of polynomials over an algebra with derivations

Let derivations of an algebra `R` be given. Polynomials over `R` with one variable for each
derivation, as functions on a cotangent bundle, have a Poisson bracket.

## Main definitions

* `MvPolynomial.coeffDerivation`: a derivation of the coefficients, as one of the polynomials.
* `MvPolynomial.poissonBracket`: the bracket with a polynomial.
-/

noncomputable section

namespace MvPolynomial

variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- A derivation of the coefficients acts on polynomials. -/
def coeffDerivation (d : Derivation k R R) :
    Derivation k (MvPolynomial σ R) (MvPolynomial σ R) :=
  let D : MvPolynomial σ R →ₗ[k] MvPolynomial σ R :=
    { toFun := fun p => .ofCoeff ((AddMonoidAlgebra.coeff p).mapRange d (map_zero d))
      map_add' := fun p q => by ext m; exact map_add d _ _
      map_smul' := fun a p => by ext m; exact d.map_smul a _ }
  have hD (m c) : D (monomial m c) = monomial m (d c) := by
    classical
    ext n
    refine (show coeff n (D _) = d (coeff n _) from rfl).trans ?_
    rw [coeff_monomial, coeff_monomial, apply_ite d, map_zero]
  .mk' D fun p q => by
    induction p using MvPolynomial.induction_on' with
    | add p p' hp hp' => simp only [add_mul, map_add, hp, hp', add_smul, smul_add]; abel
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add q q' hq hq' => simp only [mul_add, map_add, hq, hq', add_smul, smul_add]; abel
      | monomial n b =>
        simp only [monomial_mul, hD, Derivation.leibniz, smul_eq_mul, map_add, add_comm n m]

@[simp]
theorem coeff_coeffDerivation (d : Derivation k R R) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (coeffDerivation d p) = d (coeff m p) :=
  rfl

@[simp]
theorem coeffDerivation_monomial (d : Derivation k R R) (m : σ →₀ ℕ) (c : R) :
    coeffDerivation d (monomial m c) = monomial m (d c) := by
  classical
  ext n
  rw [coeff_coeffDerivation, coeff_monomial, coeff_monomial, apply_ite d, map_zero]

@[simp]
theorem coeffDerivation_C (d : Derivation k R R) (c : R) :
    coeffDerivation (σ := σ) d (C c) = C (d c) :=
  coeffDerivation_monomial d 0 c

@[simp]
theorem coeffDerivation_X (d : Derivation k R R) (i : σ) : coeffDerivation d (X i) = 0 := by
  rw [X, coeffDerivation_monomial, d.map_one_eq_zero, map_zero]

variable [Fintype σ] (d : σ → Derivation k R R) (s : MvPolynomial σ R)

/-- The Poisson bracket with a polynomial, if the variables are dual to derivations of the
coefficients. -/
def poissonBracket : Derivation k (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i, (pderiv i s • coeffDerivation (d i) -
    coeffDerivation (d i) s • (pderiv i).restrictScalars k)

theorem poissonBracket_apply (t : MvPolynomial σ R) : poissonBracket d s t =
    ∑ i, (pderiv i s * coeffDerivation (d i) t - coeffDerivation (d i) s * pderiv i t) :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := MvPolynomial σ R)
    (M := MvPolynomial σ R)) _ _) t).trans (Finset.sum_apply _ _ _)

theorem poissonBracket_swap (t : MvPolynomial σ R) :
    poissonBracket d s t = -poissonBracket d t s := by
  rw [poissonBracket_apply, poissonBracket_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

@[simp]
theorem poissonBracket_C (r : R) : poissonBracket d s (C r) = ∑ i, pderiv i s * C (d i r) := by
  simp [poissonBracket_apply]

@[simp]
theorem poissonBracket_X (i : σ) : poissonBracket d s (X i) = -coeffDerivation (d i) s := by
  classical
  simp [poissonBracket_apply, pderiv_X, Pi.single_apply]

end MvPolynomial

end
