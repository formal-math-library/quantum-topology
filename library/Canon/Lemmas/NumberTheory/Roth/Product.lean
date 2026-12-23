/-
Products of polynomials in disjoint sets of variables, for Roth's lemma.
-/
import Canon.Lemmas.NumberTheory.Roth.Hasse

/-!
# Roth's lemma: products of polynomials in disjoint variables

A polynomial `U` in the variables `X₁, …, Xₘ` and a polynomial `V` in one variable give the
polynomial `U(X₁, …, Xₘ) V(X₀)` in `m + 1` variables, written here as
`rename Fin.succ U * Polynomial.aeval (X 0) V`.  Coefficients, Hasse derivatives and translations
of such a product are computed factor by factor, and the matrix of Hasse derivatives of a sum of
`k` such products is a product of two matrices, one for each set of variables.

## Main statements

* `MvPolynomial.coeff_rename_succ_mul_aeval`: the coefficient of `X₀ ^ j X ^ I` is the product of
  the coefficient of `X ^ I` in `U` and of the coefficient of `X₀ ^ j` in `V`.
* `MvPolynomial.hasseDeriv_rename_succ_mul_aeval`: the Hasse derivative of multi-index `(j, I)`
  is the product of the Hasse derivatives of the two factors.
* `MvPolynomial.translate_rename_succ_mul_aeval`: the translation by `ξ` is the product of the
  translations of the two factors.
* `MvPolynomial.det_hasseDeriv_sum_rename_succ_mul_aeval`: the determinant of the Hasse
  derivatives of multi-indices `(j, I i)` of `∑ l, φ l (X₁, …, Xₘ) ψ l (X₀)` is the product of the
  determinant of the derivatives of the `φ l` and of the Wronskian of the `ψ l`.
-/

open Finsupp

namespace MvPolynomial

section Product

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The isomorphism of polynomials in `m + 1` variables with polynomials in one variable over
polynomials in `m` variables sends constants to constants. -/
theorem finSuccEquiv_C (a : R) : finSuccEquiv R m (C a) = Polynomial.C (C a) := by
  simp [finSuccEquiv_apply]

/-- A polynomial in the last `m` variables is a constant polynomial in the first variable. -/
theorem finSuccEquiv_rename_succ (U : MvPolynomial (Fin m) R) :
    finSuccEquiv R m (rename Fin.succ U) = Polynomial.C U := by
  induction U using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- A polynomial in the first variable, as a polynomial in one variable over polynomials in the
last `m` variables, has constant coefficients. -/
theorem finSuccEquiv_aeval_X_zero (V : Polynomial R) :
    finSuccEquiv R m (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) V) =
      V.map (C : R →+* MvPolynomial (Fin m) R) := by
  induction V using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, finSuccEquiv_C, finSuccEquiv_X_zero]

/-- The coefficient of `X₀ ^ j X ^ I` in the product `U(X₁, …, Xₘ) V(X₀)` is the product of the
coefficient of `X ^ I` in `U` and the coefficient of `X₀ ^ j` in `V`. -/
theorem coeff_rename_succ_mul_aeval (I : Fin m →₀ ℕ) (j : ℕ) (U : MvPolynomial (Fin m) R)
    (V : Polynomial R) :
    coeff (cons j I) (rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) V)
      = coeff I U * V.coeff j := by
  rw [← finSuccEquiv_coeff_coeff, map_mul, finSuccEquiv_rename_succ, finSuccEquiv_aeval_X_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm U, coeff_C_mul, mul_comm]

/-- The product of binomial coefficients of the Hasse derivative of multi-index `(j, I)` at the
exponent `(l, L)` splits off the factor of the first variable. -/
theorem prod_cons_choose (I L : Fin m →₀ ℕ) (j l : ℕ) :
    ((cons j I).prod fun h i => ((cons l L) h + i).choose i) =
      (l + j).choose j * I.prod fun h i => (L h + i).choose i := by
  rw [Finsupp.prod_fintype (cons j I) (fun h i => ((cons l L) h + i).choose i)
      fun h => Nat.choose_zero_right _,
    Finsupp.prod_fintype I (fun h i => (L h + i).choose i) fun h => Nat.choose_zero_right _,
    Fin.prod_univ_succ]
  simp only [cons_zero, cons_succ]

/-- The Hasse derivative of multi-index `(j, I)` of the product `U(X₁, …, Xₘ) V(X₀)` is the product
of the Hasse derivative of multi-index `I` of `U` and the Hasse derivative of order `j` of `V`. -/
theorem hasseDeriv_rename_succ_mul_aeval (I : Fin m →₀ ℕ) (j : ℕ) (U : MvPolynomial (Fin m) R)
    (V : Polynomial R) :
    hasseDeriv (cons j I)
        (rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) V)
      = rename Fin.succ (hasseDeriv I U) *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) (Polynomial.hasseDeriv j V) := by
  ext L
  obtain ⟨l, L, rfl⟩ : ∃ (l : ℕ) (L' : Fin m →₀ ℕ), L = cons l L' :=
    ⟨L 0, L.tail, (cons_tail L).symm⟩
  have hadd : cons l L + cons j I = cons (l + j) (L + I) := by
    ext a
    refine Fin.cases ?_ (fun a => ?_) a <;> simp
  rw [coeff_hasseDeriv, hadd, coeff_rename_succ_mul_aeval, coeff_rename_succ_mul_aeval,
    coeff_hasseDeriv, Polynomial.hasseDeriv_coeff, prod_cons_choose]
  push_cast
  ring

/-- The translation by `ξ` of the product `U(X₁, …, Xₘ) V(X₀)` is the product of the translation of
`U` by `(ξ₁, …, ξₘ)` and the translation of `V` by `ξ₀`. -/
theorem translate_rename_succ_mul_aeval (ξ : Fin (m + 1) → R) (U : MvPolynomial (Fin m) R)
    (V : Polynomial R) :
    translate ξ (rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) V)
      = rename Fin.succ (translate (fun h => ξ h.succ) U) *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) (Polynomial.taylor (ξ 0) V) := by
  have h1 : (translate ξ).comp (rename Fin.succ) =
      (rename Fin.succ).comp (translate fun h : Fin m => ξ h.succ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [translate]
  have h2 : translate ξ (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) V) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) (Polynomial.taylor (ξ 0) V) := by
    rw [← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [translate]
  rw [map_mul, h2]
  exact congrArg (· * _) (DFunLike.congr_fun h1 U)

/-- For the polynomial `∑ l, φ l (X₁, …, Xₘ) ψ l (X₀)`, the determinant of the Hasse derivatives of
multi-indices `(j, I i)` is the product of the determinant of the Hasse derivatives of multi-indices
`I i` of the polynomials `φ l` and the determinant of the Hasse derivatives of orders `j` of the
polynomials `ψ l`. -/
theorem det_hasseDeriv_sum_rename_succ_mul_aeval {k : ℕ} (φ : Fin k → MvPolynomial (Fin m) R)
    (ψ : Fin k → Polynomial R) (I : Fin k → (Fin m →₀ ℕ)) :
    (Matrix.of fun i j : Fin k => hasseDeriv (cons (j : ℕ) (I i))
        (∑ l, rename Fin.succ (φ l) *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) (ψ l))).det
      = rename Fin.succ (Matrix.of fun i l : Fin k => hasseDeriv (I i) (φ l)).det *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R)
            (Matrix.of fun l j : Fin k => Polynomial.hasseDeriv (j : ℕ) (ψ l)).det := by
  have hmul : (Matrix.of fun i j : Fin k => hasseDeriv (cons (j : ℕ) (I i))
        (∑ l, rename Fin.succ (φ l) *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R) (ψ l))) =
      (rename Fin.succ : MvPolynomial (Fin m) R →ₐ[R] _).toRingHom.mapMatrix
          (Matrix.of fun i l : Fin k => hasseDeriv (I i) (φ l)) *
        (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) R)).toRingHom.mapMatrix
          (Matrix.of fun l j : Fin k => Polynomial.hasseDeriv (j : ℕ) (ψ l)) := by
    ext i j
    simp [Matrix.mul_apply, map_sum, hasseDeriv_rename_succ_mul_aeval]
  rw [hmul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det]
  rfl

end Product

end MvPolynomial
