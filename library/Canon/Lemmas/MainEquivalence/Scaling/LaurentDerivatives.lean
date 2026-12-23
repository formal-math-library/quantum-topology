import Canon.Lemmas.MainEquivalence.Scaling.LaurentCoordinates

/-!
# Derivatives of Laurent polynomials

The coordinate derivations on polynomials in some of the coordinates, and the derivative with
respect to the variable of Laurent polynomials.

## Main results

* `DerivedGeometry.CoordinateSystem.deriv_aeval`, `DerivedGeometry.CoordinateSystem.deriv_single`.
-/

noncomputable section

universe u

open LaurentPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}

/-- The derivative along a coordinate of a polynomial in coordinates. -/
theorem deriv_aeval {ι σ : Type*} [DecidableEq ι] (c : CoordinateSystem k R ι) {l : σ → ι}
    (hl : Function.Injective l) (j : σ) (p : MvPolynomial σ k) :
    c.deriv (l j) (MvPolynomial.aeval (fun i => c.coord (l i)) p) =
      MvPolynomial.aeval (fun i => c.coord (l i)) (MvPolynomial.pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : MvPolynomial.aeval (fun i => c.coord (l i)) (MvPolynomial.pderiv j
        (MvPolynomial.X i : MvPolynomial σ k)) = if l j = l i then 1 else 0 := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.aeval _), map_one,
        map_zero]
      exact if_congr (eq_comm.trans hl.eq_iff.symm) rfl rfl
    simp only [map_mul, Derivation.leibniz, hp, map_add, MvPolynomial.aeval_X, c.deriv_coord,
      smul_eq_mul, h]

/-- The derivative with respect to the variable of Laurent polynomials. -/
theorem deriv_single (c : CoordinateSystem k R (Fin n))
    {c' : CoordinateSystem k R[T;T⁻¹] (Fin (n + 1))}
    (h : ∀ j, c'.coord j.castSucc = algebraMap R R[T;T⁻¹] (c.coord j))
    (h' : c'.coord (Fin.last n) = T 1) (i : ℤ) (r : R) :
    c'.deriv (Fin.last n) (.single i r : R[T;T⁻¹]) = .single (i - 1) (i • r) := by
  let e : Derivation k R[T;T⁻¹] R[T;T⁻¹] :=
    (.single (-1) 1 : R[T;T⁻¹]) • extendDerivation (0 : Derivation k R R) 1
  have he (i : ℤ) (r : R) : e (.single i r) = .single (i - 1) (i • r) := by
    refine (congrArg ((.single (-1) 1 : R[T;T⁻¹]) * ·) (extendDerivation_single _ _ _ _)).trans ?_
    rw [AddMonoidAlgebra.single_mul_single, one_mul, one_mul, Derivation.zero_apply, zero_add,
      neg_add_eq_sub]
  have : c'.deriv (Fin.last n) = e := c'.derivation_ext fun j => by
    rw [c'.deriv_coord]
    induction j using Fin.lastCases with
    | last =>
      rw [if_pos rfl, h']
      exact ((he 1 1).trans (by simp)).symm
    | cast j =>
      rw [if_neg (Fin.castSucc_lt_last j).ne', h]
      exact ((he 0 _).trans (by simp)).symm
  rw [this, he]

end DerivedGeometry.CoordinateSystem

end
