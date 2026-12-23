import Canon.Other.Proofs.FiniteType.WKnot.Alexander
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Normalised Alexander polynomials

The Alexander polynomial of a diagram takes the value one at one, and two associated Laurent
polynomials with that value differ by a power of the variable.
-/

noncomputable section

namespace Canon.FiniteType.WKnot

open LaurentPolynomial

theorem GaussDiagram.eval₂_one_alexander (D : GaussDiagram) :
    eval₂ (RingHom.id ℤ) 1 D.alexander = 1 := by
  rw [GaussDiagram.alexander, RingHom.map_det]
  convert (Matrix.det_one (n := D.arrows) (R := ℤ))
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.mul_diagonal, mul_sub, Matrix.one_apply, apply_ite]

theorem exists_associated_alexander_eval₂_one (D : GaussDiagram) :
    ∃ p : LaurentPolynomial ℤ, Associated p D.alexander ∧ eval₂ (RingHom.id ℤ) 1 p = 1 :=
  ⟨_, Associated.refl _, D.eval₂_one_alexander⟩

/-- The units of the Laurent polynomials over the integers are the powers of the variable up to
sign. -/
theorem exists_eq_C_mul_T_of_isUnit {u : LaurentPolynomial ℤ} (hu : IsUnit u) :
    ∃ (r : ℤ) (k : ℤ), u = C r * T k := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
  obtain ⟨m, a, ha⟩ := u.exists_T_pow
  obtain ⟨l, b, hb⟩ := v.exists_T_pow
  have hab : a * b = Polynomial.X ^ (m + l) := Polynomial.toLaurent_injective <| by
    rw [map_mul, ha, hb, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add, mul_mul_mul_comm, hv,
      one_mul]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (m + l)).1 ⟨b, hab.symm⟩
  obtain ⟨c, hc⟩ := hi.symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 c.isUnit
  refine ⟨r, (i : ℤ) - m, ?_⟩
  have hu' : Polynomial.toLaurent a * T (-(m : ℤ)) = u := by
    rw [ha, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
  rw [← hu', ← hc, ← hr, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
    mul_comm (T (i : ℤ)), mul_T_assoc, sub_eq_add_neg]

/-- Associated Laurent polynomials that take the value one at one differ by a power of the
variable. -/
theorem exists_eq_T_mul_of_associated {p q : LaurentPolynomial ℤ} (h : Associated p q)
    (hp : eval₂ (RingHom.id ℤ) 1 p = 1) (hq : eval₂ (RingHom.id ℤ) 1 q = 1) :
    ∃ k : ℤ, q = T k * p := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨r, k, hk⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  rw [map_mul, hp, one_mul, hk, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one,
    RingHom.id_apply] at hq
  refine ⟨k, ?_⟩
  rw [hk, hq, map_one, one_mul, mul_comm]

end Canon.FiniteType.WKnot
