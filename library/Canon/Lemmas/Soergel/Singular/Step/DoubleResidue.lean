import Canon.Lemmas.Soergel.Singular.Step.Square
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Double residues

Residues in two independent variables commute, the divided difference at two free points is
symmetric in them, and a residue multiplied by a class sees only the polynomials modulo what kills
the class.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.RootCoefficient.residue_swap`: residues in two variables commute.
* `Soergel.RootCoefficient.residue_map_C_mul_divided`: the residue against the divided difference
  of the divisor is the remainder.
* `Soergel.RootCoefficient.dvd_mul_residue_divided_add`: the residue against another divided
  difference, times the divisor, modulo that polynomial.
* `Soergel.Singular.residue_class_residue`: a class times a residue at its root.
-/

open Polynomial

noncomputable section

namespace Soergel.RootCoefficient

variable {R : Type*} [CommRing R]

/-- **Residues in two variables commute.** -/
theorem residue_swap {P Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (f : R[X][X]) :
    residue P (residue (Q.map C) f) = residue Q (residue (P.map C) (Bivariate.swap f)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n p =>
    have e1 : residue (Q.map C) (monomial n p) = p * C (residue Q (X ^ n)) := by
      rw [← C_mul_X_pow_eq_monomial, residue_C_mul,
        ← Polynomial.map_X (C : R →+* R[X]), ← Polynomial.map_pow, residue_map C hQ]
    have e2 : residue (P.map C) (p.map C * C (X ^ n : R[X])) = C (residue P p) * X ^ n := by
      rw [mul_comm (p.map C), residue_C_mul, residue_map C hP, mul_comm]
    rw [e1, Bivariate.swap_monomial, e2, mul_comm p, residue_C_mul, residue_C_mul, mul_comm]

/-- The divided difference at two free points, multiplied out. -/
theorem C_add_mul_divided (f : R[X]) : C f + (X - C X) * divided f = f.map C := by
  have h := eval_add_mul_divided (f.map C) (X : R[X])
  rwa [eval_map_C_X] at h

/-- The divided difference is symmetric in the two points. -/
theorem swap_divided (f : R[X]) : Bivariate.swap (divided f) = divided f := by
  refine (monic_X_sub_C (X : R[X])).isRegular.left ?_
  show (X - C X) * _ = (X - C X) * _
  have h1 := congrArg Bivariate.swap (C_add_mul_divided f)
  simp only [map_add, map_mul, map_sub, Bivariate.swap_C, Bivariate.swap_map_C, Bivariate.swap_Y,
    Polynomial.map_X] at h1
  have h2 := C_add_mul_divided f
  linear_combination -h1 - h2

/-- The divided difference with the free point specialised. -/
theorem eval_C_divided (f : R[X]) (γ : R) : (divided f).eval (C γ) = f /ₘ (X - C γ) := by
  refine (divided_eq_of_eq (r := f.eval γ) ?_).symm
  have h := congrArg (Polynomial.eval (C γ)) (C_add_mul_divided f)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_map_apply] at h
  linear_combination -h

/-- Division by two linear factors does not depend on their order. -/
theorem divided_divided_comm (f : R[X]) (a b : R) :
    f /ₘ (X - C a) /ₘ (X - C b) = f /ₘ (X - C b) /ₘ (X - C a) := by
  nontriviality R
  have hm : ((X - C a) * (X - C b)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
  have key : ∀ u v : R, (X - C u) * (X - C v) = (X - C a) * (X - C b) →
      f /ₘ ((X - C a) * (X - C b)) = f /ₘ (X - C u) /ₘ (X - C v) := fun u v e => by
    refine (div_modByMonic_unique _
      (C (f.eval u) + (X - C u) * C ((f /ₘ (X - C u)).eval v)) hm ⟨?_, ?_⟩).1
    · conv_rhs => rw [← eval_add_mul_divided f u, ← eval_add_mul_divided (f /ₘ (X - C u)) v]
      linear_combination (-(f /ₘ (X - C u) /ₘ (X - C v))) * e
    · have h1 : (C (f.eval u) + (X - C u) * C ((f /ₘ (X - C u)).eval v)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
          (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_sub_C])))
      refine (degree_le_natDegree.trans_lt ?_)
      rw [(monic_X_sub_C a).degree_mul_comm, (monic_X_sub_C a).degree_mul, degree_X_sub_C,
        degree_X_sub_C]
      exact lt_of_le_of_lt (Nat.cast_le.mpr h1) (by norm_num)
  rw [← key a b rfl, key b a (mul_comm _ _)]

/-- The residue against the divided difference of the divisor is the remainder. -/
theorem residue_map_C_mul_divided {P : R[X]} (hP : P.Monic) (f : R[X]) :
    residue (P.map C) (f.map C * divided P) = f %ₘ P := by
  nontriviality R
  have hP' : (P.map C).Monic := hP.map C
  have e : f.map C * divided P =
      P.map C * ((f /ₘ P).map C * divided P) + (f %ₘ P).map C * divided P := by
    conv_lhs => rw [← modByMonic_add_div f P, Polynomial.map_add, Polynomial.map_mul]
    ring
  rw [e, map_add, residue_mul_self hP', zero_add]
  rcases eq_or_ne P 1 with rfl | h1
  · simp [residue_apply]
  rw [divided, residue_mul_divided hP' (lt_of_le_of_lt natDegree_map_le
    ((natDegree_modByMonic_lt f hP h1).trans_le (hP.natDegree_map C).ge)), eval_map_C_X]

/-- The residue against the divided difference of another polynomial, times the divisor, is
modulo that polynomial the negative of the remainder of the product. -/
theorem dvd_mul_residue_divided_add {P : R[X]} (hP : P.Monic) (Q f : R[X]) :
    Q ∣ P * residue (P.map C) (f.map C * divided Q) + (Q * f) %ₘ P := by
  refine ⟨residue (P.map C) (f.map C * divided P), ?_⟩
  rw [← residue_C_mul (P.map C) P, ← residue_map_C_mul_divided hP, ← map_add,
    ← residue_C_mul (P.map C) Q]
  refine residue_congr (hP.map C) ⟨f.map C * divided Q, ?_⟩
  rw [Polynomial.map_mul]
  linear_combination (f.map C * divided Q) * C_add_mul_divided P -
    (f.map C * divided P) * C_add_mul_divided Q

end Soergel.RootCoefficient

namespace Soergel.Singular

open RootCoefficient

variable {R : Type*} [CommRing R] {P cl : R[X]}

/-- A residue with a class sees only the value at the root modulo what kills the class. -/
theorem residue_class_congr (hP : P.Monic) {a b : R[X]} (h : toClass P cl a = toClass P cl b) :
    residue P (cl * a) = residue P (cl * b) := by
  refine residue_congr hP ?_
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_mul, ← mul_sub, ← map_sub]
  exact mul_eq_zero_of_mem_killing
    (Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr h))

/-- A class times a residue sees only the polynomials modulo what kills the class. -/
theorem residue_class_residue (hP : P.Monic) {Q Q' f f' : R[X][X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (h₁ : Q.map (toClass P cl) = Q'.map (toClass P cl))
    (h₂ : f.map (toClass P cl) = f'.map (toClass P cl)) :
    residue P (cl * residue Q f) = residue P (cl * residue Q' f') := by
  refine residue_class_congr hP ?_
  rw [← residue_map _ hQ, h₁, h₂, residue_map _ hQ']

/-- A scalar times a residue sees only the polynomials modulo what kills the scalar. -/
theorem mul_residue_congr (t : R) {Q Q' f f' : R[X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (h₁ : Q.map (Ideal.Quotient.mk (killing t)) = Q'.map (Ideal.Quotient.mk (killing t)))
    (h₂ : f.map (Ideal.Quotient.mk (killing t)) = f'.map (Ideal.Quotient.mk (killing t))) :
    t * residue Q f = t * residue Q' f' := by
  rw [← classMul_mk, ← classMul_mk, ← residue_map _ hQ, h₁, h₂, residue_map _ hQ']

end Soergel.Singular
