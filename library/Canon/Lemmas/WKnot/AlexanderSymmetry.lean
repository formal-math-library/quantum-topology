/-
Values and symmetry of the Alexander polynomial of a long w-knot diagram.
-/
import Canon.Lemmas.WKnot.ExpansionFormula

/-!
# Normalisation of the Alexander polynomial of a long w-knot

The determinant `WKnot.LongGaussDiagram.alexander` has the value `1` at `T = 1`, and its value at
`e ^ x` has no term of degree one. So if it is symmetric up to a power of `T`, it is symmetric.

## Main results

* `WKnot.LongGaussDiagram.eval₂_one_alexander`.
* `WKnot.LongGaussDiagram.invert_alexander_eq`.
-/

open LaurentPolynomial

namespace WKnot

/-- The substitution `T ↦ T⁻¹` changes the signs of the terms of odd degree of the value at
`e ^ x`. -/
theorem coeff_eval₂_exp_invert (f : ℤ[T;T⁻¹]) (j : ℕ) :
    PowerSeries.coeff j (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        (invert f)) =
      (-1) ^ j * PowerSeries.coeff j (eval₂ (Int.castRingHom (PowerSeries ℚ))
        (PowerSeries.isUnit_exp ℚ).unit f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, eq_intCast,
      ← map_intCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_isUnit_exp_unit_zpow, coeff_isUnit_exp_unit_zpow, Int.cast_neg, neg_pow (n : ℚ)]
    ring

namespace LongGaussDiagram

/-- The value of the Alexander polynomial at `1` is `1`. -/
theorem eval₂_one_alexander (K : LongGaussDiagram) : eval₂ (RingHom.id ℤ) 1 K.alexander = 1 := by
  have h (f : ℤ[T;T⁻¹]) : PowerSeries.coeff 0 (eval₂ (Int.castRingHom (PowerSeries ℚ))
      (PowerSeries.isUnit_exp ℚ).unit f) = (eval₂ (RingHom.id ℤ) 1 f : ℚ) := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, eq_intCast, ← map_intCast (PowerSeries.C (R := ℚ)),
        PowerSeries.coeff_C_mul, coeff_isUnit_exp_unit_zpow]
      simp
  have h1 := K.constantCoeff_alexanderExp
  rw [alexanderExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h] at h1
  exact_mod_cast h1

/-- If the Alexander polynomial is symmetric up to a power of `T`, then it is symmetric. -/
theorem invert_alexander_eq (K : LongGaussDiagram) {j : ℤ}
    (h : invert K.alexander = T j * K.alexander) : invert K.alexander = K.alexander := by
  have h0 := K.constantCoeff_alexanderExp
  have h1 := K.coeff_one_alexanderExp
  have h2 := coeff_eval₂_exp_invert K.alexander 1
  rw [alexanderExp] at h0 h1
  rw [h, map_mul, eval₂_T, PowerSeries.coeff_one_mul, h0, h1, coeff_isUnit_exp_unit_zpow] at h2
  have hj : (j : ℚ) = 0 := by simpa using h2
  rw [h, Int.cast_eq_zero.1 hj, T_zero, one_mul]

end LongGaussDiagram

end WKnot
