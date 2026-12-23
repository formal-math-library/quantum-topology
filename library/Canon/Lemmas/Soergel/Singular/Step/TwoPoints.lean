import Canon.Lemmas.Soergel.Singular.Step.DoubleResidue

/-!
# Residues of a function of two points that is constant on the diagonal

For monic `P`, `Y`, a polynomial `g` and a polynomial `φ` in two points with the value `t` at equal
points, the residue at `P` of `g` times that at `(T - u) Y` of `φ` and the residue at `Y` of that at
`(T - z) P` of `g φ` add up to `t` times the residue of `g` at `P Y`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.RootCoefficient.residue_two_points`.
-/

open Polynomial

noncomputable section

namespace Soergel.RootCoefficient

variable {R : Type*} [CommRing R]

/-- A residue against the divided difference of the outer divisor, in two variables. -/
theorem residue_residue_mul_divided {B P : R[X]} (hB : B.Monic) (hP : P.Monic) (f K : R[X]) :
    residue B (residue (P.map C) (C f * (divided B * K.map C))) = residue P (K * (f %ₘ B)) := by
  rw [residue_swap hB hP, map_mul Bivariate.swap, map_mul Bivariate.swap, Bivariate.swap_C,
    swap_divided, Bivariate.swap_map_C, ← mul_assoc, mul_comm _ (C K), residue_C_mul,
    residue_map_C_mul_divided hB]

/-- **A function of two points that is constant on the diagonal.** -/
theorem residue_two_points {P Y : R[X]} (hP : P.Monic) (hY : Y.Monic) (hP0 : 0 < P.natDegree)
    (g : R[X]) {φ : R[X][X]} {t : R} (hφ : φ.eval X = C t) :
    residue P (g * residue ((X - C X) * Y.map C) φ) +
        residue Y (residue ((X - C X) * P.map C) (g.map C * Bivariate.swap φ)) =
      t * residue (P * Y) g := by
  nontriviality R
  set δ := φ /ₘ (X - C X) with hδ
  have e : φ = C (C t) * 1 + (X - C X) * δ := by
    rw [mul_one, ← hφ, hδ, eval_add_mul_divided]
  have e' : g.map C * Bivariate.swap φ =
      C (C t) * g.map C + (X - C X) * (-(g.map C * Bivariate.swap δ)) := by
    rw [e]
    simp only [map_add, map_mul, map_sub, map_one, Bivariate.swap_C_C, Bivariate.swap_Y,
      Bivariate.swap_X]
    ring
  have hs : residue Y (residue (P.map C) (g.map C * Bivariate.swap δ)) =
      residue P (g * residue (Y.map C) δ) := by
    rw [← residue_C_mul, residue_swap hP hY, map_mul Bivariate.swap, Bivariate.swap_C]
  rw [e', e]
  simp only [map_add, mul_add, residue_mul_mul (monic_X_sub_C _) (hY.map C),
    residue_mul_mul (monic_X_sub_C _) (hP.map C), map_neg, residue_C_mul, hs]
  rw [mul_left_comm g (C t), residue_C_mul]
  have key : residue P (g * residue ((X - C X) * Y.map C) 1) +
      residue Y (residue ((X - C X) * P.map C) (g.map C)) = residue (P * Y) g := by
    rcases Nat.eq_zero_or_pos Y.natDegree with h0 | h0
    · obtain rfl : Y = 1 := hY.natDegree_eq_zero.mp h0
      simp only [Polynomial.map_one, mul_one, residue_X_sub_C, eval_one]
      rw [residue_apply 1, modByMonic_one, coeff_zero, add_zero]
    · rw [residue_eq_zero ((monic_X_sub_C _).mul (hY.map C)) (by
          rw [(monic_X_sub_C _).natDegree_mul (hY.map C), natDegree_X_sub_C, natDegree_one,
            hY.natDegree_map C]
          omega), mul_zero, map_zero, zero_add,
        residue_X_sub_C_mul (hP.map C) (by rw [hP.natDegree_map C]; exact hP0), ← divided,
        residue_residue_divided hP hY hP0 h0]
  linear_combination t * key

end Soergel.RootCoefficient
