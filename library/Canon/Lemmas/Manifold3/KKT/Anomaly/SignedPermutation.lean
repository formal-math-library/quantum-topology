/-
Signed permutations of the coordinates of three-space.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Manifold3.KKT.Anomaly.ScreenDensity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Signed permutations of the coordinates

A permutation of the coordinates with signs is a linear isometry of three-space; it preserves the
solid angle form when it preserves the determinant, as the half turns about the axes and the
cyclic exchange of the axes do.

## Main definitions

* `Manifold3.KKT.signedPerm`: the isometry.

## Main results

* `Manifold3.KKT.solidAngleForm_signedPerm`
* `Manifold3.KKT.tripleDet_halfTurn`, `Manifold3.KKT.tripleDet_cycle`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

/-- The isometry with `i`-th coordinate `ε i` times the coordinate `π i`. -/
def signedPerm (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 fun i => ((ε i : ℤ) : ℝ) * x (π i)
  invFun x := WithLp.toLp 2 fun i => ((ε (π.symm i) : ℤ) : ℝ) * x (π.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by
    ext i
    have h : ((ε (π.symm i) : ℤ) : ℝ) * ((ε (π.symm i) : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp [← mul_assoc, h]
  right_inv x := by
    ext i
    have h : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp [← mul_assoc, h]
  norm_map' x := by
    have hnorm : ∀ y : R3, ‖y‖ ^ 2 = ∑ i, y i ^ 2 := EuclideanSpace.real_norm_sq_eq
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hnorm, hnorm]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp π fun i => x i ^ 2)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

@[simp]
theorem signedPerm_apply (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) (x : R3) (i : Fin 3) :
    signedPerm π ε x i = ((ε i : ℤ) : ℝ) * x (π i) := rfl

/-- A coordinate vector goes to a signed coordinate vector. -/
theorem signedPerm_single (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) (i : Fin 3) :
    signedPerm π ε (EuclideanSpace.single (π i) 1) =
      ((ε i : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

open Jacobi.Convergence (tripleDet solidAngleForm_eq)

/-- An isometry that preserves the determinant preserves the solid angle form. -/
theorem solidAngleForm_signedPerm {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hdet : ∀ y X Z : R3, tripleDet (signedPerm π ε y) (signedPerm π ε X) (signedPerm π ε Z) =
      tripleDet y X Z) (y X Z : R3) :
    Manifold.solidAngleForm (signedPerm π ε y) ![signedPerm π ε X, signedPerm π ε Z] =
      Manifold.solidAngleForm y ![X, Z] := by
  rw [solidAngleForm_eq, solidAngleForm_eq, hdet, LinearIsometryEquiv.norm_map]

/-- Signs of product one preserve the determinant. -/
theorem tripleDet_halfTurn {ε : Fin 3 → ℤˣ} (hε : ε 0 * ε 1 * ε 2 = 1) (y X Z : R3) :
    tripleDet (signedPerm 1 ε y) (signedPerm 1 ε X) (signedPerm 1 ε Z) = tripleDet y X Z := by
  have h : ((ε 0 : ℤ) : ℝ) * (ε 1 : ℤ) * (ε 2 : ℤ) = 1 := by
    have h0 := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hε
    simpa using h0
  simp only [tripleDet, signedPerm_apply, Equiv.Perm.one_apply]
  linear_combination (y 0 * (X 1 * Z 2 - X 2 * Z 1) - X 0 * (y 1 * Z 2 - y 2 * Z 1) +
    Z 0 * (y 1 * X 2 - y 2 * X 1)) * h

/-- The cyclic exchange of the axes preserves the determinant. -/
theorem tripleDet_cycle (y X Z : R3) :
    tripleDet (signedPerm (finRotate 3) 1 y) (signedPerm (finRotate 3) 1 X)
      (signedPerm (finRotate 3) 1 Z) = tripleDet y X Z := by
  simp only [tripleDet, signedPerm_apply, Pi.one_apply, Units.val_one, Int.cast_one, one_mul,
    show finRotate 3 (0 : Fin 3) = 1 by decide, show finRotate 3 (1 : Fin 3) = 2 by decide,
    show finRotate 3 (2 : Fin 3) = 0 by decide]
  ring

end Manifold3.KKT

end
