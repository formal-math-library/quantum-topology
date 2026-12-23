/-
The turn matrices of an itinerary against the change of normal form of a developed face.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# The turn matrices and the change of normal form across an edge

Along a closed curve that crosses the edges of an ideal triangulation, the lifted faces of a
developed hyperbolic structure are put in normal form one after the other: the lifted face is
moved onto the standard ideal triangle, with the side through which the curve enters on the
geodesic from `0` to `∞`.  Passing from one face to the next multiplies the normalising matrix
by the Möbius transformation `z ↦ -x / z` (`Teichmuller.shearInversion`), `x` the shear
coordinate of the edge crossed, after a power of the rotation of the standard triangle
(`Teichmuller.standardRotation`).  This file computes these matrices and compares them with the
matrices `Teichmuller.shearMatrix` and `Teichmuller.turnMatrix` of the itinerary.

## Main results

* `Teichmuller.coe_shearInversion`, `Teichmuller.neg_coe_shearInversion`: the entries of the
  transformation `z ↦ -x / z`; its opposite is the diagonal matrix of `x` times a quarter turn.
* `Teichmuller.quarterTurn_mul_coe_standardRotation`,
  `Teichmuller.quarterTurn_mul_coe_standardRotation_sq`: the quarter turn times the rotation of
  the standard triangle, or its square, is a unipotent matrix.
* `Teichmuller.shearMatrix_mul_transpose_turnMatrix`: the diagonal matrix of `x` times the
  transposed turn matrix of a piece is, up to an explicit sign, the change of normal form along
  the piece.
-/

open Matrix
open scoped MatrixGroups

namespace Teichmuller

/-- The entries of the Möbius transformation `z ↦ -x / z` of `Teichmuller.shearInversion`. -/
theorem coe_shearInversion {x : ℝ} (hx : 0 < x) :
    (shearInversion x : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -Real.sqrt x; (Real.sqrt x)⁻¹, 0] := by
  have h1 : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.exp_half, Real.exp_log hx]
  have h2 : Real.exp (-(Real.log x / 2)) = (Real.sqrt x)⁻¹ := by
    rw [Real.exp_neg, h1]
  have h3 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h4 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [shearInversion, shearAffine, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, dil_apply, trans_apply, neg_neg, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardRotation, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  linarith

/-- The opposite of the matrix of `z ↦ -x / z` is the diagonal matrix of `x` followed by a
quarter turn. -/
theorem neg_coe_shearInversion {x : ℝ} (hx : 0 < x) :
    -(shearInversion x : Matrix (Fin 2) (Fin 2) ℝ) = shearMatrix x * !![0, 1; -1, 0] := by
  rw [coe_shearInversion hx, shearMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A quarter turn followed by the rotation of the standard triangle is the upper unipotent
matrix. -/
theorem quarterTurn_mul_coe_standardRotation :
    !![0, 1; -1, 0] * (standardRotation : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardRotation, Matrix.mul_apply, Fin.sum_univ_two]

/-- A quarter turn followed by the square of the rotation of the standard triangle is the lower
unipotent matrix. -/
theorem quarterTurn_mul_coe_standardRotation_sq :
    !![0, 1; -1, 0] * ((standardRotation ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 1, 1] := by
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardRotation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix which changes the normal form along a piece: the transposed turn matrix of a
piece followed by the diagonal matrix of the edge through which the piece leaves is, up to
sign, the Möbius transformation `z ↦ -x / z` after the rotation of the standard triangle that
brings the exit side to the place of the entry side.  The sign is `-1`, except for a piece
which comes back to its entry side with the exit point before the entry point. -/
theorem shearMatrix_mul_transpose_turnMatrix {x : ℝ} (hx : 0 < x) (a b : Fin 3) (first : Prop)
    [Decidable first] :
    shearMatrix x * (turnMatrix a b first)ᵀ =
      ((if b = a ∧ ¬first then shearInversion x * standardRotation ^ ((b - a : Fin 3) : ℕ)
        else -(shearInversion x * standardRotation ^ ((b - a : Fin 3) : ℕ)) : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
  have hq := neg_coe_shearInversion hx
  have h1 := quarterTurn_mul_coe_standardRotation
  have h2 := quarterTurn_mul_coe_standardRotation_sq
  have key : b = a ∨ b = a + 1 ∨ b = a + 2 := by
    revert a b
    decide
  rcases key with rfl | rfl | rfl
  · have e1 : ¬ (b = b + 1) := by revert b; decide
    have e2 : ¬ (b = b + 2) := by revert b; decide
    by_cases hf : first
    · rw [if_neg (fun h => h.2 hf), turnMatrix, if_neg e1, if_neg e2, if_pos hf]
      simp only [sub_self, Fin.val_zero, pow_zero, mul_one, Matrix.SpecialLinearGroup.coe_neg]
      rw [hq]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [if_pos ⟨rfl, hf⟩, turnMatrix, if_neg e1, if_neg e2, if_neg hf]
      simp only [sub_self, Fin.val_zero, pow_zero, mul_one]
      rw [← neg_neg (shearInversion x : Matrix (Fin 2) (Fin 2) ℝ), hq, ← Matrix.mul_neg]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · have e0 : ¬ (a + 1 = a) := by revert a; decide
    have e3 : ((a + 1 - a : Fin 3) : ℕ) = 1 := by revert a; decide
    rw [if_neg (fun h => e0 h.1), turnMatrix, if_pos rfl, e3, pow_one,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.neg_mul, hq,
      Matrix.mul_assoc, h1]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have e0 : ¬ (a + 2 = a) := by revert a; decide
    have e1 : ¬ (a + 2 = a + 1) := by revert a; decide
    have e3 : ((a + 2 - a : Fin 3) : ℕ) = 2 := by revert a; decide
    rw [if_neg (fun h => e0 h.1), turnMatrix, if_neg e1, if_pos rfl, e3,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.neg_mul, hq,
      Matrix.mul_assoc, h2]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Teichmuller
