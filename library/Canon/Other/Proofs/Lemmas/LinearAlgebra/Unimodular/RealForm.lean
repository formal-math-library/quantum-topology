import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Canon.Other.Proofs.Manifold.IntegralForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Real forms of congruent integer matrices

Congruent integer matrices have equivalent real forms, hence the same indices of inertia.

## Main results

* `Canon.MatrixCongruent.equivalent_realForm`
* `Canon.MatrixCongruent.signature_eq`
-/

noncomputable section

open Matrix

namespace Canon

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
/-- The entrywise cast is multiplicative. -/
theorem map_intCast_mul {R : Type*} [Ring R] {l m : Type*} (L : Matrix l n ℤ)
    (M : Matrix n m ℤ) :
    (L * M).map (Int.cast : ℤ → R) = L.map Int.cast * M.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

namespace MatrixCongruent

variable {A : Matrix n n ℤ} {B : Matrix m m ℤ}

/-- Congruent integer matrices have equivalent real forms. -/
theorem equivalent_realForm (h : MatrixCongruent A B) :
    (IntegralForm.realForm B).Equivalent (IntegralForm.realForm A) := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  have h1 : P.map (Int.cast : ℤ → ℝ) * Q.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul (R := ℝ) P Q, hPQ,
      Matrix.map_one (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one]
  have h2 : Q.map (Int.cast : ℤ → ℝ) * P.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul (R := ℝ) Q P, hQP,
      Matrix.map_one (Int.cast : ℤ → ℝ) Int.cast_zero Int.cast_one]
  refine ⟨⟨Matrix.toLin'OfInv h2 h1, fun z => ?_⟩⟩
  simp only [IntegralForm.realForm, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', LinearEquiv.toFun_eq_coe,
    map_intCast_mul, Matrix.transpose_map]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rfl

/-- Congruent integer matrices have the same signature. -/
theorem signature_eq (h : MatrixCongruent A B) :
    IntegralForm.signature B = IntegralForm.signature A := by
  rw [IntegralForm.signature, IntegralForm.signature, h.equivalent_realForm.sigPos_eq,
    h.equivalent_realForm.sigNeg_eq]

end MatrixCongruent

end Canon

end
