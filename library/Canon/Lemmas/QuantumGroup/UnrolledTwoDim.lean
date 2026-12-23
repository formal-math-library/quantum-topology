/-
The two-dimensional representation of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The two-dimensional representation of `U_q^H sl(2)`

For a field `k` and a unit `q` with `q ^ 2 ≠ 1` the matrices

`E ↦ !![0, 1; 0, 0]`, `F ↦ !![0, 0; 1, 0]`, `K ↦ !![q, 0; 0, q⁻¹]`, `K⁻¹ ↦ !![q⁻¹, 0; 0, q]`,
`H ↦ !![1, 0; 0, -1]`

satisfy the defining relations of `QuantumGroup.UnrolledSl2 k q`. This gives an algebra map to
the two by two matrices (`UnrolledSl2.twoDimMat`) and a representation on `Fin 2 → k`
(`UnrolledSl2.twoDimRep`), in which one reads off that `E` and `F` are not zero, that `K` is
not `1` and that `E` and `F` do not commute.
-/

namespace QuantumGroup

namespace UnrolledSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- If `q ^ 2 ≠ 1` then `q - q⁻¹ ≠ 0`. -/
theorem sub_inv_ne_zero (hq : (q : k) ^ 2 ≠ 1) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h0
  apply hq
  have h : (q : k) = (q : k)⁻¹ := sub_eq_zero.mp h0
  rw [pow_two]
  nth_rewrite 2 [h]
  exact mul_inv_cancel₀ q.ne_zero

/-- The algebra map from the unrolled quantum group to the two by two matrices with
`E ↦ !![0, 1; 0, 0]`, `F ↦ !![0, 0; 1, 0]`, `K ↦ !![q, 0; 0, q⁻¹]`, `K⁻¹ ↦ !![q⁻¹, 0; 0, q]`,
`H ↦ !![1, 0; 0, -1]`, for `q ^ 2 ≠ 1`. -/
noncomputable def twoDimMat (hq : (q : k) ^ 2 ≠ 1) :
    UnrolledSl2 k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  lift !![0, 1; 0, 0] !![0, 0; 1, 0] !![(q : k), 0; 0, (q : k)⁻¹] !![(q : k)⁻¹, 0; 0, (q : k)]
    !![1, 0; 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
      ring)
    (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
      ring)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, pow_two])
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, pow_two])
    (by
      have h := sub_inv_ne_zero hq
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, Matrix.sub_apply, h]
      have h1 : (q : k)⁻¹ - (q : k) = -((q : k) - (q : k)⁻¹) := by ring
      rw [h1, mul_neg, inv_mul_cancel₀ h])

section

variable (hq : (q : k) ^ 2 ≠ 1)

/-- In the two-dimensional representation `E` is `!![0, 1; 0, 0]`. -/
@[simp] theorem twoDimMat_E : twoDimMat hq E = !![0, 1; 0, 0] := lift_E ..

/-- In the two-dimensional representation `F` is `!![0, 0; 1, 0]`. -/
@[simp] theorem twoDimMat_F : twoDimMat hq F = !![0, 0; 1, 0] := lift_F ..

/-- In the two-dimensional representation `K` is `!![q, 0; 0, q⁻¹]`. -/
@[simp] theorem twoDimMat_K : twoDimMat hq K = !![(q : k), 0; 0, (q : k)⁻¹] := lift_K ..

/-- In the two-dimensional representation `K⁻¹` is `!![q⁻¹, 0; 0, q]`. -/
@[simp] theorem twoDimMat_Kinv : twoDimMat hq Kinv = !![(q : k)⁻¹, 0; 0, (q : k)] :=
  lift_Kinv ..

/-- In the two-dimensional representation `H` is `!![1, 0; 0, -1]`. -/
@[simp] theorem twoDimMat_H : twoDimMat hq H = !![1, 0; 0, -1] := lift_H ..

/-- The two-dimensional representation of the unrolled quantum group on `Fin 2 → k`, for
`q ^ 2 ≠ 1`: the matrices of `twoDimMat` acting on column vectors. -/
noncomputable def twoDimRep : UnrolledSl2 k q →ₐ[k] Module.End k (Fin 2 → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toAlgHom.comp (twoDimMat hq)

/-- The two-dimensional representation acts by the matrices of `twoDimMat`. -/
theorem twoDimRep_apply (x : UnrolledSl2 k q) (v : Fin 2 → k) :
    twoDimRep hq x v = (twoDimMat hq x).mulVec v := rfl

/-- `E` acts on column vectors by `(x, y) ↦ (y, 0)`. -/
theorem twoDimRep_E_apply (v : Fin 2 → k) : twoDimRep hq E v = ![v 1, 0] := by
  rw [twoDimRep_apply, twoDimMat_E]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `F` acts on column vectors by `(x, y) ↦ (0, x)`. -/
theorem twoDimRep_F_apply (v : Fin 2 → k) : twoDimRep hq F v = ![0, v 0] := by
  rw [twoDimRep_apply, twoDimMat_F]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `K` acts on column vectors by `(x, y) ↦ (q x, q⁻¹ y)`. -/
theorem twoDimRep_K_apply (v : Fin 2 → k) :
    twoDimRep hq K v = ![(q : k) * v 0, (q : k)⁻¹ * v 1] := by
  rw [twoDimRep_apply, twoDimMat_K]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `K⁻¹` acts on column vectors by `(x, y) ↦ (q⁻¹ x, q y)`. -/
theorem twoDimRep_Kinv_apply (v : Fin 2 → k) :
    twoDimRep hq Kinv v = ![(q : k)⁻¹ * v 0, (q : k) * v 1] := by
  rw [twoDimRep_apply, twoDimMat_Kinv]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

include hq

/-- For `q ^ 2 ≠ 1` the generator `E` is not zero. -/
theorem E_ne_zero : (E : UnrolledSl2 k q) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg (twoDimMat hq) h) 0) 1
  simp at h1

/-- For `q ^ 2 ≠ 1` the generator `F` is not zero. -/
theorem F_ne_zero : (F : UnrolledSl2 k q) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg (twoDimMat hq) h) 1) 0
  simp at h1

/-- For `q ^ 2 ≠ 1` the generator `K` is not `1`. -/
theorem K_ne_one : (K : UnrolledSl2 k q) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun (congrArg (twoDimMat hq) h) 0) 0
  simp only [twoDimMat_K, map_one, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h1
  exact hq (by rw [h1, one_pow])

/-- For `q ^ 2 ≠ 1` the generators `E` and `F` do not commute. -/
theorem E_mul_F_ne : (E * F : UnrolledSl2 k q) ≠ F * E := by
  intro h
  have h1 := congrFun (congrFun (congrArg (twoDimMat hq) h) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

end

end UnrolledSl2

end QuantumGroup
