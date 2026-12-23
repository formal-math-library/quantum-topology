import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The inner product of a frame

For a matrix `U` with independent columns, the coordinates of the orthogonal projection onto
their span and the positive definite matrix which makes the columns orthonormal and agrees with
the standard product on their orthogonal complement.

## Main definitions

* `TangleGeneral.frameLeftInverse U`: the coordinates `(UᵀU)⁻¹Uᵀ`.
* `TangleGeneral.frameMetric U`: the inner product making the columns orthonormal.

## Main results

* `TangleGeneral.posDef_frameMetric`, `TangleGeneral.frameMetric_orthonormal`.
* `TangleGeneral.continuousOn_frameLeftInverse`, `TangleGeneral.continuousOn_frameMetric`.
-/

open Matrix
open scoped Topology

noncomputable section

namespace TangleGeneral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The coordinates of the orthogonal projection onto the span of the columns. -/
def frameLeftInverse (U : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  (Uᵀ * U)⁻¹ * Uᵀ

/-- The inner product for which the columns are orthonormal and which is standard on their
orthogonal complement. -/
def frameMetric (U : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  (frameLeftInverse U)ᵀ * frameLeftInverse U +
    (1 - U * frameLeftInverse U)ᵀ * (1 - U * frameLeftInverse U)

variable {U : Matrix ι κ ℝ}

omit [DecidableEq ι] in
/-- The Gram matrix of independent columns is invertible. -/
theorem isUnit_det_gram (hU : Function.Injective U.mulVec) : IsUnit (Uᵀ * U).det :=
  (isUnit_iff_isUnit_det _).1 <| by
    simpa [conjTranspose_eq_transpose_of_trivial] using (PosDef.conjTranspose_mul_self U hU).isUnit

omit [DecidableEq ι] in
/-- The coordinates are a left inverse. -/
theorem frameLeftInverse_mul (hU : Function.Injective U.mulVec) : frameLeftInverse U * U = 1 := by
  rw [frameLeftInverse, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_gram hU)]

omit [DecidableEq ι] in
/-- The coordinates in a frame of a combination of the columns. -/
theorem frameLeftInverse_mulVec (hU : Function.Injective U.mulVec) (x : κ → ℝ) :
    frameLeftInverse U *ᵥ (U *ᵥ x) = x := by
  rw [mulVec_mulVec, frameLeftInverse_mul hU, one_mulVec]

/-- The columns are orthonormal. -/
theorem frameMetric_orthonormal (hU : Function.Injective U.mulVec) :
    Uᵀ * frameMetric U * U = 1 := by
  have h : (1 - U * frameLeftInverse U) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, frameLeftInverse_mul hU, Matrix.one_mul,
      Matrix.mul_one, sub_self]
  calc Uᵀ * frameMetric U * U
      = (frameLeftInverse U * U)ᵀ * (frameLeftInverse U * U) +
          ((1 - U * frameLeftInverse U) * U)ᵀ * ((1 - U * frameLeftInverse U) * U) := by
        simp only [frameMetric, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
          Matrix.mul_assoc]
    _ = 1 := by rw [h, frameLeftInverse_mul hU]; simp

omit [DecidableEq ι] in
/-- For orthonormal columns the coordinates are the transpose. -/
theorem frameLeftInverse_of_orthonormal (h : Uᵀ * U = 1) : frameLeftInverse U = Uᵀ := by
  rw [frameLeftInverse, h, inv_one, Matrix.one_mul]

/-- For orthonormal columns the inner product is the standard one. -/
theorem frameMetric_of_orthonormal (h : Uᵀ * U = 1) : frameMetric U = 1 := by
  simp only [frameMetric, frameLeftInverse_of_orthonormal h, transpose_sub, transpose_one,
    transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one]
  rw [show U * Uᵀ * (U * Uᵀ) = U * Uᵀ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, Matrix.one_mul]]
  abel

/-- The inner product is positive definite. -/
theorem posDef_frameMetric (U : Matrix ι κ ℝ) : (frameMetric U).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, frameMetric, transpose_add,
      transpose_mul, transpose_transpose]
  · set A := frameLeftInverse U with hA
    set B := 1 - U * frameLeftInverse U with hB
    have he : star x ⬝ᵥ frameMetric U *ᵥ x = A *ᵥ x ⬝ᵥ A *ᵥ x + B *ᵥ x ⬝ᵥ B *ᵥ x := by
      simp only [star_trivial, frameMetric, hA, hB, add_mulVec, dotProduct_add,
        ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h₁ : 0 ≤ A *ᵥ x ⬝ᵥ A *ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h₂ : 0 ≤ B *ᵥ x ⬝ᵥ B *ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [he]
    refine lt_of_le_of_ne (add_nonneg h₁ h₂) fun h ↦ hx ?_
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).1 h.symm
    have hb' := dotProduct_self_eq_zero.1 hb
    rw [hB, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hA, dotProduct_self_eq_zero.1 ha,
      mulVec_zero, sub_zero] at hb'
    exact hb'

omit [DecidableEq ι] in
/-- The coordinates vary continuously with independent columns. -/
theorem continuousOn_frameLeftInverse :
    ContinuousOn (frameLeftInverse : Matrix ι κ ℝ → Matrix κ ι ℝ)
      {U | Function.Injective U.mulVec} := by
  intro U hU
  have hinv : ContinuousAt (fun V : Matrix ι κ ℝ ↦ (Vᵀ * V)⁻¹) U := by
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun V : Matrix ι κ ℝ ↦ Vᵀ * V)
      (continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_gram hU).ne_zero
  exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (hinv.prodMk continuous_id.matrix_transpose.continuousAt)).continuousWithinAt

/-- The inner product varies continuously with independent columns. -/
theorem continuousOn_frameMetric :
    ContinuousOn (frameMetric : Matrix ι κ ℝ → Matrix ι ι ℝ)
      {U | Function.Injective U.mulVec} := by
  have hA := continuousOn_frameLeftInverse (ι := ι) (κ := κ)
  have hUA := (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
    (continuousOn_id.prodMk hA)
  have hB := (continuous_const (y := (1 : Matrix ι ι ℝ))).continuousOn.sub hUA
  have hAA := (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
    ((continuous_id.matrix_transpose.comp_continuousOn hA).prodMk hA)
  have hBB := (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
    ((continuous_id.matrix_transpose.comp_continuousOn hB).prodMk hB)
  exact hAA.add hBB

end TangleGeneral
