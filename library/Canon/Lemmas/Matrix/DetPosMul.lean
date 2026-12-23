/-
The monoid of the real square matrices of positive determinant.
-/
import Canon.Lemmas.Matrix.DetPosRotation

/-!
# Products of matrices of positive determinant

The real square matrices of positive determinant are closed under multiplication.  This file
records the monoid structure on the subtype `↥(Matrix.DetPos n)` and the continuity of its
multiplication.

## Main definitions and results

* `Matrix.mul_mem_detPos`: the product of two matrices of positive determinant has positive
  determinant.
* `Matrix.DetPos.instMonoid`: the monoid of the matrices of positive determinant.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The product of two matrices of positive determinant has positive determinant. -/
theorem mul_mem_detPos {A B : Matrix n n ℝ} (hA : A ∈ DetPos n) (hB : B ∈ DetPos n) :
    A * B ∈ DetPos n := by
  change 0 < (A * B).det
  rw [det_mul]
  exact mul_pos hA hB

/-- The matrices of positive determinant form a monoid under the product of matrices. -/
instance DetPos.instMonoid : Monoid ↥(DetPos n) where
  mul A B := ⟨A.1 * B.1, mul_mem_detPos A.2 B.2⟩
  mul_assoc A B C := Subtype.ext (mul_assoc A.1 B.1 C.1)
  one := 1
  one_mul A := Subtype.ext (one_mul A.1)
  mul_one A := Subtype.ext (mul_one A.1)

/-- The underlying matrix of a product is the product of the underlying matrices. -/
@[simp]
theorem DetPos.coe_mul (A B : ↥(DetPos n)) :
    ((A * B : ↥(DetPos n)) : Matrix n n ℝ) = (A : Matrix n n ℝ) * (B : Matrix n n ℝ) :=
  rfl

/-- The product of matrices of positive determinant is continuous. -/
instance DetPos.instContinuousMul : ContinuousMul ↥(DetPos n) :=
  ⟨Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)) _⟩

end Matrix
