/-
The determinant of three vectors of space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The determinant of three vectors

## Main definition

* `SelfLinkingOrder.det3E a b c`: the determinant of three vectors of Euclidean 3-space.

## Main results

* `SelfLinkingOrder.eq_zero_of_det3E_ne_zero`: three vectors with non-zero determinant are linearly
  independent.
* `SelfLinkingOrder.det3E_combo_ne_zero`: convex combinations of vectors on one side of a plane.
-/

open Set

noncomputable section

namespace SelfLinkingOrder

/-- The determinant of three vectors of Euclidean 3-space. -/
def det3E (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c])

/-- The determinant is linear in the third vector. -/
theorem det3E_combo (a b c c' : EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    det3E a b (x • c + y • c') = x * det3E a b c + y * det3E a b c' := by
  simp only [det3E, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Three vectors with non-zero determinant are linearly independent. -/
theorem eq_zero_of_det3E_ne_zero {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3E a b c ≠ 0)
    {x y z : ℝ} (h0 : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hv : Matrix.vecMul ![x, y, z]
      (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]) = 0 := by
    funext j
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    linarith
  have h2 := Matrix.eq_zero_of_vecMul_eq_zero h hv
  exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1, by simpa using congrFun h2 2⟩

/-- A convex combination of two third vectors whose determinants have the same sign has non-zero
determinant. -/
theorem det3E_combo_ne_zero {a b c c' : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < det3E a b c * det3E a b c') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    det3E a b ((1 - u) • c + u • c') ≠ 0 := by
  rw [det3E_combo]
  intro h0
  have hp : det3E a b c ≠ 0 := fun hp => by simp [hp] at h
  have hp2 : 0 < det3E a b c ^ 2 := by positivity
  have h1 : (1 - u) * det3E a b c ^ 2 + u * (det3E a b c * det3E a b c') = 0 := by
    linear_combination det3E a b c * h0
  have h2 : 0 ≤ (1 - u) * det3E a b c ^ 2 := mul_nonneg (sub_nonneg.2 hu.2) hp2.le
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
    exact hp2.ne' h1
  · have h3 := mul_pos hu0 h
    linarith

end SelfLinkingOrder
