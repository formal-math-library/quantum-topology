/-
Rotations of a coordinate plane as loops of matrices of positive determinant.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.LinearAlgebra.PlaneRotation
import Canon.FundamentalGroup.FreeLoop
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rotation loops of matrices

For two distinct indices `i`, `j` the rotations of the coordinate plane of `i` and `j` form a
closed curve in the set of the real square matrices of positive determinant, through the
identity matrix.

## Main definitions

* `Matrix.planeRotation i j z`: the matrix of the action of the complex number `z` on the
  coordinate plane of `i` and `j`.
* `Matrix.rotationLoop i j h`: the closed curve of the rotations, for `i ≠ j`.
* `Matrix.rotationClass i j h`: its class in the fundamental group at the identity matrix.
-/

open Matrix

namespace Matrix

section Rotation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the action of the complex number `z` on the coordinate plane of the indices
`i` and `j`: for `z` on the unit circle, the rotation of that plane from the `i`-th towards the
`j`-th coordinate vector. -/
noncomputable def planeRotation (i j : n) (z : ℂ) : Matrix n n ℝ :=
  LinearMap.toMatrix' (PlaneRotation.coord i j z)

/-- The entries of the matrix of a rotation of a coordinate plane. -/
theorem planeRotation_apply (i j : n) (z : ℂ) (a b : n) :
    planeRotation i j z a b =
      if a = i then z.re * (if i = b then 1 else 0) - z.im * (if j = b then 1 else 0)
      else if a = j then z.im * (if i = b then 1 else 0) + z.re * (if j = b then 1 else 0)
      else if a = b then 1 else 0 := by
  rw [planeRotation, LinearMap.toMatrix'_apply, PlaneRotation.coord_apply]
  simp only [Pi.single_apply]

/-- The matrices of two complex numbers multiply to the matrix of their product. -/
theorem planeRotation_mul {i j : n} (h : i ≠ j) (z w : ℂ) :
    planeRotation i j z * planeRotation i j w = planeRotation i j (z * w) := by
  rw [planeRotation, planeRotation, ← LinearMap.toMatrix'_comp, PlaneRotation.coord_comp h]
  rfl

/-- The complex number `1` gives the identity matrix. -/
theorem planeRotation_one (i j : n) : planeRotation i j 1 = 1 := by
  rw [planeRotation, PlaneRotation.coord_one, LinearMap.toMatrix'_id]

/-- A rotation of a coordinate plane has positive determinant: it is the square of the matrix
of a square root. -/
theorem det_planeRotation_pos {i j : n} (h : i ≠ j) (z : Circle) :
    0 < (planeRotation i j (z : ℂ)).det := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (z : ℂ)
  have h1 : planeRotation i j (z : ℂ) = planeRotation i j u * planeRotation i j u := by
    rw [planeRotation_mul h, ← hu]
  have h2 : (planeRotation i j (z : ℂ)).det ≠ 0 := by
    have h3 : planeRotation i j (z : ℂ) * planeRotation i j ((z⁻¹ : Circle) : ℂ) = 1 := by
      rw [planeRotation_mul h, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
        planeRotation_one]
    intro h0
    have h4 := congrArg Matrix.det h3
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h4
    exact zero_ne_one h4
  rw [h1, Matrix.det_mul] at h2 ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm h2)

/-- The rotation matrix depends continuously on the point of the circle. -/
theorem continuous_planeRotation (i j : n) :
    Continuous fun z : Circle => planeRotation i j (z : ℂ) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [planeRotation_apply]
  have h1 : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h2 : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  split_ifs <;> fun_prop

/-- The loop of the rotations of the coordinate plane of `i` and `j` in the matrices of positive
determinant. -/
noncomputable def rotationLoop (i j : n) (h : i ≠ j) : C(Circle, ↥(DetPos n)) :=
  ⟨fun z => ⟨planeRotation i j (z : ℂ), det_planeRotation_pos h z⟩,
    (continuous_planeRotation i j).subtype_mk _⟩

/-- The identity matrix has positive determinant. -/
theorem one_mem_detPos : (1 : Matrix n n ℝ) ∈ DetPos n := by
  change 0 < (1 : Matrix n n ℝ).det
  rw [Matrix.det_one]
  exact one_pos

/-- The identity matrix, as a matrix of positive determinant. -/
instance DetPos.instOne : One ↥(DetPos n) := ⟨⟨1, one_mem_detPos⟩⟩

/-- The underlying matrix of `1` is the identity matrix. -/
theorem DetPos.coe_one : ((1 : ↥(DetPos n)) : Matrix n n ℝ) = 1 := rfl

/-- The loop of rotations passes through the identity matrix. -/
theorem rotationLoop_one (i j : n) (h : i ≠ j) : rotationLoop i j h 1 = 1 :=
  Subtype.ext (by
    change planeRotation i j ((1 : Circle) : ℂ) = 1
    rw [Circle.coe_one, planeRotation_one])

/-- The class of the rotation loop in the fundamental group at the identity matrix. -/
noncomputable def rotationClass (i j : n) (h : i ≠ j) : FundamentalGroup ↥(DetPos n) 1 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((FundamentalGroup.circleLoop (rotationLoop i j h)).cast (rotationLoop_one i j h).symm
      (rotationLoop_one i j h).symm))

end Rotation

end Matrix
