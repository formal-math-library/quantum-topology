import Canon.Lemmas.Manifold.GeneralLinearTwoTwist
import Canon.Lemmas.Manifold.UnitsUnipotentCurve
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis

/-!
# The dressing vector fields of `GL₂(ℝ)` for the standard twist

The group `GL₂(ℝ)` is the group of units of the algebra of real `2 × 2` matrices, normed by the
operator norm for the supremum norm. Write `E_ij` for the matrix units, with indices `0` and `1`.
With `c = ½ Σ E_ij ⊗ E_ji` and the classical twist `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` the sum
`r = c + t = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁` is the standard r-matrix, for which
`(ξ ⊗ id)(r)` is upper and `(id ⊗ ξ)(r)` is lower triangular.

* `LieGroup.dressingVectorField_gl2`: the dressing vector fields of `c` and `t` are the vector
  fields of `c + t`.
* `LieGroup.gl2_apply_one_one_pos`: along an integral curve of a dressing vector field the lower
  right entry keeps its sign.
* `LieGroup.isMIntegralCurveOn_upper_mul_gl2`, `LieGroup.isMIntegralCurveOn_mul_lower_gl2`:
  multiplication by upper unipotent matrices on the left and by lower unipotent matrices on the
  right moves along integral curves of dressing vector fields.
-/

open scoped Manifold TensorProduct

namespace LieGroup

open Matrix

/-- The matrix `x E₀₁` has square zero. -/
theorem single_zero_one_mul_self (x : ℝ) :
    (single 0 1 x : Matrix (Fin 2) (Fin 2) ℝ) * single 0 1 x = 0 := by
  simp

/-- The matrix `y E₁₀` has square zero. -/
theorem single_one_zero_mul_self (y : ℝ) :
    (single 1 0 y : Matrix (Fin 2) (Fin 2) ℝ) * single 1 0 y = 0 := by
  simp

section Normed

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 1100] UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace

/-- The dressing vector fields of `GL₂(ℝ)` for `c` and the standard twist `t` are the vector
fields of the standard r-matrix `c + t`. -/
theorem dressingVectorField_gl2 (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) gl2Casimir gl2Twist isClassicalTwist_gl2 ξ =
    rMatrixVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (gl2Casimir + gl2Twist) ξ := by
  show rMatrixVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (gl2Twist + gl2Casimir) ξ = _
  rw [add_comm]

/-- The lower right entry of the dressing vector field of `ξ` for the standard r-matrix of
`GL₂(ℝ)` at `g` is `ξ(E₁₁)` times the lower right entry of `g`. -/
theorem rMatrixVectorField_gl2_apply_one_one (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    (rMatrixVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (gl2Casimir + gl2Twist) ξ g :
        Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      ξ (single 1 1 1) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rw [rMatrixVectorField_units, lid_rTensor_gl2Casimir_add_gl2Twist,
    rid_lTensor_gl2Casimir_add_gl2Twist]
  simp [Matrix.mul_apply, Matrix.single_apply]
  ring

/-- Along an integral curve on `[0, T]` of a dressing vector field for the standard r-matrix of
`GL₂(ℝ)` the lower right entry stays positive. -/
theorem gl2_apply_one_one_pos (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    {γ : ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ˣ} {T : ℝ} (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) gl2Casimir gl2Twist isClassicalTwist_gl2 ξ)
      (Set.Icc 0 T))
    (h0 : 0 < ((γ 0 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :
    0 < ((γ T : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rw [dressingVectorField_gl2] at hγ
  have h := Units.apply_eq_exp_mul_of_isMIntegralCurveOn hT hγ
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (1 : Fin 2)))
    (ξ (single 1 1 1)) (fun s _ => rMatrixVectorField_gl2_apply_one_one ξ (γ s))
  have h' : ((γ T : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      Real.exp (ξ (single 1 1 1) * T) *
        ((γ 0 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := h
  rw [h']
  exact mul_pos (Real.exp_pos _) h0

/-- For the standard r-matrix of `GL₂(ℝ)` the curve `s ↦ (1 + s x E₀₁) g` is an integral curve of
the dressing vector field of the linear form `x` times the entry in place `(1, 0)`. -/
theorem isMIntegralCurveOn_upper_mul_gl2 (x : ℝ) (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (s : Set ℝ) :
    IsMIntegralCurveOn
      (fun u : ℝ => Units.unipotent (single 0 1 x) (single_zero_one_mul_self x) u * g)
      (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
        (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) gl2Casimir gl2Twist isClassicalTwist_gl2
        (x • Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2))) s := by
  rw [dressingVectorField_gl2]
  exact isMIntegralCurveOn_unipotent_mul _ _ _ _
    (by rw [lid_rTensor_gl2Casimir_add_gl2Twist]; simp [Matrix.smul_single])
    (by rw [rid_lTensor_gl2Casimir_add_gl2Twist]; simp) g s

/-- For the standard r-matrix of `GL₂(ℝ)` the curve `s ↦ g (1 + s y E₁₀)` is an integral curve of
the dressing vector field of the linear form `y` times the entry in place `(0, 1)`. -/
theorem isMIntegralCurveOn_mul_lower_gl2 (y : ℝ) (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (s : Set ℝ) :
    IsMIntegralCurveOn
      (fun u : ℝ => g * Units.unipotent (single 1 0 y) (single_one_zero_mul_self y) u)
      (dressingVectorField (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
        (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) gl2Casimir gl2Twist isClassicalTwist_gl2
        (y • Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (1 : Fin 2))) s := by
  rw [dressingVectorField_gl2]
  exact isMIntegralCurveOn_mul_unipotent _ _ _ _
    (by rw [lid_rTensor_gl2Casimir_add_gl2Twist]; simp)
    (by rw [rid_lTensor_gl2Casimir_add_gl2Twist]; simp [Matrix.smul_single])
    g s

/-- The product of the upper unipotent matrix with entry `x` and the lower unipotent matrix with
entry `y`. -/
theorem val_unipotent_upper_mul_lower (x y : ℝ) :
    ((Units.unipotent (single 0 1 x) (single_zero_one_mul_self x) 1 *
      Units.unipotent (single 1 0 y) (single_one_zero_mul_self y) 1 :
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1 + x * y, x; y, 1] := by
  show (1 + (1 : ℝ) • single 0 1 x) * (1 + (1 : ℝ) • single 1 0 y) = !![1 + x * y, x; y, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply]

end Normed

end LieGroup
