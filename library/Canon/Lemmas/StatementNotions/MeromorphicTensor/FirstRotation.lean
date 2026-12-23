/-
The Drinfeld tensor products and a rotation of the first factor.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.SimultaneousRotation

/-!
# Rotating the first factor of a Drinfeld tensor product

The parameter of a deformed Drinfeld tensor product rotates its first factor:
`V(α) ⊗_ζ W = V ⊗_{αζ} W`.

* `StatementNotions.MeromorphicTensor.isDrinfeldTensor_rotate_left`: the statement.
-/

noncomputable section

open Filter Topology Finset TensorProduct
open scoped ModuleCat Pointwise

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine

universe v

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} (α : ℂˣ) {V : ModuleCat.{v} (QuantumAffine C q)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U]

/-- **Rotating the first factor** of a Drinfeld tensor product changes its parameter:
`V(α) ⊗_ζ W = V ⊗_{αζ} W`. -/
theorem isDrinfeldTensor_rotate_left {ζ : ℂˣ} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : IsDrinfeldTensor C q (α * ζ) e) :
    IsDrinfeldTensor C q ζ
      ((TensorProduct.congr (rotateEquiv α V).symm (LinearEquiv.refl ℂ W)).trans e) := by
  have := he.finiteDimensional.1
  have := he.finiteDimensional.2
  have hα := α.ne_zero
  have hζ := ζ.ne_zero
  have hx : ∀ (s : ℤˣ) (i : I) (k : ℤ) (φ : Module.Dual ℂ ((rotatedModule C q α).obj V))
      (ψ : Module.Dual ℂ W) (v : V) (w : W), dualDistrib ℂ _ _ (φ ⊗ₜ ψ)
        (((TensorProduct.congr (rotateEquiv α V).symm (LinearEquiv.refl ℂ W)).trans e).symm
          (x C q s i k • ((TensorProduct.congr (rotateEquiv α V).symm
            (LinearEquiv.refl ℂ W)).trans e) (rotateEquiv α V v ⊗ₜ w))) =
      dualDistrib ℂ V W ((φ ∘ₗ (rotateEquiv α V).toLinearMap) ⊗ₜ ψ)
        (e.symm (x C q s i k • e (v ⊗ₜ w))) := fun s i k φ ψ v w => by
    have h : ∀ T : V ⊗[ℂ] W, dualDistrib ℂ _ _ (φ ⊗ₜ ψ)
        ((TensorProduct.congr (rotateEquiv α V).symm (LinearEquiv.refl ℂ W)).symm T) =
        dualDistrib ℂ V W ((φ ∘ₗ (rotateEquiv α V).toLinearMap) ⊗ₜ ψ) T := fun T => by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, h, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  refine ⟨⟨Module.Finite.equiv (rotateEquiv α V), he.finiteDimensional.2⟩,
    ⟨cHalf_smul_rotatedModule α he.cHalf_smul_factors.1, he.cHalf_smul_factors.2⟩, ?_,
    he.cHalf_smul, fun s i m v w => ?_, fun i k φ ψ v w => ?_, fun i k φ ψ v w => ?_⟩
  · rw [poleSet_rotatedModule, smul_smul, mul_comm, ← Units.val_mul]
    exact he.disjoint_poleSet
  all_goals obtain ⟨v, rfl⟩ := (rotateEquiv α V).surjective v
  · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      LinearEquiv.refl_apply, he.phi_apply, map_sum, map_smul]
    refine sum_congr rfl fun p _ => ?_
    rw [phiOp_rotatedModule]
    simp [mul_zpow, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  · filter_upwards [he.xPlus_apply i k (φ ∘ₗ (rotateEquiv α V).toLinearMap) ψ v w] with ε hε
    rw [hx, hε]
    refine congrArg₂ (· + ·) ?_ (finsum_mem_congr rfl fun p _ => ?_)
    · rw [x_smul_rotateEquiv, map_smul φ, Units.val_mul, mul_zpow, smul_eq_mul,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      ring
    refine congrArg (fun F => (2 * Real.pi * Complex.I)⁻¹ * circleIntegral F p ε)
      (funext fun z => ?_)
    rw [show z / (ζ : ℂ) = α * (z / ((α * ζ : ℂˣ) : ℂ)) by rw [Units.val_mul]; field_simp,
      psiField_rotatedModule]
    simp
  · filter_upwards [he.xMinus_apply i k (φ ∘ₗ (rotateEquiv α V).toLinearMap) ψ v w] with ε hε
    rw [hx, hε, poles_xModeOp_rotatedModule, ← Set.image_smul,
      finsum_mem_image (smul_right_injective ℂ hα).injOn]
    refine congrArg₂ (· + ·) rfl (finsum_mem_congr rfl fun p _ => ?_)
    rw [smul_eq_mul, ← mul_assoc, mul_comm (ζ : ℂ), ← Units.val_mul]
    refine congrArg (fun F => (2 * Real.pi * Complex.I)⁻¹ * circleIntegral F _ ε)
      (funext fun z => ?_)
    rw [show z / (ζ : ℂ) = α * (z / ((α * ζ : ℂˣ) : ℂ)) by rw [Units.val_mul]; field_simp,
      value_xModeOp_rotatedModule, Units.val_mul, mul_inv]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
    ring

end StatementNotions.MeromorphicTensor

end
