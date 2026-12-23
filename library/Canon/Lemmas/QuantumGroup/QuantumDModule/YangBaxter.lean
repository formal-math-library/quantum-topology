/-
The Yang–Baxter equation of the braiding of a ribbon completion.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix
import Canon.Lemmas.QuantumGroup.EllipticTowerSites

/-!
# The Yang–Baxter equation

The braiding `c = τ ∘ R` of a module with itself satisfies the braid equation on three factors
(`braiding_yangBaxter`), from the hexagon identity and the naturality of `R`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  (V : FDRep k U)

/-- The cyclic exchange `(a ⊗ b) ⊗ c ↦ (c ⊗ a) ⊗ b`. -/
noncomputable def cycleThree : Module.End k ((V.V ⊗[k] V.V) ⊗[k] V.V) :=
  (TensorProduct.comm k (V.V ⊗[k] V.V) V.V ≪≫ₗ (TensorProduct.assoc k V.V V.V V.V).symm :
    (V.V ⊗[k] V.V) ⊗[k] V.V ≃ₗ[k] (V.V ⊗[k] V.V) ⊗[k] V.V).toLinearMap

/-- The cycle of three factors moves the last to the front. -/
private theorem cycleThree_tmul (a b c : V.V) :
    cycleThree V ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (c ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

/-- The cycle turns an operator on the first two factors into the shifted one. -/
private theorem cycleThree_mul_rTensor (X : Module.End k (V.V ⊗[k] V.V)) :
    cycleThree V * LinearMap.rTensor V.V X = EllipticTower.shiftPair X * cycleThree V := by
  refine TensorProduct.ext' fun p c => ?_
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [EllipticTower.shiftPair, cycleThree_tmul, LinearEquiv.conjAlgEquiv_apply_apply]
    induction X (a ⊗ₜ[k] b) using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' => simp [cycleThree_tmul]
    | add p q hp hq => simp only [map_add, add_tmul, tmul_add, hp, hq]
  | add p q hp hq => simp only [map_add, add_tmul, hp, hq]

/-- Two braidings on neighbouring pairs compose to the cycle after `R₁₃ R₂₃`. -/
private theorem rTensor_mul_shiftPair (R : Module.End k (V.V ⊗[k] V.V)) :
    LinearMap.rTensor V.V ((TensorProduct.comm k V.V V.V).toLinearMap * R) *
      EllipticTower.shiftPair ((TensorProduct.comm k V.V V.V).toLinearMap * R) =
      cycleThree V * ((TensorProduct.rightComm k V.V V.V V.V).conj (R.rTensor V.V) *
        (TensorProduct.assoc k V.V V.V V.V).symm.conj (R.lTensor V.V)) := by
  have h : LinearMap.rTensor V.V ((TensorProduct.comm k V.V V.V).toLinearMap * R) *
      EllipticTower.shiftPair (TensorProduct.comm k V.V V.V).toLinearMap =
        cycleThree V * (TensorProduct.rightComm k V.V V.V V.V).conj (R.rTensor V.V) := by
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [EllipticTower.shiftPair, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    induction R (a ⊗ₜ[k] c) using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [cycleThree_tmul]
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  rw [← mul_assoc, ← h, mul_assoc]
  refine congrArg (_ * ·) ?_
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp [EllipticTower.shiftPair, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]

/-- **The Yang–Baxter equation** for the braiding of a module with itself. -/
theorem braiding_yangBaxter (hV : 𝓡.category V) :
    LinearMap.rTensor V.V (𝓡.braiding V V hV hV) *
        EllipticTower.shiftPair (𝓡.braiding V V hV hV) *
        LinearMap.rTensor V.V (𝓡.braiding V V hV hV) =
      EllipticTower.shiftPair (𝓡.braiding V V hV hV) *
        LinearMap.rTensor V.V (𝓡.braiding V V hV hV) *
        EllipticTower.shiftPair (𝓡.braiding V V hV hV) := by
  have hP := 𝓡.tensor_mem V V hV hV
  set C := LinearMap.rTensor V.V (𝓡.braiding V V hV hV) with hC
  set R := (𝓡.rMatrix (V.tensor V) V hP hV : Module.End k ((V.V ⊗[k] V.V) ⊗[k] V.V)) with hR
  have h₁ : C * EllipticTower.shiftPair (𝓡.braiding V V hV hV) = cycleThree V * R :=
    (rTensor_mul_shiftPair V _).trans
      (congrArg (cycleThree V * ·) (𝓡.rMatrix_tensor_left V V V hV hV hV).symm)
  have h₂ : R * C = C * R :=
    (𝓡.rMatrix_natural_left (V.tensor V) V hP hV hP (𝓡.isRepHom_braidingEquiv V V hV hV)).symm
  calc C * EllipticTower.shiftPair (𝓡.braiding V V hV hV) * C = cycleThree V * (C * R) := by
        rw [h₁, mul_assoc, h₂]
    _ = EllipticTower.shiftPair (𝓡.braiding V V hV hV) *
          (C * EllipticTower.shiftPair (𝓡.braiding V V hV hV)) := by
        rw [h₁, ← mul_assoc, hC, cycleThree_mul_rTensor, mul_assoc]
    _ = _ := by rw [mul_assoc]

end Hopf.RibbonCompletion
