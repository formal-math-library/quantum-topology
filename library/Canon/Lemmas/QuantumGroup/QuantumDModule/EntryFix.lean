/-
The vectors fixed by a matrix of operators, entry by entry.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix

/-!
# Fixed vectors by entries

A matrix of operators on `Z` fixes `w ⊗ z` for all `w` when each entry acts on `z` as the entry
of `1` (`endTensorEnd_fix_iff`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k : Type*} [Field k] {W Z : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [AddCommGroup Z] [Module k Z]

/-- An element of `End W ⊗ End Z` on a pure tensor, through its value at the second vector. -/
theorem endTensorEnd_apply_tmul (Y : Module.End k W ⊗[k] Module.End k Z) (w : W) (z : Z) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Y (w ⊗ₜ[k] z) =
      rTensorHomEquivHomRTensor k W W Z ((LinearMap.applyₗ z).lTensor _ Y) w := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [rTensorHomEquivHomRTensor_apply, Module.endTensorEndAlgHom_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- `End W ⊗ End Z → End (W ⊗ Z)` is injective for finite-dimensional `W`. -/
theorem endTensorEnd_injective :
    Function.Injective (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) :
      Module.End k W ⊗[k] Module.End k Z →ₐ[k] Module.End k (W ⊗[k] Z)) := fun Y Y' h =>
  lid_rTensor_ext fun ω => LinearMap.ext fun z => by
    have e : (LinearMap.applyₗ z).lTensor (Module.End k W) Y =
        (LinearMap.applyₗ z).lTensor (Module.End k W) Y' :=
      (rTensorHomEquivHomRTensor k W W Z).injective <| LinearMap.ext fun w => by
        rw [← endTensorEnd_apply_tmul, h, endTensorEnd_apply_tmul]
    have e' := congrArg (fun s => TensorProduct.lid k Z (ω.rTensor Z s)) e
    simpa only [lid_rTensor_lTensor, LinearMap.applyₗ_apply_apply] using e'

/-- The vectors fixed by an element of `End W ⊗ End Z` at every vector of `W`, by entries. -/
theorem endTensorEnd_fix_iff (Y : Module.End k W ⊗[k] Module.End k Z) (z : Z) :
    (∀ w : W, Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Y (w ⊗ₜ[k] z) = w ⊗ₜ[k] z) ↔
      ∀ ω : Module.Dual k (Module.End k W),
        TensorProduct.lid k (Module.End k Z) (ω.rTensor _ Y) z = ω 1 • z := by
  have e : ∀ ω : Module.Dual k (Module.End k W),
      TensorProduct.lid k (Module.End k Z) (ω.rTensor _ Y) z =
        TensorProduct.lid k Z (ω.rTensor Z ((LinearMap.applyₗ z).lTensor _ Y)) := fun ω => by
    rw [lid_rTensor_lTensor]; rfl
  constructor
  · intro h ω
    have h' : (LinearMap.applyₗ z).lTensor (Module.End k W) Y = 1 ⊗ₜ[k] z :=
      (rTensorHomEquivHomRTensor k W W Z).injective <| LinearMap.ext fun w => by
        rw [← endTensorEnd_apply_tmul, h]
        simp [rTensorHomEquivHomRTensor_apply]
    rw [e, h', LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  · intro h w
    have h' : (LinearMap.applyₗ z).lTensor (Module.End k W) Y = 1 ⊗ₜ[k] z :=
      lid_rTensor_ext fun ω => by
        rw [← e, h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rw [endTensorEnd_apply_tmul, h']
    simp [rTensorHomEquivHomRTensor_apply]

end Hopf.RibbonCompletion
