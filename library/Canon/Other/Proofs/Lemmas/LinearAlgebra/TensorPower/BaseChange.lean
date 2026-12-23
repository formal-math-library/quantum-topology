import Canon.Other.Proofs.Lemmas.LinearAlgebra.MultilinearBaseChange
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of tensor powers

The base change of a tensor power of a module is the tensor power of its base change, and carries
the insertion at two places to that of the base changes.

## Main definitions

* `Canon.baseChangeTensorPower`: the isomorphism.
-/

open scoped TensorProduct
open Function TensorProduct.AlgebraTensorModule

noncomputable section

namespace Canon

universe u

variable {R : Type u} [CommRing R] (T : Type u) [CommRing T] [Algebra R T] (M : Type u)
  [AddCommGroup M] [Module R M] (n : ℕ)

/-- The base change of a tensor power into the tensor power of the base change. -/
def baseChangeTensorPowerHom : T ⊗[R] (⨂[R] _ : Fin n, M) →ₗ[T] ⨂[T] _ : Fin n, T ⊗[R] M :=
  LinearMap.liftBaseChange T (PiTensorProduct.lift
    (((PiTensorProduct.tprod T : MultilinearMap T (fun _ : Fin n => T ⊗[R] M) _).restrictScalars
      R).compLinearMap fun _ => TensorProduct.mk R T M 1))

/-- The value on an extended pure tensor. -/
theorem baseChangeTensorPowerHom_tprod (v : Fin n → M) :
    baseChangeTensorPowerHom T M n (1 ⊗ₜ PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod T fun a => (1 : T) ⊗ₜ[R] v a := by
  simp [baseChangeTensorPowerHom]

/-- The comparison is bijective. -/
theorem baseChangeTensorPowerHom_bijective :
    Bijective (baseChangeTensorPowerHom (R := R) T M n) := by
  obtain ⟨F, hF⟩ := exists_multilinearMap_baseChange (K := T)
    (fun _ : Fin n => TensorProduct.isBaseChange R M T)
    ((TensorProduct.mk R T (⨂[R] _ : Fin n, M) 1).compMultilinearMap (PiTensorProduct.tprod R))
  have h₁ : PiTensorProduct.lift F ∘ₗ baseChangeTensorPowerHom T M n = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simpa [baseChangeTensorPowerHom_tprod] using hF v
  have h₂ : baseChangeTensorPowerHom T M n ∘ₗ PiTensorProduct.lift F = LinearMap.id := by
    refine PiTensorProduct.ext ?_
    refine multilinearMap_ext_baseChange (R := R) (K := T) (P := ⨂[T] _ : Fin n, T ⊗[R] M)
      (M := fun _ : Fin n => M)
      (N := fun _ : Fin n => T ⊗[R] M) (fun _ => TensorProduct.isBaseChange R M T) fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.lift.tprod, LinearMap.id_apply]
    rw [hF v]
    exact baseChangeTensorPowerHom_tprod T M n v
  exact ⟨HasLeftInverse.injective ⟨_, LinearMap.congr_fun h₁⟩,
    HasRightInverse.surjective ⟨_, LinearMap.congr_fun h₂⟩⟩

/-- The base change of a tensor power is the tensor power of the base change. -/
def baseChangeTensorPower : T ⊗[R] (⨂[R] _ : Fin n, M) ≃ₗ[T] ⨂[T] _ : Fin n, T ⊗[R] M :=
  LinearEquiv.ofBijective _ (baseChangeTensorPowerHom_bijective T M n)

/-- The value on an extended pure tensor. -/
theorem baseChangeTensorPower_tprod (v : Fin n → M) :
    baseChangeTensorPower T M n (1 ⊗ₜ PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod T fun a => (1 : T) ⊗ₜ[R] v a :=
  baseChangeTensorPowerHom_tprod T M n v

/-- The comparison carries the extended insertion at two places to the insertion. -/
theorem baseChangeTensorPower_insertPair {p p' : Fin n} (h : p ≠ p') (v : Fin n → M)
    (z : T ⊗[R] (M ⊗[R] M)) :
    baseChangeTensorPower T M n ((insertPair (k := R) h v).baseChange T z) =
      insertPair h (fun a => (1 : T) ⊗ₜ[R] v a) (distribBaseChange R T M M z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c w =>
    induction w with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b =>
      rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
        map_smul, LinearMap.baseChange_tmul, insertPair_tmul, baseChangeTensorPower_tprod,
        distribBaseChange_tmul, insertPair_tmul]
      refine congrArg (c • PiTensorProduct.tprod T ·) (funext fun d => ?_)
      simp only [update_apply, apply_ite (fun x : M => (1 : T) ⊗ₜ[R] x)]

end Canon

end
