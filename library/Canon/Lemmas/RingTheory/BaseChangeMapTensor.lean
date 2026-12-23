import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products of base changed modules

Base change may be cancelled in a tensor product, and over a pushout of rings the tensor product
of two base changed modules is the tensor product of the modules over the base.

## Main results

* `RingHom.IsBaseChangeMap.bijective_of_tensor`: `M ⊗[R] N ≃ (S ⊗[R] M) ⊗[S] N`.
* `CommRingCat.bijective_tensor_of_isPushout`: `M ⊗[R] N ≃ (B ⊗[A] M) ⊗[B] (B ⊗[C] N)` for a
  pushout `B` of `A ← R → C`.
-/

universe u

open TensorProduct CategoryTheory

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
  {M M' N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
  [AddCommGroup N] [Module R N] [Module S N] {u : M →+ M'}

/-- Tensoring a base change of `M` over the new ring is tensoring `M` over the old one. -/
theorem bijective_of_tensor (hu : φ.IsBaseChangeMap u)
    (hN : ∀ (r : R) (n : N), r • n = φ r • n) (w : M ⊗[R] N →+ M' ⊗[S] N)
    (hw : ∀ m n, w (m ⊗ₜ n) = u m ⊗ₜ n) : Function.Bijective w := by
  let := φ.toAlgebra
  let : Module R M' := Module.compHom M' φ
  have : IsScalarTower R S M' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S N := .of_algebraMap_smul fun r n ↦ (hN r n).symm
  let ul : M →ₗ[R] M' := { u with map_smul' := hu.map_smul }
  have hb : IsBaseChange S ul := hu.isBaseChange (φ := φ) rfl ul fun _ ↦ rfl
  let e : M' ⊗[S] N ≃+ M ⊗[R] N :=
    (((TensorProduct.comm S M' N).trans
      (TensorProduct.congr (LinearEquiv.refl S N) hb.equiv.symm)).toAddEquiv.trans
      (AlgebraTensorModule.cancelBaseChange R S S N M).toAddEquiv).trans
      (TensorProduct.comm R N M).toAddEquiv
  have he : ∀ x, e (w x) = x := fun x ↦ by
    induction x with
    | zero => simp
    | tmul m n =>
      have : hb.equiv.symm (u m) = 1 ⊗ₜ m := hb.equiv_symm_apply m
      simp [e, hw, this]
    | add x y hx hy => simp [hx, hy]
  have h : (e : M' ⊗[S] N → M ⊗[R] N) ∘ w = _root_.id := funext he
  exact (e.bijective.of_comp_iff' w).1 (h ▸ Function.bijective_id)

end RingHom.IsBaseChangeMap

namespace CommRingCat

/-- Over a pushout of rings the tensor product of base changes from the two factors is the tensor
product over the base. -/
theorem bijective_tensor_of_isPushout {R A C B : CommRingCat.{u}} {φ : R ⟶ A} {θ : R ⟶ C}
    {ι : A ⟶ B} {ψ : C ⟶ B} (h : IsPushout φ θ ι ψ) {M N M' N' : Type u} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Module A M] [Module C N] [Module B M']
    [Module B N'] [Module R M] [Module R N] (hM : ∀ (r : R) (m : M), r • m = φ r • m)
    (hN : ∀ (r : R) (n : N), r • n = θ r • n) {u : M →+ M'} {v : N →+ N'}
    (hu : ι.hom.IsBaseChangeMap u) (hv : ψ.hom.IsBaseChangeMap v)
    (w : M ⊗[R] N →+ M' ⊗[B] N') (hw : ∀ m n, w (m ⊗ₜ n) = u m ⊗ₜ v n) :
    Function.Bijective w := by
  let : Module C M' := Module.compHom M' ψ.hom
  have hu' : θ.hom.IsBaseChangeMap u := by
    obtain ⟨h₁, h₂⟩ := isBaseChangeMap_comp_of_isPushout h.flip hu
    exact ⟨fun r m ↦ (congrArg u (hM r m)).trans (h₁ r m),
      fun P _ _ f hf ↦ h₂ P f fun r m ↦ (congrArg f (hM r m).symm).trans (hf r m)⟩
  let w₁ : M ⊗[R] N →+ M' ⊗[C] N :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun n ↦ u m ⊗ₜ n) (TensorProduct.tmul_add _))
        fun a b ↦ by ext n; simp [add_tmul])
      fun r m n ↦ by simp [hu'.map_smul, hN, smul_tmul]
  have h₁ : Function.Bijective w₁ := hu'.bijective_of_tensor hN w₁ fun _ _ ↦ rfl
  let w₂ : N ⊗[C] M' →+ N' ⊗[B] M' :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun n ↦ AddMonoidHom.mk' (fun m ↦ v n ⊗ₜ m) (TensorProduct.tmul_add _))
        fun a b ↦ by ext m; simp [add_tmul])
      fun c n m ↦ by
        simp only [AddMonoidHom.mk'_apply]
        rw [hv.map_smul]
        exact TensorProduct.smul_tmul _ _ _
  have h₂ : Function.Bijective w₂ := hv.bijective_of_tensor (fun _ _ ↦ rfl) w₂ fun _ _ ↦ rfl
  have key : ∀ x, w x = TensorProduct.comm B N' M' (w₂ (TensorProduct.comm C M' N (w₁ x))) :=
    fun x ↦ by
      induction x with
      | zero => simp
      | tmul m n => simp [w₁, w₂, hw]
      | add x y hx hy => simp [hx, hy]
  rw [funext key]
  exact (TensorProduct.comm B N' M').bijective.comp
    (h₂.comp ((TensorProduct.comm C M' N).bijective.comp h₁))

end CommRingCat
