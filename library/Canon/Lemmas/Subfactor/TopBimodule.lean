import Canon.Lemmas.Subfactor.BimodulePowers
import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Subfactor.EvenPartAlgebra

/-!
# The algebra `M` as a bimodule over `M` and a subalgebra

For a subalgebra `N` of a complex algebra `M`, the algebra `M` is an `M`-`N` bimodule
`Subfactor.topLeftBimod N` and an `N`-`M` bimodule `Subfactor.topRightBimod N`. This file
identifies the first with the tensor power with one factor, and the tensor product over `M` of
the second with the first with the `N`-`N` bimodule `M`.

## Main definitions

* `Subfactor.bimodTensor.isoOfPure`: an additive equivalence of bimodules that respects the
  action of the elements `a ⊗ₜ b` is an isomorphism.
* `Subfactor.topLeftBimodIso N`: the `M`-`N` bimodule `M` is the tensor power with one factor.
* `Subfactor.topRightTensorTopLeftIso N`: `M ⊗_M M ≅ M` as `N`-`N` bimodules.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

namespace bimodTensor

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- An additive equivalence between bimodules that respects the action of the elements
`a ⊗ₜ b` is an isomorphism of bimodules. -/
def isoOfPure {X Z : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (g : X ≃+ Z)
    (h : ∀ (a : A) (b : Bᵐᵒᵖ) (x : X), g ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • g x) : X ≅ Z :=
  LinearEquiv.toModuleIso
    { g with
      map_smul' := linear_of_pure g.toAddMonoidHom h }

end bimodTensor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The `M`-`N` bimodule `M` is the tensor power with one factor, as an `M`-`N` bimodule: the
element `x` goes to the class of the tensor `x`. -/
noncomputable def topLeftBimodIso : topLeftBimod N ≅ TensorPowerSucc.bimod N ⊤ N 0 :=
  show algBimod (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N) ≅
    TensorPowerSucc.bimod N ⊤ N 0 from bimodTensor.isoOfPure
    ((algBimod.equiv (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)).symm.trans
      ((Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M).toAddEquiv.trans
        ((TensorPowerSucc.zeroEquiv N).symm.toAddEquiv.trans
          (TensorPowerSucc.bimod.equiv N ⊤ N 0))))
    (fun a b x => by
      obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))
        (topInclusion N)).surjective x
      rw [algBimod.smul_equiv]
      simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
      rw [TensorPowerSucc.bimod.smul_equiv]
      congr 1
      apply (TensorPowerSucc.zeroEquiv N).injective
      have h1 : ((a ⊗ₜ[ℂ] b : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) •
          (TensorPowerSucc.zeroEquiv N).symm ((x : M))) =
          (((a : M) ⊗ₜ[ℂ] op ((unop b : N) : M)) •
            (TensorPowerSucc.zeroEquiv N).symm ((x : M))) := rfl
      have h2 : ∀ y : M, (TensorPowerSucc.zeroEquiv N).symm.toAddEquiv y =
          (TensorPowerSucc.zeroEquiv N).symm y := fun _ => rfl
      have h3 : ∀ y : (⊤ : Subalgebra ℂ M),
          (Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M).toAddEquiv y = (y : M) :=
        fun _ => rfl
      rw [h2, h2, h3, h3, h1, TensorPowerSucc.zeroEquiv_tmul_smul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl)

/-- The tensor product over `M` of the `N`-`M` bimodule `M` with the `M`-`N` bimodule `M` is the
`N`-`N` bimodule `M`: the class of `x ⊗ y` goes to `x * y`. -/
noncomputable def topRightTensorTopLeftIso :
    bimodTensor (topRightBimod N) (topLeftBimod N) ≅ (inclusionBimodule N).toModuleCat :=
  show bimodTensor (algBimod (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)))
      (algBimod (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)) ≅
    (inclusionBimodule N).toModuleCat from
  bimodTensor.restrictRightIso (algBimod (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)))
      (topInclusion N) ≪≫
    bimodTensor.isoOfPure
      ((restrictBimod.equiv (AlgHom.id ℂ ↥N) (topInclusion N)
          (algBimod (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)))).symm.trans
        ((algBimod.equiv (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).symm.trans
          ((Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M).toAddEquiv.trans
            (inclusionBimodule.equiv N))))
      (fun a b x => by
        obtain ⟨x, rfl⟩ := (restrictBimod.equiv (AlgHom.id ℂ ↥N) (topInclusion N)
          (algBimod (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)))).surjective x
        obtain ⟨x, rfl⟩ := (algBimod.equiv (topInclusion N)
          (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))).surjective x
        rw [restrictBimod.smul_equiv]
        rw [algBimod.smul_equiv]
        simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
        rw [inclusionBimodule.smul_equiv]
        rfl)

end Subfactor
