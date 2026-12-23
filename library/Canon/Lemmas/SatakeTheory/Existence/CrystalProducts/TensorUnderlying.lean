import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorAffineSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit

/-!
# Modules underlying tensor products of D-modules

The tensors of sections give a map from the tensor product of the modules of functions that
underlie two D-modules to the module that underlies their tensor product.  It is natural, and an
isomorphism for quasi-coherent D-modules on a smooth scheme.

## Main definitions and results

* `SatakeTheory.tensorUnderlyingHom`: the map.
* `SatakeTheory.tensorUnderlyingHom_naturality`
* `SatakeTheory.isIso_tensorUnderlyingHom`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  TopologicalSpace Opposite TensorProduct AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}

/-- The tensors of sections as a map out of the tensor product of the underlying modules. -/
def tensorUnderlyingHom (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    tensorObj ((forgetAction Z).obj M) ((forgetAction Z).obj N) ⟶
      (forgetAction Z).obj ((tensorModules Z).obj (M, N)) :=
  tensorDesc (fun U => LinearMap.mk₂ Γ(Z.left, U) (fun m n => sectionTensor M N U m n)
      (fun m m' n => DFunLike.congr_fun (map_add (sectionTensor M N U) m m') n)
      (fun a m n => sectionTensor_functionSMul_left a m n)
      (fun m n n' => map_add (sectionTensor M N U m) n n')
      fun a m n => sectionTensor_functionSMul_right a m n)
    fun _ _ h m n => (sectionTensor_restrict h m n).symm

/-- The map takes tensors of sections to tensors of sections. -/
theorem tensorUnderlyingHom_app (M N : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (U : Z.left.Opens) (m : Γ((forgetAction Z).obj M, U)) (n : Γ((forgetAction Z).obj N, U)) :
    (tensorUnderlyingHom M N).app U (tensorProductSection _ _ U (m ⊗ₜ n)) =
      sectionTensor M N U m n :=
  tensorDesc_tensorProductSection _ _ U m n

variable {M N M' N' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The tensors of sections are natural in the two modules. -/
theorem tensorUnderlyingHom_naturality (φ : M ⟶ M') (ψ : N ⟶ N') :
    tensorMap ((forgetAction Z).map φ) ((forgetAction Z).map ψ) ≫ tensorUnderlyingHom M' N' =
      tensorUnderlyingHom M N ≫
        (forgetAction Z).map ((tensorModules Z).map ((φ, ψ) : (M, N) ⟶ (M', N'))) := by
  refine tensor_hom_ext fun U m n => ?_
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [tensorMap_tensorProductSection, tensorUnderlyingHom_app, tensorUnderlyingHom_app]
  exact (tensorModules_map_sectionTensor φ ψ m n).symm

/-- Quasi-coherent D-modules are tensored as their underlying modules are. -/
theorem isIso_tensorUnderlyingHom [CharZero k] [Smooth Z.hom] (hM : isQuasicoherentDModule Z M)
    (hN : isQuasicoherentDModule Z N) : IsIso (tensorUnderlyingHom M N) := by
  have : ((forgetAction Z).obj M).IsQuasicoherent := hM
  have : ((forgetAction Z).obj N).IsQuasicoherent := hN
  refine isIso_of_bijective_app_affine _ IsAffineOpen (fun x U hx => ?_) fun V hV => ?_
  · obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨V, hV, hxV, hVU⟩
  · refine (Function.Bijective.of_comp_iff _
      (bijective_tensorProductSection ((forgetAction Z).obj M) ((forgetAction Z).obj N) hV)).1 ?_
    refine (congrArg Function.Bijective (funext (g := fun w => tensorSectionLift M N V w)
      fun w => ?_)).mpr (bijective_tensorSectionLift hM hN hV)
    induction w using TensorProduct.induction_on with
    | zero => simp only [Function.comp_apply, map_zero]
    | add w w' hw hw' =>
      simp only [Function.comp_apply, map_add] at hw hw' ⊢
      rw [hw, hw']
    | tmul m n => exact tensorUnderlyingHom_app M N V m n

end SatakeTheory

end
