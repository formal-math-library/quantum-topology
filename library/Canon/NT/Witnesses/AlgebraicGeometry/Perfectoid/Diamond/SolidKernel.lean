import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic

noncomputable section
open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry.Perfectoid.PerfdData

namespace NT.Witnesses.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel

attribute [local instance] HasDerivedCategory.standard

def derivedConst : BoolModel.unitData.SheafTheory BoolModel.unitSmooth
    fun _ => DerivedCategory (ModuleCat.{0} (ZMod 3)) where
  pullback _ := 𝟭 _
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pushforward _ := 𝟭 _
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 _
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 _)
  supportedIso _ := (Functor.leftUnitor _).symm
  supported_map _ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Iso.symm_hom, Adjunction.id_counit,
      Category.comp_id, Category.id_comp]
  shriek _ _ := 𝟭 _
  shriekComp _ _ _ _ _ _ _ := (Functor.leftUnitor _).symm

def derivedSolidKernels : SolidKernels derivedConst FiberProductModel.pt where
  isRightAdjoint _ := ⟨_, ⟨Adjunction.id⟩⟩

end NT.Witnesses.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
