/-
The right action as a functor to the module endofunctors agrees with the one of the proofs, as a
functor of bimodule categories.
-/
import Canon.Lemmas.Links5.Proofs.ModuleFunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Published5.CocontinuousModuleFunctor.Unit

/-!
# The right action as a functor to the module endofunctors

The functor `d ↦ (m ↦ m ⊙ᵣ d)` from a tensor category to the module endofunctors of a bimodule
category, `Published5.CocontinuousModuleFunctor.unitBimoduleFunctor`, is the one of
`Canon.CocontinuousModuleFunctor` along the equivalence `Links5.toShrink`: the two are isomorphic
by a transformation of bimodule functors whose components are identities.
-/

open CategoryTheory Limits MonoidalCategory Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Links5

universe u

variable {k : Type u} [Field k] {C D : PrTensor.TensCat k} (M : PrTensor.BimodCatB C D)

attribute [local instance] Canon.shrinkHomsLeftAction Canon.shrinkHomsRightAction
  Canon.shrinkHomsRightActionStruct Canon.shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

instance : MonoidalPreadditive D.carrier := (tens D).monoidalPreadditive

instance : MonoidalLinear k D.carrier := (tens D).monoidalLinear

instance (X : D.carrier) : PreservesFiniteColimits (tensorLeft X) :=
  (isRightExactLinear ⟨inferInstance, inferInstance,
    (tens D).preservesColimits_tensorLeft X⟩ : Canon.IsRightExactLinear k _).3

instance (X : D.carrier) : PreservesFiniteColimits (tensorRight X) :=
  (isRightExactLinear ⟨inferInstance, inferInstance,
    (tens D).preservesColimits_tensorRight X⟩ : Canon.IsRightExactLinear k _).3

/-- The module functors `m ↦ m ⊙ᵣ d` agree. -/
noncomputable def unitObjIso (d : D.carrier) :
    (toOther M M).obj (Published5.CocontinuousModuleFunctor.actionRight M d) ≅
      d ⊙ₗ Canon.CocontinuousModuleFunctor.idObj k C.carrier M.carrier :=
  Canon.CocontinuousModuleFunctor.isoMk
    (Iso.refl (MonoidalRightAction.actionRight M.carrier d)) fun c m =>
    (Category.comp_id _).trans (Eq.trans
      (Canon.CocontinuousModuleFunctor.μₗ_action_idObj (k := k) d c m).symm
      ((congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _)).trans
        (Category.id_comp _)).symm)

/-- The module functors `m ↦ m ⊙ᵣ d` agree, in the copy with small sets of morphisms. -/
noncomputable def shrinkUnitObjIso (d : D.carrier) :
    (toShrink M M).obj (Published5.CocontinuousModuleFunctor.actionRight M d) ≅
      (Canon.CocontinuousModuleFunctor.unitFunctor k C.carrier D.carrier M.carrier).obj d :=
  (ShrinkHoms.functor (Canon.CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)).mapIso
    (unitObjIso M d)

/-- The comparison of the module functors `m ↦ m ⊙ᵣ d` has identity components. -/
theorem shrinkApp_unitObjIso (d : D.carrier) (m : M.carrier) :
    shrinkApp (shrinkUnitObjIso M d).hom m = 𝟙 (m ⊙ᵣ d) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map (unitObjIso M d).hom)

/-- The functors `d ↦ (m ↦ m ⊙ᵣ d)` agree. -/
noncomputable def unitIso :
    (Published5.CocontinuousModuleFunctor.unitBimoduleFunctor M).toFunctor ⋙ toShrink M M ≅
      (Canon.CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier
        M.carrier).toFunctor :=
  NatIso.ofComponents (shrinkUnitObjIso M) fun {d d'} f =>
    Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
      (shrinkApp_comp _ _ m).trans (Eq.trans
        (((congrArg (_ ≫ ·) (shrinkApp_unitObjIso M d' m)).trans (Category.comp_id _)).trans
          (((shrinkApp_toShrink_map _ m).trans
            (Published5.CocontinuousModuleFunctor.natTrans_actionRightMap_app f m)).trans
            ((congrArg (· ≫ _) (shrinkApp_unitObjIso M d m)).trans ((Category.id_comp _).trans
              (Canon.CocontinuousModuleFunctor.app_unitFunctor_map f m))).symm))
        (shrinkApp_comp _ _ m).symm)

attribute [local instance] leftLinearToShrink rightLinearToShrink TensorCat.leftLinearComp
  TensorCat.rightLinearComp

/-- The isomorphisms of the functor `d ↦ (m ↦ m ⊙ᵣ d)` for the left action, on components. -/
theorem shrinkApp_unitLeft (d d' : D.carrier) (m : M.carrier) :
    shrinkApp (δₗ (Canon.CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier
      M.carrier).toFunctor d d') m = (αᵣ m d d').hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_leftAssoc_hom d d'
      (ShrinkHoms.toShrinkHoms (Canon.CocontinuousModuleFunctor.idObj k C.carrier M.carrier)))

/-- The isomorphisms of the functor `d ↦ (m ↦ m ⊙ᵣ d)` for the right action, on components. -/
theorem shrinkApp_unitRight (d d' : D.carrier) (m : M.carrier) :
    shrinkApp (Functor.OplaxRightLinear.δᵣ
      (Canon.CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier
        M.carrier).toFunctor d d') m = (αᵣ m d d').hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map
      (Canon.CocontinuousModuleFunctor.unitRightIso (k := k) (C := C.carrier) (M := M.carrier)
        d d').inv)

/-- Composites of a morphism with identities on different sides agree. -/
theorem comp_id_eq_id_comp {X : Type*} [Category X] {a b : X} {f g : a ⟶ b} {r : b ⟶ b}
    {l : a ⟶ a} (h : f = g) (hr : r = 𝟙 b) (hl : l = 𝟙 a) : f ≫ r = l ≫ g := by
  simp [h, hr, hl]

/-- **The bimodule functors `d ↦ (m ↦ m ⊙ᵣ d)` agree**: the isomorphism of the two functors commutes
with the isomorphisms for both outer actions. -/
theorem isBimoduleTransformation_unitIso :
    TensorCat.IsBimoduleTransformation D.carrier D.carrier (unitIso M).hom :=
  ⟨fun d d' => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp _ _ m).trans ((comp_id_eq_id_comp (a := m ⊙ᵣ (d ⊗ d')) (b := (m ⊙ᵣ d) ⊙ᵣ d')
      (((shrinkApp_comp _ _ m).trans ((congrArg (_ ≫ ·) (shrinkApp_actionLeftIso d
          (Published5.CocontinuousModuleFunctor.actionRight M d') m)).trans
        ((Category.comp_id _).trans ((shrinkApp_toShrink_map _ m).trans
          (Published5.CocontinuousModuleFunctor.natTrans_actionRightTensor_hom_app d d' m))))).trans
        (shrinkApp_unitLeft M d d' m).symm)
      ((shrinkApp_leftHomRight d _ m).trans (shrinkApp_unitObjIso M d' (m ⊙ᵣ d)))
      (shrinkApp_unitObjIso M (d ⊗ d') m)).trans (shrinkApp_comp _ _ m).symm),
  fun d d' => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp _ _ m).trans ((comp_id_eq_id_comp (a := m ⊙ᵣ (d ⊗ d')) (b := (m ⊙ᵣ d) ⊙ᵣ d')
      (((shrinkApp_comp _ _ m).trans ((congrArg (_ ≫ ·) (shrinkApp_actionRightIso
          (Published5.CocontinuousModuleFunctor.actionRight M d) d' m)).trans
        ((Category.comp_id _).trans ((shrinkApp_toShrink_map _ m).trans
          (Published5.CocontinuousModuleFunctor.natTrans_actionRightTensor_hom_app d d' m))))).trans
        (shrinkApp_unitRight M d d' m).symm)
      ((shrinkApp_rightHomLeft _ d' m).trans ((congrArg (· ⊵ᵣ d')
        (shrinkApp_unitObjIso M d m)).trans (MonoidalRightAction.id_actionHomLeft _ _)))
      (shrinkApp_unitObjIso M (d ⊗ d') m)).trans (shrinkApp_comp _ _ m).symm)⟩

end Links5
