import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorOpposite

/-!
# A tensor category as a bimodule over itself and its double opposite

A tensor category `C` is a bimodule from `C` to `C.mop.mop` and from `C.mop.mop` to `C`, the
actions being multiplication.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction

/-- Multiplication on the right by the double opposite. -/
@[instance_reducible] def mopMopRightAction : MonoidalRightAction (Cᴹᵒᵖ)ᴹᵒᵖ C where
  actionObj m X := m ⊙ᵣ X.unmop.unmop
  actionHom f g := f ⊙ᵣₘ g.unmop.unmop
  actionHomRight m _ _ g := m ⊴ᵣ g.unmop.unmop
  actionHomLeft f X := f ⊵ᵣ X.unmop.unmop
  actionAssocIso m X Y := αᵣ m X.unmop.unmop Y.unmop.unmop
  actionUnitIso m := (MonoidalRightAction.actionUnitIso m : m ⊙ᵣ 𝟙_ C ≅ m)
  actionHom_def f g := MonoidalRightAction.actionHom_def f g.unmop.unmop
  actionHomRight_id X m := MonoidalRightAction.actionHomRight_id X.unmop.unmop m
  id_actionHomLeft X m := MonoidalRightAction.id_actionHomLeft X.unmop.unmop m
  actionHom_comp f₁ f₂ g₁ g₂ :=
    MonoidalRightAction.actionHom_comp f₁ f₂ g₁.unmop.unmop g₂.unmop.unmop
  actionAssocIso_hom_naturality f g h :=
    MonoidalRightAction.actionAssocIso_hom_naturality f g.unmop.unmop h.unmop.unmop
  actionUnitIso_hom_naturality f := MonoidalRightAction.actionUnitIso_hom_naturality (C := C) f
  actionHomRight_whiskerRight f X m :=
    MonoidalRightAction.actionHomRight_whiskerRight f.unmop.unmop X.unmop.unmop m
  whiskerRight_actionHomLeft X _ _ f m :=
    MonoidalRightAction.whiskerRight_actionHomLeft X.unmop.unmop f.unmop.unmop m
  actionHom_associator X Y Z m :=
    MonoidalRightAction.actionHom_associator X.unmop.unmop Y.unmop.unmop Z.unmop.unmop m
  actionHom_leftUnitor X m := MonoidalRightAction.actionHom_leftUnitor X.unmop.unmop m
  actionHom_rightUnitor X m := MonoidalRightAction.actionHom_rightUnitor X.unmop.unmop m

/-- Multiplication on the left by the double opposite. -/
@[instance_reducible] def mopMopLeftAction : MonoidalLeftAction (Cᴹᵒᵖ)ᴹᵒᵖ C where
  actionObj X m := X.unmop.unmop ⊙ₗ m
  actionHom f g := f.unmop.unmop ⊙ₗₘ g
  actionHomLeft g m := g.unmop.unmop ⊵ₗ m
  actionHomRight X _ _ f := X.unmop.unmop ⊴ₗ f
  actionAssocIso X Y m := αₗ X.unmop.unmop Y.unmop.unmop m
  actionUnitIso m := (MonoidalLeftAction.actionUnitIso m : 𝟙_ C ⊙ₗ m ≅ m)
  actionHom_def f g := MonoidalLeftAction.actionHom_def f.unmop.unmop g
  actionHomRight_id X m := MonoidalLeftAction.actionHomRight_id X.unmop.unmop m
  id_actionHomLeft X m := MonoidalLeftAction.id_actionHomLeft X.unmop.unmop m
  actionHom_comp f₁ f₂ g₁ g₂ :=
    MonoidalLeftAction.actionHom_comp f₁.unmop.unmop f₂.unmop.unmop g₁ g₂
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality f.unmop.unmop g.unmop.unmop h
  actionUnitIso_hom_naturality f := MonoidalLeftAction.actionUnitIso_hom_naturality (C := C) f
  whiskerLeft_actionHomLeft X _ _ f m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft X.unmop.unmop f.unmop.unmop m
  whiskerRight_actionHomLeft f X m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft f.unmop.unmop X.unmop.unmop m
  associator_actionHom X Y Z m :=
    MonoidalLeftAction.associator_actionHom X.unmop.unmop Y.unmop.unmop Z.unmop.unmop m
  leftUnitor_actionHom X m := MonoidalLeftAction.leftUnitor_actionHom X.unmop.unmop m
  rightUnitor_actionHom X m := MonoidalLeftAction.rightUnitor_actionHom X.unmop.unmop m

end

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)

attribute [local instance] mopMopRightAction mopMopLeftAction

/-- The identification of the double opposite with the category itself. -/
abbrev unmopUnmop (C : Type u) [Category.{v} C] : (Cᴹᵒᵖ)ᴹᵒᵖ ⥤ C :=
  unmopFunctor Cᴹᵒᵖ ⋙ unmopFunctor C

/-- The identification of a category with its double opposite. -/
abbrev mopMop (C : Type u) [Category.{v} C] : C ⥤ (Cᴹᵒᵖ)ᴹᵒᵖ :=
  mopFunctor C ⋙ mopFunctor Cᴹᵒᵖ

/-- Forgetting the double opposite is linear and cocontinuous. -/
lemma isCocontinuousLinear_unmopUnmop :
    IsCocontinuousLinear k (unmopUnmop C.carrier) where
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ ↦ rfl }
  preservesColimits :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      ((mopEquiv C.carrierᴹᵒᵖ).inverse ⋙ (mopEquiv C.carrier).inverse))

/-- Passing to the double opposite is linear and cocontinuous. -/
lemma isCocontinuousLinear_mopMop : IsCocontinuousLinear k (mopMop C.carrier) where
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ ↦ rfl }
  preservesColimits :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      ((mopEquiv C.carrier).functor ⋙ (mopEquiv C.carrierᴹᵒᵖ).functor))

/-- Multiplication by a fixed object on the double opposite is linear and cocontinuous. -/
lemma isCocontinuousLinear_unmopUnmop_tensor (G : C.carrier ⥤ C.carrier) [G.Additive]
    [G.Linear k] [PreservesColimitsOfSize.{v, v} G] :
    IsCocontinuousLinear k (unmopUnmop C.carrier ⋙ G) := by
  obtain ⟨_, _, _⟩ := isCocontinuousLinear_unmopUnmop C
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A tensor category as a bimodule from itself to its double opposite. -/
def TensorCat.oppositeEv : TensorCatBimodule C C.mop.mop :=
  letI : MonoidalRightAction C.mop.mop.carrier C.carrier := mopMopRightAction C.carrier
  { toPresentableLinearCategory := C.toPresentableLinearCategory
    leftAction := MonoidalCategory.selfLeftAction C.carrier
    rightAction := mopMopRightAction C.carrier
    bimodule :=
      let B := BimoduleCategory.regular k C.carrier
      letI := MonoidalCategory.selfLeftAction C.carrier
      letI := MonoidalCategory.selRightfAction C.carrier
      { left_actionLeft := B.left_actionLeft
        left_actionRight := B.left_actionRight
        right_actionRight := fun d ↦ B.right_actionRight d.unmop.unmop
        right_actionLeft := fun m ↦
          have := C.preservesColimits_tensorLeft m
          (isCocontinuousLinear_unmopUnmop_tensor C (tensorLeft m)).isRightExactLinear k
        middle := fun c m d ↦ B.middle c m d.unmop.unmop
        middle_naturality_left := fun f m d ↦ B.middle_naturality_left f m d.unmop.unmop
        middle_naturality := fun c _ _ g d ↦ B.middle_naturality c g d.unmop.unmop
        middle_naturality_right := fun c m _ _ h ↦ B.middle_naturality_right c m h.unmop.unmop
        pentagon_left := fun c c' m d ↦ B.pentagon_left c c' m d.unmop.unmop
        pentagon_right := fun c m d d' ↦ B.pentagon_right c m d.unmop.unmop d'.unmop.unmop
        triangle_left := fun m d ↦ B.triangle_left m d.unmop.unmop
        triangle_right := fun c m ↦ B.triangle_right c m }
    preservesColimits_left c := C.preservesColimits_tensorLeft c
    preservesColimits_left' m := C.preservesColimits_tensorRight m
    preservesColimits_right d := C.preservesColimits_tensorRight d.unmop.unmop
    preservesColimits_right' m :=
      have := C.preservesColimits_tensorLeft m
      (isCocontinuousLinear_unmopUnmop_tensor C (tensorLeft m)).preservesColimits }

/-- A tensor category as a bimodule from its double opposite to itself. -/
def TensorCat.oppositeCoev : TensorCatBimodule C.mop.mop C :=
  letI : MonoidalLeftAction C.mop.mop.carrier C.carrier := mopMopLeftAction C.carrier
  { toPresentableLinearCategory := C.toPresentableLinearCategory
    leftAction := mopMopLeftAction C.carrier
    rightAction := MonoidalCategory.selRightfAction C.carrier
    bimodule :=
      let B := BimoduleCategory.regular k C.carrier
      letI := MonoidalCategory.selfLeftAction C.carrier
      letI := MonoidalCategory.selRightfAction C.carrier
      { left_actionLeft := fun c ↦ B.left_actionLeft c.unmop.unmop
        left_actionRight := fun m ↦
          have := C.preservesColimits_tensorRight m
          (isCocontinuousLinear_unmopUnmop_tensor C (tensorRight m)).isRightExactLinear k
        right_actionRight := B.right_actionRight
        right_actionLeft := B.right_actionLeft
        middle := fun c m d ↦ B.middle c.unmop.unmop m d
        middle_naturality_left := fun f m d ↦ B.middle_naturality_left f.unmop.unmop m d
        middle_naturality := fun c _ _ g d ↦ B.middle_naturality c.unmop.unmop g d
        middle_naturality_right := fun c m _ _ h ↦ B.middle_naturality_right c.unmop.unmop m h
        pentagon_left := fun c c' m d ↦ B.pentagon_left c.unmop.unmop c'.unmop.unmop m d
        pentagon_right := fun c m d d' ↦ B.pentagon_right c.unmop.unmop m d d'
        triangle_left := fun m d ↦ B.triangle_left m d
        triangle_right := fun c m ↦ B.triangle_right c.unmop.unmop m }
    preservesColimits_left c := C.preservesColimits_tensorLeft c.unmop.unmop
    preservesColimits_left' m :=
      have := C.preservesColimits_tensorRight m
      (isCocontinuousLinear_unmopUnmop_tensor C (tensorRight m)).preservesColimits
    preservesColimits_right d := C.preservesColimits_tensorRight d
    preservesColimits_right' m := C.preservesColimits_tensorLeft m }

end Canon
