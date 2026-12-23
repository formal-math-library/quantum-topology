/-
Finite tensor categories and bimodule categories in the next universe.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.TensorCat.FinBimodEnd
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Small finite tensor categories in the next universe

Deligne products are formed among categories whose objects live one universe above the
morphisms. A small finite tensor category has a copy there, with the same morphisms and the
same structure, and so has a finite bimodule category.

* `TensorCat.FinTensorCat.ulift C`, `TensorCat.FinBimodCat.ulift M`: the copies.
* `TensorCat.FinTensorCat.uliftUp C`: the monoidal equivalence from `C` to its copy.
* `TensorCat.FinBimodCat.uliftEnd M`: the monoidal equivalence from the bimodule endofunctors
  of `M` to those of its copy.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

attribute [local instance] uliftCategory

section Category

variable {C : Type v} [Category.{v} C]

/-- The additive structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftPreadditive [Preadditive C] : Preadditive (ULift.{v + 1} C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := C) _ _ _ f g g'

attribute [local instance] uliftPreadditive

/-- The linear structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftLinear [Preadditive C] [Linear k C] : Linear k (ULift.{v + 1} C) where
  homModule X Y := inferInstanceAs (Module k (X.down ⟶ Y.down))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

/-- An isomorphism read in the copy of a category. -/
def uliftIso {X Y : ULift.{v + 1} C} (e : X.down ≅ Y.down) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The monoidal structure of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftMonoidal [MonoidalCategory C] : MonoidalCategory (ULift.{v + 1} C) where
  tensorObj X Y := ⟨X.down ⊗ Y.down⟩
  whiskerLeft X _ _ f := X.down ◁ f
  whiskerRight f Z := MonoidalCategoryStruct.whiskerRight (C := C) f Z.down
  tensorHom f g := f ⊗ₘ g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := uliftIso (α_ X.down Y.down Z.down)
  leftUnitor X := uliftIso (λ_ X.down)
  rightUnitor X := uliftIso (ρ_ X.down)
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id X.down Y.down
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id X.down Y.down
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight X.down Y.down
  associator_naturality f g h := MonoidalCategory.associator_naturality (C := C) f g h
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon X Y Z W := MonoidalCategory.pentagon X.down Y.down Z.down W.down
  triangle X Y := MonoidalCategory.triangle X.down Y.down

/-- The equivalence with the copy preserves right exact linear functors. -/
theorem isRightExactLinear_ulift [Preadditive C] [Linear k C] {D : Type v} [Category.{v} D]
    [Preadditive D] [Linear k D] (F : C ⥤ D) (h : IsRightExactLinear k F) :
    letI := uliftLinear (k := k) (C := C)
    letI := uliftLinear (k := k) (C := D)
    IsRightExactLinear k (ULift.downFunctor.{v, v, v + 1} ⋙ F ⋙ ULift.upFunctor) :=
  letI := uliftLinear (k := k) (C := C)
  letI := uliftLinear (k := k) (C := D)
  haveI := h.1
  haveI := h.2.1
  haveI := h.2.2
  haveI : (ULift.downFunctor.{v, v, v + 1} (C := C)).IsEquivalence :=
    (ULift.equivalence.{v, v, v + 1} (C := C)).isEquivalence_inverse
  haveI : (ULift.upFunctor.{v, v, v + 1} (C := D)).IsEquivalence :=
    (ULift.equivalence.{v, v, v + 1} (C := D)).isEquivalence_functor
  haveI : PreservesFiniteColimits (ULift.downFunctor.{v, v, v + 1} (C := C)) :=
    ⟨fun _ _ _ => inferInstance⟩
  haveI : PreservesFiniteColimits (ULift.upFunctor.{v, v, v + 1} (C := D)) :=
    ⟨fun _ _ _ => inferInstance⟩
  haveI : PreservesFiniteColimits (F ⋙ ULift.upFunctor.{v, v, v + 1}) :=
    comp_preservesFiniteColimits _ _
  ⟨{ map_add := F.map_add }, { map_smul := fun f r => F.map_smul r f },
    comp_preservesFiniteColimits _ _⟩

end Category

namespace FinTensorCat

attribute [local instance] uliftPreadditive uliftLinear uliftMonoidal

variable (C : FinTensorCat.{w, v, v} k)

/-- The copy of a small finite tensor category in the next universe. -/
def ulift : FinTensorCat.{w, v, v + 1} k where
  carrier := ULift.{v + 1} C.carrier
  category := uliftCategory C.carrier
  preadditive := uliftPreadditive
  linear := uliftLinear
  monoidal := uliftMonoidal
  isFiniteAbelian :=
    haveI : (ULift.equivalence.{v, v, v + 1} (C := C.carrier)).functor.Additive := ⟨rfl⟩
    haveI : (ULift.equivalence.{v, v, v + 1} (C := C.carrier)).functor.Linear k :=
      { map_smul := fun _ _ => rfl }
    IsFiniteAbelian.of_equivalence k ULift.equivalence.{v, v, v + 1}
  tensor_bilinear :=
    ⟨fun X => isRightExactLinear_ulift _ (C.tensor_bilinear.1 X.down),
      fun Y => isRightExactLinear_ulift _ (C.tensor_bilinear.2 Y.down)⟩
  rigid := by
    obtain ⟨_⟩ := C.rigid
    exact ⟨{
      rightDual := fun X =>
        { rightDual := ⟨(X.down)ᘁ⟩
          exact :=
            { coevaluation' := η_ X.down (X.down)ᘁ
              evaluation' := ε_ X.down (X.down)ᘁ
              coevaluation_evaluation' := ExactPairing.coevaluation_evaluation X.down _
              evaluation_coevaluation' := ExactPairing.evaluation_coevaluation X.down _ } }
      leftDual := fun X =>
        { leftDual := ⟨ᘁ(X.down)⟩
          exact :=
            { coevaluation' := η_ (ᘁX.down) X.down
              evaluation' := ε_ (ᘁX.down) X.down
              coevaluation_evaluation' := ExactPairing.coevaluation_evaluation _ X.down
              evaluation_coevaluation' :=
                ExactPairing.evaluation_coevaluation (ᘁX.down) X.down } } }⟩

/-- The equivalence from a finite tensor category to its copy in the next universe. -/
def uliftUp : C.carrier ⥤ C.ulift.carrier where
  obj X := ⟨X⟩
  map f := f

instance : C.uliftUp.Faithful := ⟨fun h => h⟩

instance : C.uliftUp.Full := ⟨fun f => ⟨f, rfl⟩⟩

instance : C.uliftUp.EssSurj := ⟨fun X => ⟨X.down, ⟨Iso.refl X⟩⟩⟩

instance : C.uliftUp.IsEquivalence := { }

instance : C.uliftUp.Additive := ⟨rfl⟩

instance : C.uliftUp.Linear k := { map_smul := fun _ _ => rfl }

/-- The equivalence to the copy is monoidal, with identities as structure morphisms. -/
instance : C.uliftUp.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z =>
        (Category.comp_id (f ▷ Z)).trans (Category.id_comp (f ▷ Z)).symm
      μIso_hom_natural_right := fun X f =>
        (Category.comp_id (X ◁ f)).trans (Category.id_comp (X ◁ f)).symm
      associativity := fun X Y Z => by
        change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X).hom = 𝟙 (𝟙_ C.carrier) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C.carrier) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

end FinTensorCat

namespace FinBimodCat

attribute [local instance] uliftPreadditive uliftLinear

variable {C D : FinTensorCat.{w, v, v} k} (M : FinBimodCat k C D)

/-- The left action on the copy. -/
@[instance_reducible]
def uliftLeftAction : MonoidalLeftAction C.ulift.carrier (ULift.{v + 1} M.carrier) where
  actionObj c m := ⟨c.down ⊙ₗ m.down⟩
  actionHomLeft f m :=
    MonoidalLeftActionStruct.actionHomLeft (C := C.carrier) (D := M.carrier) f m.down
  actionHomRight c _ _ g :=
    MonoidalLeftActionStruct.actionHomRight (C := C.carrier) (D := M.carrier) c.down g
  actionHom f g :=
    MonoidalLeftActionStruct.actionHom (C := C.carrier) (D := M.carrier) f g
  actionAssocIso c c' m := uliftIso (αₗ c.down c'.down m.down)
  actionUnitIso m := uliftIso (λₗ m.down)
  actionHom_def f g := MonoidalLeftAction.actionHom_def (C := C.carrier) (D := M.carrier) f g
  actionHomRight_id c m := MonoidalLeftAction.actionHomRight_id c.down m.down
  id_actionHomLeft c m := MonoidalLeftAction.id_actionHomLeft c.down m.down
  actionHom_comp f₁ f₂ g₁ g₂ :=
    MonoidalLeftAction.actionHom_comp (C := C.carrier) (D := M.carrier) f₁ f₂ g₁ g₂
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality (C := C.carrier) (D := M.carrier) f g h
  actionUnitIso_hom_naturality f :=
    MonoidalLeftAction.actionUnitIso_hom_naturality (C := C.carrier) (D := M.carrier) f
  whiskerLeft_actionHomLeft c _ _ f m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft c.down f m.down
  whiskerRight_actionHomLeft c f m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft c.down f m.down
  associator_actionHom c₁ c₂ c₃ m :=
    MonoidalLeftAction.associator_actionHom c₁.down c₂.down c₃.down m.down
  leftUnitor_actionHom c m := MonoidalLeftAction.leftUnitor_actionHom c.down m.down
  rightUnitor_actionHom c m := MonoidalLeftAction.rightUnitor_actionHom c.down m.down

/-- The right action on the copy. -/
@[instance_reducible]
def uliftRightAction : MonoidalRightAction D.ulift.carrier (ULift.{v + 1} M.carrier) where
  actionObj m d := ⟨m.down ⊙ᵣ d.down⟩
  actionHomLeft g d :=
    MonoidalRightActionStruct.actionHomLeft (C := D.carrier) (D := M.carrier) g d.down
  actionHomRight m _ _ f :=
    MonoidalRightActionStruct.actionHomRight (C := D.carrier) (D := M.carrier) m.down f
  actionHom g f :=
    MonoidalRightActionStruct.actionHom (C := D.carrier) (D := M.carrier) g f
  actionAssocIso m d d' := uliftIso (αᵣ m.down d.down d'.down)
  actionUnitIso m := uliftIso (ρᵣ m.down)
  actionHom_def g f := MonoidalRightAction.actionHom_def (C := D.carrier) (D := M.carrier) g f
  actionHomRight_id d m := MonoidalRightAction.actionHomRight_id d.down m.down
  id_actionHomLeft d m := MonoidalRightAction.id_actionHomLeft d.down m.down
  actionHom_comp g₁ g₂ f₁ f₂ :=
    MonoidalRightAction.actionHom_comp (C := D.carrier) (D := M.carrier) g₁ g₂ f₁ f₂
  actionAssocIso_hom_naturality f g h :=
    MonoidalRightAction.actionAssocIso_hom_naturality (C := D.carrier) (D := M.carrier) f g h
  actionUnitIso_hom_naturality f :=
    MonoidalRightAction.actionUnitIso_hom_naturality (C := D.carrier) (D := M.carrier) f
  actionHomRight_whiskerRight f d m :=
    MonoidalRightAction.actionHomRight_whiskerRight (C := D.carrier) f d.down m.down
  whiskerRight_actionHomLeft d _ _ f m :=
    MonoidalRightAction.whiskerRight_actionHomLeft (C := D.carrier) d.down f m.down
  actionHom_associator c₁ c₂ c₃ m :=
    MonoidalRightAction.actionHom_associator c₁.down c₂.down c₃.down m.down
  actionHom_leftUnitor d m := MonoidalRightAction.actionHom_leftUnitor d.down m.down
  actionHom_rightUnitor d m := MonoidalRightAction.actionHom_rightUnitor d.down m.down

attribute [local instance] uliftLeftAction uliftRightAction

/-- The middle associators of the copy. -/
@[instance_reducible]
def uliftBimodule : BimoduleCategory C.ulift.carrier D.ulift.carrier (ULift.{v + 1} M.carrier) where
  middleAssocIso c m d :=
    uliftIso (BimoduleCategory.middleAssocIso c.down m.down d.down)
  middleAssocIso_hom_naturality f g h :=
    BimoduleCategory.middleAssocIso_hom_naturality (C := C.carrier) (D := D.carrier)
      (M := M.carrier) f g h
  pentagon_left c c' m d :=
    BimoduleCategory.pentagon_left c.down c'.down m.down d.down
  pentagon_right c m d d' :=
    BimoduleCategory.pentagon_right c.down m.down d.down d'.down
  triangle_left m d := BimoduleCategory.triangle_left (C := C.carrier) m.down d.down
  triangle_right c m := BimoduleCategory.triangle_right (D := D.carrier) c.down m.down

/-- The copy of a small finite bimodule category in the next universe. -/
def ulift : FinBimodCat k C.ulift D.ulift where
  carrier := ULift.{v + 1} M.carrier
  category := uliftCategory M.carrier
  preadditive := uliftPreadditive
  linear := uliftLinear
  leftAction := M.uliftLeftAction
  rightAction := M.uliftRightAction
  bimodule := M.uliftBimodule
  isFiniteAbelian :=
    haveI : (ULift.equivalence.{v, v, v + 1} (C := M.carrier)).functor.Additive := ⟨rfl⟩
    haveI : (ULift.equivalence.{v, v, v + 1} (C := M.carrier)).functor.Linear k :=
      { map_smul := fun _ _ => rfl }
    IsFiniteAbelian.of_equivalence k ULift.equivalence.{v, v, v + 1}
  leftAction_bilinear :=
    ⟨fun X => isRightExactLinear_ulift _ (M.leftAction_bilinear.1 X.down),
      fun Y => isRightExactLinear_ulift _ (M.leftAction_bilinear.2 Y.down)⟩
  rightAction_bilinear :=
    ⟨fun X => isRightExactLinear_ulift _ (M.rightAction_bilinear.1 X.down),
      fun Y => isRightExactLinear_ulift _ (M.rightAction_bilinear.2 Y.down)⟩

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {M}

/-- A bimodule endofunctor, read on the copy. -/
def uliftEndObj (F : BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier) :
    BimoduleFunctor k C.ulift.carrier D.ulift.carrier M.ulift.carrier M.ulift.carrier where
  toFunctor := ULift.downFunctor.{v, v, v + 1} ⋙ F.toFunctor ⋙ ULift.upFunctor
  leftLinear :=
    { μₗ := fun c m => μₗ F.toFunctor (C := C.carrier) c.down m.down
      δₗ := fun c m => δₗ F.toFunctor (C := C.carrier) c.down m.down
      μₗ_naturality_left := fun f m => μₗ_naturality_left F.toFunctor (C := C.carrier) f m.down
      μₗ_naturality_right := fun c _ _ f => μₗ_naturality_right F.toFunctor c.down f
      μₗ_associativity := fun c c' m => μₗ_associativity F.toFunctor c.down c'.down m.down
      μₗ_unitality := fun m => μₗ_unitality F.toFunctor (C := C.carrier) m.down
      δₗ_naturality_left := fun f m => δₗ_naturality_left F.toFunctor (C := C.carrier) f m.down
      δₗ_naturality_right := fun c _ _ f => δₗ_naturality_right F.toFunctor c.down f
      δₗ_associativity := fun c c' m => δₗ_associativity F.toFunctor c.down c'.down m.down
      δₗ_unitality_inv := fun m => δₗ_unitality_inv F.toFunctor (C := C.carrier) m.down
      μₗ_comp_δₗ := fun c m => Functor.LeftLinear.μₗ_comp_δₗ F.toFunctor c.down m.down
      δₗ_comp_μₗ := fun c m => Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor c.down m.down }
  rightLinear :=
    { μᵣ := fun m d => μᵣ F.toFunctor (C := D.carrier) m.down d.down
      δᵣ := fun m d => δᵣ F.toFunctor (C := D.carrier) m.down d.down
      μᵣ_naturality_right := fun m _ _ f => μᵣ_naturality_right F.toFunctor (C := D.carrier) m.down f
      μᵣ_naturality_left := fun f d => μᵣ_naturality_left F.toFunctor f d.down
      μᵣ_associativity := fun m d d' => μᵣ_associativity F.toFunctor m.down d.down d'.down
      μᵣ_unitality := fun m => μᵣ_unitality F.toFunctor (C := D.carrier) m.down
      δᵣ_naturality_right := fun m _ _ f => δᵣ_naturality_right F.toFunctor (C := D.carrier) m.down f
      δᵣ_naturality_left := fun f d => δᵣ_naturality_left F.toFunctor f d.down
      δᵣ_associativity := fun m d d' => δᵣ_associativity F.toFunctor m.down d.down d'.down
      δᵣ_unitality_inv := fun m => δᵣ_unitality_inv F.toFunctor (C := D.carrier) m.down
      μᵣ_comp_δᵣ := fun m d => Functor.RightLinear.μᵣ_comp_δᵣ F.toFunctor m.down d.down
      δᵣ_comp_μᵣ := fun m d => Functor.RightLinear.δᵣ_comp_μᵣ F.toFunctor m.down d.down }
  isRightExactLinear := isRightExactLinear_ulift _ F.isRightExactLinear
  middle c m d := F.middle c.down m.down d.down

/-- A bimodule endofunctor of the copy, read on the category. -/
def uliftEndPreimage
    (G : BimoduleFunctor k C.ulift.carrier D.ulift.carrier M.ulift.carrier M.ulift.carrier) :
    BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier where
  toFunctor :=
    { obj := fun m => (G.toFunctor.obj ⟨m⟩).down
      map := fun f => G.toFunctor.map f
      map_id := fun m => G.toFunctor.map_id ⟨m⟩
      map_comp := fun f g => G.toFunctor.map_comp f g }
  leftLinear :=
    { μₗ := fun c m => μₗ G.toFunctor (C.uliftUp.obj c) ⟨m⟩
      δₗ := fun c m => δₗ G.toFunctor (C.uliftUp.obj c) ⟨m⟩
      μₗ_naturality_left := fun {c c'} f m =>
        μₗ_naturality_left G.toFunctor (c := (C.uliftUp.obj c)) (c' := C.uliftUp.obj c') f ⟨m⟩
      μₗ_naturality_right := fun c {m m'} f =>
        μₗ_naturality_right G.toFunctor (C.uliftUp.obj c) (d := ⟨m⟩) (d' := ⟨m'⟩) f
      μₗ_associativity := fun c c' m =>
        μₗ_associativity G.toFunctor (C.uliftUp.obj c) (C.uliftUp.obj c') ⟨m⟩
      μₗ_unitality := fun m => μₗ_unitality G.toFunctor (C := C.ulift.carrier) ⟨m⟩
      δₗ_naturality_left := fun {c c'} f m =>
        δₗ_naturality_left G.toFunctor (c := (C.uliftUp.obj c)) (c' := C.uliftUp.obj c') f ⟨m⟩
      δₗ_naturality_right := fun c {m m'} f =>
        δₗ_naturality_right G.toFunctor (C.uliftUp.obj c) (d := ⟨m⟩) (d' := ⟨m'⟩) f
      δₗ_associativity := fun c c' m =>
        δₗ_associativity G.toFunctor (C.uliftUp.obj c) (C.uliftUp.obj c') ⟨m⟩
      δₗ_unitality_inv := fun m => δₗ_unitality_inv G.toFunctor (C := C.ulift.carrier) ⟨m⟩
      μₗ_comp_δₗ := fun c m =>
        Functor.LeftLinear.μₗ_comp_δₗ G.toFunctor (C.uliftUp.obj c) ⟨m⟩
      δₗ_comp_μₗ := fun c m =>
        Functor.LeftLinear.δₗ_comp_μₗ G.toFunctor (C.uliftUp.obj c) ⟨m⟩ }
  rightLinear :=
    { μᵣ := fun m d => μᵣ G.toFunctor ⟨m⟩ (D.uliftUp.obj d)
      δᵣ := fun m d => δᵣ G.toFunctor ⟨m⟩ (D.uliftUp.obj d)
      μᵣ_naturality_right := fun m {d d'} f =>
        μᵣ_naturality_right G.toFunctor ⟨m⟩ (c := (D.uliftUp.obj d)) (c' := D.uliftUp.obj d') f
      μᵣ_naturality_left := fun {m m'} f d =>
        μᵣ_naturality_left G.toFunctor (d := ⟨m⟩) (d' := ⟨m'⟩) f (D.uliftUp.obj d)
      μᵣ_associativity := fun m d d' =>
        μᵣ_associativity G.toFunctor ⟨m⟩ (D.uliftUp.obj d) (D.uliftUp.obj d')
      μᵣ_unitality := fun m => μᵣ_unitality G.toFunctor (C := D.ulift.carrier) ⟨m⟩
      δᵣ_naturality_right := fun m {d d'} f =>
        δᵣ_naturality_right G.toFunctor ⟨m⟩ (c := (D.uliftUp.obj d)) (c' := D.uliftUp.obj d') f
      δᵣ_naturality_left := fun {m m'} f d =>
        δᵣ_naturality_left G.toFunctor (d := ⟨m⟩) (d' := ⟨m'⟩) f (D.uliftUp.obj d)
      δᵣ_associativity := fun m d d' =>
        δᵣ_associativity G.toFunctor ⟨m⟩ (D.uliftUp.obj d) (D.uliftUp.obj d')
      δᵣ_unitality_inv := fun m => δᵣ_unitality_inv G.toFunctor (C := D.ulift.carrier) ⟨m⟩
      μᵣ_comp_δᵣ := fun m d =>
        Functor.RightLinear.μᵣ_comp_δᵣ G.toFunctor ⟨m⟩ (D.uliftUp.obj d)
      δᵣ_comp_μᵣ := fun m d =>
        Functor.RightLinear.δᵣ_comp_μᵣ G.toFunctor ⟨m⟩ (D.uliftUp.obj d) }
  isRightExactLinear := by
    have h₁ : (ULift.upFunctor.{v, v, v + 1} (C := M.carrier)).IsEquivalence :=
      (ULift.equivalence.{v, v, v + 1} (C := M.carrier)).isEquivalence_functor
    have h₂ : (ULift.downFunctor.{v, v, v + 1} (C := M.carrier)).IsEquivalence :=
      (ULift.equivalence.{v, v, v + 1} (C := M.carrier)).isEquivalence_inverse
    have h₃ : PreservesFiniteColimits (ULift.upFunctor.{v, v, v + 1} (C := M.carrier)) :=
      ⟨fun _ _ _ => inferInstance⟩
    have h₄ : PreservesFiniteColimits (ULift.downFunctor.{v, v, v + 1} (C := M.carrier)) :=
      ⟨fun _ _ _ => inferInstance⟩
    have := G.isRightExactLinear.2.2
    have h₅ : PreservesFiniteColimits
        (G.toFunctor ⋙ ULift.downFunctor.{v, v, v + 1} (C := M.carrier)) :=
      @comp_preservesFiniteColimits _ _ _ _ _ _ G.toFunctor
        (ULift.downFunctor.{v, v, v + 1} (C := M.carrier)) G.isRightExactLinear.2.2 h₄
    have := G.isRightExactLinear.1
    have := G.isRightExactLinear.2.1
    refine ⟨⟨fun {X Y f g} => G.toFunctor.map_add (X := ⟨X⟩) (Y := ⟨Y⟩) (f := f) (g := g)⟩,
      ⟨fun {X Y} f r => G.toFunctor.map_smul (X := ⟨X⟩) (Y := ⟨Y⟩) r f⟩, ?_⟩
    exact @comp_preservesFiniteColimits _ _ _ _ _ _
      (ULift.upFunctor.{v, v, v + 1} (C := M.carrier)) (G.toFunctor ⋙ ULift.downFunctor) h₃ h₅
  middle c m d := G.middle (C.uliftUp.obj c) ⟨m⟩ (D.uliftUp.obj d)

variable (M)

/-- The bimodule endofunctors of a small bimodule category, read on its copy. -/
def uliftEnd : EndMonoidal M ⥤ EndMonoidal M.ulift where
  obj F := uliftEndObj F
  map η := ⟨{ app := fun m => η.1.app m.down, naturality := fun _ _ f => η.1.naturality f },
    fun c m => η.2.1 c.down m.down, fun m d => η.2.2 m.down d.down⟩
  map_id _ := BimoduleFunctor.hom_ext (by ext m; rfl)
  map_comp _ _ := BimoduleFunctor.hom_ext (by ext m; rfl)

/-- Lifting a morphism of endofunctors keeps its components. -/
@[simp]
theorem uliftEnd_map_val_app {F G : EndMonoidal M} (η : F ⟶ G) (m : M.ulift.carrier) :
    (M.uliftEnd.map η).1.app m = η.1.app m.down :=
  rfl

instance : M.uliftEnd.Faithful :=
  ⟨fun {F G} {η θ} h => BimoduleFunctor.hom_ext (by
    ext m
    exact congrArg (fun t => t.1.app ⟨m⟩) h)⟩

instance : M.uliftEnd.Full :=
  ⟨fun {F G} θ =>
    ⟨⟨{ app := fun m => θ.1.app ⟨m⟩,
        naturality := fun m m' f => θ.1.naturality (X := ⟨m⟩) (Y := ⟨m'⟩) f },
      fun c m => θ.2.1 ⟨c⟩ ⟨m⟩, fun m d => θ.2.2 ⟨m⟩ ⟨d⟩⟩,
      BimoduleFunctor.hom_ext (by ext m; rfl)⟩⟩

instance : M.uliftEnd.EssSurj :=
  ⟨fun G => ⟨uliftEndPreimage G, ⟨{
    hom := ⟨{ app := fun _ => 𝟙 _
              naturality := fun _ _ f =>
                (Category.comp_id (G.toFunctor.map f)).trans
                  (Category.id_comp (G.toFunctor.map f)).symm },
      fun c m => by
        change δₗ G.toFunctor c m ≫ c ⊴ₗ 𝟙 (G.toFunctor.obj m) = 𝟙 _ ≫ δₗ G.toFunctor c m
        simp,
      fun m d => by
        change δᵣ G.toFunctor m d ≫ 𝟙 (G.toFunctor.obj m) ⊵ᵣ d = 𝟙 _ ≫ δᵣ G.toFunctor m d
        simp⟩
    inv := ⟨{ app := fun _ => 𝟙 _
              naturality := fun _ _ f =>
                (Category.comp_id (G.toFunctor.map f)).trans
                  (Category.id_comp (G.toFunctor.map f)).symm },
      fun c m => by
        change δₗ G.toFunctor c m ≫ c ⊴ₗ 𝟙 (G.toFunctor.obj m) = 𝟙 _ ≫ δₗ G.toFunctor c m
        simp,
      fun m d => by
        change δᵣ G.toFunctor m d ≫ 𝟙 (G.toFunctor.obj m) ⊵ᵣ d = 𝟙 _ ≫ δᵣ G.toFunctor m d
        simp⟩
    hom_inv_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _)
    inv_hom_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _) }⟩⟩⟩

instance : M.uliftEnd.IsEquivalence := { }

instance : M.uliftEnd.Additive := ⟨BimoduleFunctor.hom_ext (by ext m; rfl)⟩

instance : M.uliftEnd.Linear k := ⟨fun _ _ => BimoduleFunctor.hom_ext (by ext m; rfl)⟩

/-- The comparison of composites on the copy, with identity components. -/
def uliftEndTensorIso (F G : EndMonoidal M) :
    M.uliftEnd.obj F ⊗ M.uliftEnd.obj G ≅ M.uliftEnd.obj (F ⊗ G) where
  hom := ⟨{ app := fun m => 𝟙 _
            naturality := fun _ _ f =>
              (Category.comp_id _).trans (Category.id_comp (G.toFunctor.map
                (F.toFunctor.map f))).symm },
    fun c m => by
      change (G.toFunctor.map (δₗ F.toFunctor c.down m.down) ≫
          δₗ G.toFunctor c.down (F.toFunctor.obj m.down)) ≫
            c.down ⊴ₗ 𝟙 (G.toFunctor.obj (F.toFunctor.obj m.down)) =
        𝟙 _ ≫ (G.toFunctor.map (δₗ F.toFunctor c.down m.down) ≫
          δₗ G.toFunctor c.down (F.toFunctor.obj m.down))
      simp,
    fun m d => by
      change (G.toFunctor.map (δᵣ F.toFunctor m.down d.down) ≫
          δᵣ G.toFunctor (F.toFunctor.obj m.down) d.down) ≫
            𝟙 (G.toFunctor.obj (F.toFunctor.obj m.down)) ⊵ᵣ d.down =
        𝟙 _ ≫ (G.toFunctor.map (δᵣ F.toFunctor m.down d.down) ≫
          δᵣ G.toFunctor (F.toFunctor.obj m.down) d.down)
      simp⟩
  inv := ⟨{ app := fun m => 𝟙 _
            naturality := fun _ _ f =>
              (Category.comp_id _).trans (Category.id_comp (G.toFunctor.map
                (F.toFunctor.map f))).symm },
    fun c m => by
      change (G.toFunctor.map (δₗ F.toFunctor c.down m.down) ≫
          δₗ G.toFunctor c.down (F.toFunctor.obj m.down)) ≫
            c.down ⊴ₗ 𝟙 (G.toFunctor.obj (F.toFunctor.obj m.down)) =
        𝟙 _ ≫ (G.toFunctor.map (δₗ F.toFunctor c.down m.down) ≫
          δₗ G.toFunctor c.down (F.toFunctor.obj m.down))
      simp,
    fun m d => by
      change (G.toFunctor.map (δᵣ F.toFunctor m.down d.down) ≫
          δᵣ G.toFunctor (F.toFunctor.obj m.down) d.down) ≫
            𝟙 (G.toFunctor.obj (F.toFunctor.obj m.down)) ⊵ᵣ d.down =
        𝟙 _ ≫ (G.toFunctor.map (δᵣ F.toFunctor m.down d.down) ≫
          δᵣ G.toFunctor (F.toFunctor.obj m.down) d.down)
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _)
  inv_hom_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _)

/-- The comparison of identities on the copy, with identity components. -/
def uliftEndUnitIso : 𝟙_ (EndMonoidal M.ulift) ≅ M.uliftEnd.obj (𝟙_ (EndMonoidal M)) where
  hom := ⟨{ app := fun m => 𝟙 _
            naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
    fun c m => by
      change 𝟙 (c.down ⊙ₗ m.down) ≫ c.down ⊴ₗ 𝟙 m.down = 𝟙 _ ≫ 𝟙 (c.down ⊙ₗ m.down)
      simp,
    fun m d => by
      change 𝟙 (m.down ⊙ᵣ d.down) ≫ 𝟙 m.down ⊵ᵣ d.down = 𝟙 _ ≫ 𝟙 (m.down ⊙ᵣ d.down)
      simp⟩
  inv := ⟨{ app := fun m => 𝟙 _
            naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
    fun c m => by
      change 𝟙 (c.down ⊙ₗ m.down) ≫ c.down ⊴ₗ 𝟙 m.down = 𝟙 _ ≫ 𝟙 (c.down ⊙ₗ m.down)
      simp,
    fun m d => by
      change 𝟙 (m.down ⊙ᵣ d.down) ≫ 𝟙 m.down ⊵ᵣ d.down = 𝟙 _ ≫ 𝟙 (m.down ⊙ᵣ d.down)
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _)
  inv_hom_id := BimoduleFunctor.hom_ext (by ext m; exact Category.id_comp _)

/-- Reading bimodule endofunctors on the copy is monoidal. -/
instance : M.uliftEnd.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := M.uliftEndUnitIso
      μIso := fun F G => M.uliftEndTensorIso F G
      μIso_hom_natural_left := fun {F F'} η G => BimoduleFunctor.hom_ext (by
        ext m
        change G.toFunctor.map (η.1.app m.down) ≫ 𝟙 _ = 𝟙 _ ≫ G.toFunctor.map (η.1.app m.down)
        simp)
      μIso_hom_natural_right := fun {G G'} F η => BimoduleFunctor.hom_ext (by
        ext m
        change η.1.app (F.toFunctor.obj m.down) ≫ 𝟙 _ = 𝟙 _ ≫ η.1.app (F.toFunctor.obj m.down)
        simp)
      associativity := fun F G H => BimoduleFunctor.hom_ext (by
        ext m
        change H.toFunctor.map (𝟙 (G.toFunctor.obj (F.toFunctor.obj m.down))) ≫ 𝟙 _ ≫ 𝟙 _ =
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 (F.toFunctor.obj m.down) = F.toFunctor.map (𝟙 m.down) ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      right_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 (F.toFunctor.obj m.down) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp) }

end FinBimodCat

end TensorCat
