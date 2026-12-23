import Canon.Lemmas.Ocneanu.Constraint
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Pullback of constraints along a fully faithful functor

Let `F : C ⥤ D` be a fully faithful functor between monoidal categories with isomorphisms
`μ X Y : F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in `X` and `Y`, and an isomorphism `ε : 𝟙 ≅ F 𝟙`.
The associativity and unit constraints of `D`, conjugated by `μ` and `ε`, are the images under
`F` of unique isomorphisms of `C`.  These are constraints on the tensor product of `C`, and `F`
is a monoidal functor from `C` with these constraints to `D`, with the structure isomorphisms
`μ` and `ε`.  The laws are those of `CategoryTheory.Monoidal.induced`.

## Main definitions

* `TensorCat.Ocneanu.Constraint.pullback F hμ ε`: the pulled back constraints on `C`.
* `TensorCat.Ocneanu.Constraint.pullbackCoreMonoidal F hμ ε`: the monoidal structure of `F` on
  `C` with the pulled back constraints.

## Main results

* `TensorCat.Ocneanu.exists_constraint_of_fullyFaithful`: the tensor product of `C` carries
  constraints for which `F` is a monoidal functor.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe v u

section Pullback

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.Full] [F.Faithful]
  (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) (ε : 𝟙_ D ≅ F.obj (𝟙_ C))

/-- The tensor product, the whiskerings and the unit object of `C` with the associativity and
unit isomorphisms that a fully faithful functor `F` to a monoidal category pulls back along
isomorphisms `μ X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` and `ε : 𝟙 ≅ F 𝟙`. -/
noncomputable abbrev pullbackStruct : MonoidalCategoryStruct C where
  tensorObj X Y := X ⊗ Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := f ⊗ₘ g
  tensorUnit := 𝟙_ C
  associator X Y Z := F.preimageIso
    (((μ (X ⊗ Y) Z).symm ≪≫ ((μ X Y).symm ⊗ᵢ Iso.refl (F.obj Z))) ≪≫
      α_ (F.obj X) (F.obj Y) (F.obj Z) ≪≫ ((Iso.refl (F.obj X) ⊗ᵢ μ Y Z) ≪≫ μ X (Y ⊗ Z)))
  leftUnitor X := F.preimageIso
    (((μ (𝟙_ C) X).symm ≪≫ (ε.symm ⊗ᵢ Iso.refl (F.obj X))) ≪≫ λ_ (F.obj X))
  rightUnitor X := F.preimageIso
    (((μ X (𝟙_ C)).symm ≪≫ (Iso.refl (F.obj X) ⊗ᵢ ε.symm)) ≪≫ ρ_ (F.obj X))

variable {μ}
  (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (F.map f ⊗ₘ F.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (f ⊗ₘ g))

/-- The functor `F` carries the operations of `pullbackStruct F μ ε` to those of the target
category, up to the isomorphisms `μ` and `ε`. -/
noncomputable def pullbackData :
    @Monoidal.InducingFunctorData D _ _ C _ (pullbackStruct F μ ε) F :=
  letI := pullbackStruct F μ ε
  { μIso := μ
    εIso := ε
    tensorHom_eq := fun f g => by
      rw [hμ f g, Iso.inv_hom_id_assoc]
      rfl
    whiskerLeft_eq := fun X _ _ f => by
      have h := hμ (𝟙 X) f
      simp only [F.map_id, id_tensorHom] at h
      rw [h, Iso.inv_hom_id_assoc]
      rfl
    whiskerRight_eq := fun f Y => by
      have h := hμ f (𝟙 Y)
      simp only [F.map_id, tensorHom_id] at h
      rw [h, Iso.inv_hom_id_assoc]
      rfl
    associator_eq := fun _ _ _ => F.map_preimage _
    leftUnitor_eq := fun _ => F.map_preimage _
    rightUnitor_eq := fun _ => F.map_preimage _ }

/-- The monoidal category with the tensor product of `C` and the pulled back constraints. -/
noncomputable abbrev pullbackMonoidalCategory : MonoidalCategory C :=
  @Monoidal.induced D _ _ C _ (pullbackStruct F μ ε) F _ (pullbackData F ε hμ)

/-- The associativity and unit constraints on the tensor product of `C` that a fully faithful
functor `F` to a monoidal category pulls back along natural isomorphisms
`μ X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` and an isomorphism `ε : 𝟙 ≅ F 𝟙`.  The associativity
constraint is the isomorphism that `F` carries to
`F ((X ⊗ Y) ⊗ Z) ≅ (F X ⊗ F Y) ⊗ F Z ≅ F X ⊗ (F Y ⊗ F Z) ≅ F (X ⊗ (Y ⊗ Z))`, and the unit
constraints are those that `F` carries to `F (𝟙 ⊗ X) ≅ 𝟙 ⊗ F X ≅ F X` and
`F (X ⊗ 𝟙) ≅ F X ⊗ 𝟙 ≅ F X`. -/
noncomputable def Constraint.pullback : Constraint C where
  assoc X Y Z := (pullbackStruct F μ ε).associator X Y Z
  leftUnitor X := (pullbackStruct F μ ε).leftUnitor X
  rightUnitor X := (pullbackStruct F μ ε).rightUnitor X
  assoc_naturality f₁ f₂ f₃ := (pullbackMonoidalCategory F ε hμ).associator_naturality f₁ f₂ f₃
  leftUnitor_naturality f := (pullbackMonoidalCategory F ε hμ).leftUnitor_naturality f
  rightUnitor_naturality f := (pullbackMonoidalCategory F ε hμ).rightUnitor_naturality f
  pentagon W X Y Z := (pullbackMonoidalCategory F ε hμ).pentagon W X Y Z
  triangle X Y := (pullbackMonoidalCategory F ε hμ).triangle X Y

/-- The functor `F` is monoidal from `C` with the pulled back constraints to the target
category, with the structure isomorphisms `μ` and `ε`. -/
noncomputable def Constraint.pullbackCoreMonoidal :
    Functor.CoreMonoidal (show Twisted (Constraint.pullback F ε hμ) ⥤ D from F) :=
  @Monoidal.fromInducedCoreMonoidal D _ _ C _ (pullbackStruct F μ ε) F _ (pullbackData F ε hμ)

end Pullback

/-- **Pullback of constraints.**  Let `F : C ⥤ D` be a fully faithful functor between monoidal
categories with isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in `X` and `Y`, and an
isomorphism `𝟙 ≅ F 𝟙`.  Then the tensor product of `C` carries constraints for which `F` is a
monoidal functor. -/
theorem exists_constraint_of_fullyFaithful {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u} [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.Full] [F.Faithful]
    (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (f ⊗ₘ g))
    (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) :
    ∃ x : Constraint C, Nonempty (Functor.Monoidal (show Twisted x ⥤ D from F)) :=
  ⟨Constraint.pullback F ε hμ, ⟨(Constraint.pullbackCoreMonoidal F ε hμ).toMonoidal⟩⟩

end TensorCat.Ocneanu
