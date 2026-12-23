/-
Isomorphisms between threefold composites, tensored with an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells

/-!
# Threefold composites tensored with an object

Tensoring an isomorphism between threefold composites with an object is its image under the action
of the monoidal bicategory on itself.

* `FarTopology.Fusion.mapIso3_symm`: the image of an inverse.
* `FarTopology.Fusion.tensorRightIso3_eq`: with an object on the right.
* `FarTopology.Fusion.tensorLeftIso3_eq`: with an object on the left.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction
open ModuleTwoCategory (regular)

/-- The image of an inverse. -/
theorem mapIso3_symm {C D : Type*} [Bicategory C] [Bicategory D] (G : C ⥤ᵖ D) {a b c d b' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (e : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') : mapIso3 G e.symm = (mapIso3 G e).symm := by
  ext
  simp only [mapIso3, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- A whiskered image of a 2-morphism. -/
theorem whiskerLeft_map₂ {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {p q r : C}
    (f : p ⟶ q) {g g' : q ⟶ r} (η : g ⟶ g') :
    T.map f ◁ T.map₂ η = (T.mapComp f g).inv ≫ T.map₂ (f ◁ η) ≫ (T.mapComp f g').hom := by
  simp [Pseudofunctor.map₂_whisker_left]

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}

/-- A triple of cells tensored with an object on the right. -/
theorem tensorRightIso3_eq {a b c d b' c' : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (Z : B) :
    MB.tensorRightIso3 e Z = mapIso3 ((regular MB).freePseudofunctor Z) e := by
  have hinv : ∀ {p q r : B} (f : p ⟶ q) (g : q ⟶ r),
      (((regular MB).freePseudofunctor Z).mapComp f g).inv =
        (MB.tensor.mapComp (f ×ₘ 𝟙 Z) (g ×ₘ 𝟙 Z)).inv ≫
          MB.tensor.map₂ (f := (f ≫ g) ×ₘ (𝟙 Z ≫ 𝟙 Z)) (g := (f ≫ g) ×ₘ 𝟙 Z)
            (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 Z)).hom) := fun f g => rfl
  let F := (regular MB).freePseudofunctor Z
  ext
  change _ = (F.map x₁ ◁ (F.mapComp x₂ x₃).inv ≫ (F.mapComp x₁ (x₂ ≫ x₃)).inv) ≫ F.map₂ e.hom ≫
    (F.mapComp y₁ (y₂ ≫ y₃)).hom ≫ F.map y₁ ◁ (F.mapComp y₂ y₃).hom
  simp only [F, hinv, ModuleTwoCategory.freePseudofunctor_mapComp,
    ModuleTwoCategory.freePseudofunctor_map₂]
  change _ = (MB.tensor.map (x₁ ×ₘ 𝟙 Z) ◁ ((MB.tensor.mapComp (x₂ ×ₘ 𝟙 Z) (x₃ ×ₘ 𝟙 Z)).inv ≫
      MB.tensor.map₂ (f := (x₂ ≫ x₃) ×ₘ (𝟙 Z ≫ 𝟙 Z)) (g := (x₂ ≫ x₃) ×ₘ 𝟙 Z)
        (𝟙 (x₂ ≫ x₃) ×ₘ (λ_ (𝟙 Z)).hom)) ≫ _) ≫ MB.tensor.map₂ _ ≫
    (MB.tensor.map₂ _ ≫ (MB.tensor.mapComp _ _).hom) ≫ MB.tensor.map (y₁ ×ₘ 𝟙 Z) ◁
      (MB.tensor.map₂ (f := (y₂ ≫ y₃) ×ₘ 𝟙 Z) (g := (y₂ ≫ y₃) ×ₘ (𝟙 Z ≫ 𝟙 Z))
        (𝟙 (y₂ ≫ y₃) ×ₘ (λ_ (𝟙 Z)).inv) ≫
      (MB.tensor.mapComp (y₂ ×ₘ 𝟙 Z) (y₃ ×ₘ 𝟙 Z)).hom)
  simp [TensorAssociator.tensorRightIso3, tensorator, TensorAssociator.tensorHomIso,
    whiskerLeft_map₂, ← PrelaxFunctor.map₂_comp_assoc, unitors_equal,
    -Pseudofunctor.map₂_whisker_left]

/-- A triple of cells tensored with an object on the left. -/
theorem tensorLeftIso3_eq (X : B) {a b c d b' c' : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    MB.tensorLeftIso3 X e = mapIso3 ((regular MB).actBy X) e := by
  let F := (regular MB).actBy X
  have hinv : ∀ {p q r : B} (f : p ⟶ q) (g : q ⟶ r), (F.mapComp f g).inv =
        (MB.tensor.mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).inv ≫
          MB.tensor.map₂ (f := (𝟙 X ≫ 𝟙 X) ×ₘ (f ≫ g)) (g := 𝟙 X ×ₘ (f ≫ g))
            ((ρ_ (𝟙 X)).hom ×ₘ 𝟙 (f ≫ g)) := fun f g => rfl
  have hhom : ∀ {p q r : B} (f : p ⟶ q) (g : q ⟶ r), (F.mapComp f g).hom =
      MB.tensor.map₂ (f := 𝟙 X ×ₘ (f ≫ g)) (g := (𝟙 X ≫ 𝟙 X) ×ₘ (f ≫ g))
          ((ρ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ≫
        (MB.tensor.mapComp (𝟙 X ×ₘ f) (𝟙 X ×ₘ g)).hom := fun f g => rfl
  ext
  change _ = (F.map x₁ ◁ (F.mapComp x₂ x₃).inv ≫ (F.mapComp x₁ (x₂ ≫ x₃)).inv) ≫ F.map₂ e.hom ≫
    (F.mapComp y₁ (y₂ ≫ y₃)).hom ≫ F.map y₁ ◁ (F.mapComp y₂ y₃).hom
  simp only [hinv, hhom]
  change _ = (MB.tensor.map (𝟙 X ×ₘ x₁) ◁ ((MB.tensor.mapComp (𝟙 X ×ₘ x₂) (𝟙 X ×ₘ x₃)).inv ≫
      MB.tensor.map₂ (f := (𝟙 X ≫ 𝟙 X) ×ₘ (x₂ ≫ x₃)) (g := 𝟙 X ×ₘ (x₂ ≫ x₃))
        ((ρ_ (𝟙 X)).hom ×ₘ 𝟙 (x₂ ≫ x₃))) ≫ _) ≫ MB.tensor.map₂ (𝟙 (𝟙 X) ×ₘ e.hom) ≫
    (MB.tensor.map₂ _ ≫ (MB.tensor.mapComp _ _).hom) ≫ MB.tensor.map (𝟙 X ×ₘ y₁) ◁
      (MB.tensor.map₂ (f := 𝟙 X ×ₘ (y₂ ≫ y₃)) (g := (𝟙 X ≫ 𝟙 X) ×ₘ (y₂ ≫ y₃))
        ((ρ_ (𝟙 X)).inv ×ₘ 𝟙 (y₂ ≫ y₃)) ≫
      (MB.tensor.mapComp (𝟙 X ×ₘ y₂) (𝟙 X ×ₘ y₃)).hom)
  simp [TensorAssociator.tensorLeftIso3, tensorator, TensorAssociator.tensorHomIso,
    whiskerLeft_map₂, ← PrelaxFunctor.map₂_comp_assoc, -Pseudofunctor.map₂_whisker_left]

end FarTopology.Fusion

end
