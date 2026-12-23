/-
The Drinfeld centre of the monoidal opposite receives the Drinfeld centre with the reversed
braiding.
-/
import Canon.Lemmas.TensorCat.WittRelation.CenterMop

/-!
# From the centre to the centre of the monoidal opposite

`TensorCat.DrinfeldCenter.toMop C` keeps objects and morphisms and inverts the half-braidings.
With the identity followed by the inverse braiding as tensorator,
`toMop X ⊗ toMop Y = Y ⊗ X ⟶ X ⊗ Y`, it is monoidal
(`TensorCat.DrinfeldCenter.toMopInvCore`) and carries the inverse braiding to the braiding
(`TensorCat.DrinfeldCenter.toMopInvTensorIso_braiding`).
-/

noncomputable section

universe v u

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensorator: the identity of the underlying object followed by the inverse braiding. -/
def toMopInvTensorIso (X Y : DrinfeldCenter C) :
    (toMop C).obj X ⊗ (toMop C).obj Y ≅ (toMop C).obj (X ⊗ Y) :=
  toMopTensorIso X Y ≪≫ (toMop C).mapIso (β_ X Y).symm

/-- The tensorator is natural in the first variable. -/
theorem toMopInvTensorIso_natural_left {X Y : DrinfeldCenter C} (f : X ⟶ Y)
    (X' : DrinfeldCenter C) :
    (toMop C).map f ▷ (toMop C).obj X' ≫ (toMopInvTensorIso Y X').hom =
      (toMopInvTensorIso X X').hom ≫ (toMop C).map (f ▷ X') := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).obj X' ◁ (forget C).map f ≫ 𝟙 _ ≫ (forget C).map (β_ Y X').inv =
    (𝟙 _ ≫ (forget C).map (β_ X X').inv) ≫ (forget C).map f ▷ (forget C).obj X'
  erw [Category.id_comp, Category.id_comp]
  exact congrArg (fun t => (forget C).map t)
    (BraidedCategory.braiding_inv_naturality_right X' f)

/-- The tensorator is natural in the second variable. -/
theorem toMopInvTensorIso_natural_right {X Y : DrinfeldCenter C} (X' : DrinfeldCenter C)
    (f : X ⟶ Y) :
    (toMop C).obj X' ◁ (toMop C).map f ≫ (toMopInvTensorIso X' Y).hom =
      (toMopInvTensorIso X' X).hom ≫ (toMop C).map (X' ◁ f) := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).map f ▷ (forget C).obj X' ≫ 𝟙 _ ≫ (forget C).map (β_ X' Y).inv =
    (𝟙 _ ≫ (forget C).map (β_ X' X).inv) ≫ (forget C).obj X' ◁ (forget C).map f
  erw [Category.id_comp, Category.id_comp]
  exact congrArg (fun t => (forget C).map t)
    (BraidedCategory.braiding_inv_naturality_left f X')

/-- The tensorator is associative. -/
theorem toMopInvTensorIso_associativity (X Y Z : DrinfeldCenter C) :
    (toMopInvTensorIso X Y).hom ▷ (toMop C).obj Z ≫ (toMopInvTensorIso (X ⊗ Y) Z).hom ≫
        (toMop C).map (α_ X Y Z).hom =
      (α_ ((toMop C).obj X) ((toMop C).obj Y) ((toMop C).obj Z)).hom ≫
        (toMop C).obj X ◁ (toMopInvTensorIso Y Z).hom ≫
          (toMopInvTensorIso X (Y ⊗ Z)).hom := hom_ext <| by
  apply MonoidalOpposite.hom_ext
  change (forget C).obj Z ◁ (𝟙 ((forget C).obj Y ⊗ (forget C).obj X) ≫
        (forget C).map (β_ X Y).inv) ≫
      (𝟙 ((forget C).obj Z ⊗ (forget C).obj X ⊗ (forget C).obj Y) ≫
        (forget C).map (β_ (X ⊗ Y) Z).inv) ≫
        (α_ ((forget C).obj X) ((forget C).obj Y) ((forget C).obj Z)).hom =
    (α_ ((forget C).obj Z) ((forget C).obj Y) ((forget C).obj X)).inv ≫
      (𝟙 ((forget C).obj Z ⊗ (forget C).obj Y) ≫ (forget C).map (β_ Y Z).inv) ▷
          (forget C).obj X ≫
        𝟙 (((forget C).obj Y ⊗ (forget C).obj Z) ⊗ (forget C).obj X) ≫
          (forget C).map (β_ X (Y ⊗ Z)).inv
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  erw [Category.id_comp]
  have h : Z ◁ (β_ X Y).inv ≫ (β_ (X ⊗ Y) Z).inv ≫ (α_ X Y Z).hom =
      (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X ≫ (β_ X (Y ⊗ Z)).inv :=
    @braiding_reverse_associativity (DrinfeldCenter C) _ _ (reverseBraiding _) X Y Z
  have key := congrArg (fun t => (forget C).map t) h
  simp only [Functor.map_comp, forget_map_associator_inv, forget_map_associator_hom,
    forget_map_whiskerLeft, forget_map_whiskerRight] at key
  exact key

/-- The tensorator is unital on the left. -/
theorem toMopInvTensorIso_left_unitality (X : DrinfeldCenter C) :
    (λ_ ((toMop C).obj X)).hom = revToMopUnitIso.hom ▷ (toMop C).obj X ≫
      (toMopInvTensorIso (𝟙_ (DrinfeldCenter C)) X).hom ≫ (toMop C).map (λ_ X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (ρ_ ((forget C).obj X)).hom = (forget C).obj X ◁ 𝟙 (𝟙_ C) ≫
      (𝟙 ((forget C).obj X ⊗ 𝟙_ C) ≫ (forget C).map (β_ (𝟙_ (DrinfeldCenter C)) X).inv) ≫
        (λ_ ((forget C).obj X)).hom
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact congrArg (fun f => (forget C).map f)
      (@braiding_leftUnitor (DrinfeldCenter C) _ _ (reverseBraiding _) X).symm

/-- The tensorator is unital on the right. -/
theorem toMopInvTensorIso_right_unitality (X : DrinfeldCenter C) :
    (ρ_ ((toMop C).obj X)).hom = (toMop C).obj X ◁ revToMopUnitIso.hom ≫
      (toMopInvTensorIso X (𝟙_ (DrinfeldCenter C))).hom ≫ (toMop C).map (ρ_ X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (λ_ ((forget C).obj X)).hom = 𝟙 (𝟙_ C) ▷ (forget C).obj X ≫
      (𝟙 (𝟙_ C ⊗ (forget C).obj X) ≫ (forget C).map (β_ X (𝟙_ (DrinfeldCenter C))).inv) ≫
          (ρ_ ((forget C).obj X)).hom
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    erw [Category.id_comp]
    exact congrArg (fun f => (forget C).map f)
      (@braiding_rightUnitor (DrinfeldCenter C) _ _ (reverseBraiding _) X).symm

/-- The tensorator carries the inverse braiding to the braiding. -/
theorem toMopInvTensorIso_braiding (X Y : DrinfeldCenter C) :
    (toMopInvTensorIso X Y).hom ≫ (toMop C).map (β_ Y X).inv =
      (β_ ((toMop C).obj X) ((toMop C).obj Y)).hom ≫ (toMopInvTensorIso Y X).hom :=
  hom_ext <| by
    apply MonoidalOpposite.hom_ext
    change (𝟙 ((forget C).obj Y ⊗ (forget C).obj X) ≫ (forget C).map (β_ X Y).inv) ≫
        (forget C).map (β_ Y X).inv =
      (halfBraiding X ((forget C).obj Y)).inv ≫ 𝟙 ((forget C).obj X ⊗ (forget C).obj Y) ≫
        (forget C).map (β_ Y X).inv
    erw [Category.id_comp, Category.id_comp]
    congr 1
    have h : (halfBraiding X ((forget C).obj Y)).hom ≫ (forget C).map (β_ X Y).inv = 𝟙 _ :=
      ((forget C).mapIso (β_ X Y)).hom_inv_id
    exact (Iso.inv_ext h).symm

variable (C) in
/-- The monoidal structure of the functor. -/
def toMopInvCore : (toMop C).CoreMonoidal where
  εIso := revToMopUnitIso
  μIso X Y := toMopInvTensorIso (C := C) X Y
  μIso_hom_natural_left f X' := toMopInvTensorIso_natural_left (C := C) f X'
  μIso_hom_natural_right X' f := toMopInvTensorIso_natural_right (C := C) X' f
  associativity X Y Z := toMopInvTensorIso_associativity (C := C) X Y Z
  left_unitality X := toMopInvTensorIso_left_unitality (C := C) X
  right_unitality X := toMopInvTensorIso_right_unitality (C := C) X

end TensorCat.DrinfeldCenter
