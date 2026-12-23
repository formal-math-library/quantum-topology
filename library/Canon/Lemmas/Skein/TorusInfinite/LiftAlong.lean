import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Lifts of monoidal functors along fully faithful ones

Let `R : D ⥤ E` be a fully faithful monoidal functor and `S : C ⥤ E` a monoidal functor whose
values are isomorphic to values of `R`. Then `S` lifts to a monoidal functor `C ⥤ D`, braided if
`R` and `S` are.

## Main definitions

* `CategoryTheory.Functor.liftAlong`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category C] [Category D] [Category E] (R : D ⥤ E) [R.Full] [R.Faithful]
  (S : C ⥤ E) {obj : C → D} (iso : ∀ X, R.obj (obj X) ≅ S.obj X)

/-- The lift of a morphism. -/
noncomputable def liftMap {X Y : C} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  R.preimage ((iso _).hom ≫ S.map f ≫ (iso _).inv)

omit [R.Faithful] in
@[simp]
theorem map_liftMap {X Y : C} (f : X ⟶ Y) :
    R.map (liftMap R S iso f) = (iso X).hom ≫ S.map f ≫ (iso Y).inv :=
  R.map_preimage _

/-- The lift of a functor along a fully faithful one, for given lifts of the objects. -/
noncomputable def liftAlong : C ⥤ D where
  obj := obj
  map := liftMap R S iso
  map_id X := R.map_injective (by simp)
  map_comp f g := R.map_injective (by simp)

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [R.Monoidal] [S.Monoidal]

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The comparison of tensor products of the lift. -/
noncomputable def liftμ (X Y : C) : obj X ⊗ obj Y ≅ obj (X ⊗ Y) :=
  R.preimageIso ((μIso R _ _).symm ≪≫ (iso X ⊗ᵢ iso Y) ≪≫ μIso S X Y ≪≫ (iso _).symm)

@[simp]
theorem map_liftμ_hom (X Y : C) : R.map (liftμ R S iso X Y).hom =
    δ R _ _ ≫ ((iso X).hom ⊗ₘ (iso Y).hom) ≫ μ S X Y ≫ (iso (X ⊗ Y)).inv :=
  R.map_preimage _

/-- The comparison of units of the lift. -/
noncomputable def liftε : 𝟙_ D ≅ obj (𝟙_ C) :=
  R.preimageIso ((εIso R).symm ≪≫ εIso S ≪≫ (iso _).symm)

@[simp]
theorem map_liftε_hom : R.map (liftε R S iso).hom = η R ≫ ε S ≫ (iso (𝟙_ C)).inv :=
  R.map_preimage _

theorem liftMap_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    liftMap R S iso f ▷ obj Z ≫ (liftμ R S iso Y Z).hom =
      (liftμ R S iso X Z).hom ≫ liftMap R S iso (f ▷ Z) := by
  have h : ((iso X).hom ≫ S.map f ≫ (iso Y).inv) ▷ R.obj (obj Z) ≫
      ((iso Y).hom ⊗ₘ (iso Z).hom) = ((iso X).hom ⊗ₘ (iso Z).hom) ≫ S.map f ▷ S.obj Z := by
    simp [← tensorHom_id]
  refine R.map_injective ?_
  simp only [R.map_comp, map_liftμ_hom, map_liftMap, Functor.Monoidal.map_whiskerRight R,
    Category.assoc, μ_δ_assoc, reassoc_of% h, Iso.inv_hom_id_assoc]
  rw [μ_natural_left_assoc]

theorem whiskerLeft_liftMap {X Y : C} (Z : C) (f : X ⟶ Y) :
    obj Z ◁ liftMap R S iso f ≫ (liftμ R S iso Z Y).hom =
      (liftμ R S iso Z X).hom ≫ liftMap R S iso (Z ◁ f) := by
  have h : R.obj (obj Z) ◁ ((iso X).hom ≫ S.map f ≫ (iso Y).inv) ≫
      ((iso Z).hom ⊗ₘ (iso Y).hom) = ((iso Z).hom ⊗ₘ (iso X).hom) ≫ S.obj Z ◁ S.map f := by
    simp [← id_tensorHom]
  refine R.map_injective ?_
  simp only [R.map_comp, map_liftμ_hom, map_liftMap, Functor.Monoidal.map_whiskerLeft R,
    Category.assoc, μ_δ_assoc, reassoc_of% h, Iso.inv_hom_id_assoc]
  rw [μ_natural_right_assoc]

theorem liftμ_associativity (X Y Z : C) :
    (liftμ R S iso X Y).hom ▷ obj Z ≫ (liftμ R S iso (X ⊗ Y) Z).hom ≫
        liftMap R S iso (α_ X Y Z).hom =
      (α_ (obj X) (obj Y) (obj Z)).hom ≫ obj X ◁ (liftμ R S iso Y Z).hom ≫
        (liftμ R S iso X (Y ⊗ Z)).hom := by
  have h₁ : (δ R (obj X) (obj Y) ≫ ((iso X).hom ⊗ₘ (iso Y).hom) ≫ μ S X Y ≫
      (iso (X ⊗ Y)).inv) ▷ R.obj (obj Z) ≫ ((iso (X ⊗ Y)).hom ⊗ₘ (iso Z).hom) =
        δ R (obj X) (obj Y) ▷ R.obj (obj Z) ≫
          (((iso X).hom ⊗ₘ (iso Y).hom) ⊗ₘ (iso Z).hom) ≫ μ S X Y ▷ S.obj Z := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  have h₂ : R.obj (obj X) ◁ (δ R (obj Y) (obj Z) ≫ ((iso Y).hom ⊗ₘ (iso Z).hom) ≫ μ S Y Z ≫
      (iso (Y ⊗ Z)).inv) ≫ ((iso X).hom ⊗ₘ (iso (Y ⊗ Z)).hom) =
        R.obj (obj X) ◁ δ R (obj Y) (obj Z) ≫
          ((iso X).hom ⊗ₘ (iso Y).hom ⊗ₘ (iso Z).hom) ≫ S.obj X ◁ μ S Y Z := by
    simp [← id_tensorHom]
  refine R.map_injective ?_
  simp only [R.map_comp, map_liftμ_hom, map_liftMap, Functor.Monoidal.map_whiskerLeft R,
    Functor.Monoidal.map_whiskerRight R, Category.assoc, μ_δ_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% h₁, reassoc_of% h₂]
  rw [LaxMonoidal.associativity_assoc, associator_naturality_assoc,
    OplaxMonoidal.associativity_assoc]

theorem liftε_left_unitality (X : C) : (λ_ (obj X)).hom =
    (liftε R S iso).hom ▷ obj X ≫ (liftμ R S iso (𝟙_ C) X).hom ≫
      liftMap R S iso (λ_ X).hom := by
  have h : (η R ≫ ε S ≫ (iso (𝟙_ C)).inv) ▷ R.obj (obj X) ≫
      ((iso (𝟙_ C)).hom ⊗ₘ (iso X).hom) =
        η R ▷ R.obj (obj X) ≫ 𝟙_ E ◁ (iso X).hom ≫ ε S ▷ S.obj X := by
    simp [← tensorHom_id, ← id_tensorHom]
  refine R.map_injective ?_
  simp only [R.map_comp, map_liftμ_hom, map_liftε_hom, map_liftMap,
    Functor.Monoidal.map_whiskerRight R, Category.assoc, μ_δ_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% h]
  rw [← LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id, OplaxMonoidal.left_unitality_hom]

theorem liftε_right_unitality (X : C) : (ρ_ (obj X)).hom =
    obj X ◁ (liftε R S iso).hom ≫ (liftμ R S iso X (𝟙_ C)).hom ≫
      liftMap R S iso (ρ_ X).hom := by
  have h : R.obj (obj X) ◁ (η R ≫ ε S ≫ (iso (𝟙_ C)).inv) ≫
      ((iso X).hom ⊗ₘ (iso (𝟙_ C)).hom) =
        R.obj (obj X) ◁ η R ≫ (iso X).hom ▷ 𝟙_ E ≫ S.obj X ◁ ε S := by
    simp [← tensorHom_id, ← id_tensorHom]
  refine R.map_injective ?_
  simp only [R.map_comp, map_liftμ_hom, map_liftε_hom, map_liftMap,
    Functor.Monoidal.map_whiskerLeft R, Category.assoc, μ_δ_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% h]
  rw [← LaxMonoidal.right_unitality_assoc, rightUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id, OplaxMonoidal.right_unitality_hom]

/-- The lift of a monoidal functor along a fully faithful monoidal functor is monoidal. -/
noncomputable instance liftAlongMonoidal : (liftAlong R S iso).Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := liftε R S iso
      μIso := liftμ R S iso
      μIso_hom_natural_left := liftMap_whiskerRight R S iso
      μIso_hom_natural_right := whiskerLeft_liftMap R S iso
      associativity := liftμ_associativity R S iso
      left_unitality := liftε_left_unitality R S iso
      right_unitality := liftε_right_unitality R S iso }

/-- The lift of a braided functor along a fully faithful braided functor is braided. -/
noncomputable instance liftAlongBraided [BraidedCategory C] [BraidedCategory D]
    [BraidedCategory E] (R : D ⥤ E) [R.Full] [R.Faithful] [R.Braided] (S : C ⥤ E) [S.Braided]
    {obj : C → D} (iso : ∀ X, R.obj (obj X) ≅ S.obj X) : (liftAlong R S iso).Braided where
  braided X Y := by
    change (liftμ R S iso X Y).hom ≫ liftMap R S iso (β_ X Y).hom =
      (β_ (obj X) (obj Y)).hom ≫ (liftμ R S iso Y X).hom
    refine R.map_injective ?_
    simp only [R.map_comp, map_liftμ_hom, map_liftMap, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_braiding R, μ_δ_assoc]
    rw [Functor.LaxBraided.braided_assoc, BraidedCategory.braiding_naturality_assoc]

end CategoryTheory.Functor
