import Canon.TensorCat.Unitary

/-!
# Daggers and unitary fusion categories: first consequences

The dagger of a `ℂ`-linear category fixes identities, is a bijection of morphism spaces and
sends isomorphisms to isomorphisms.  In a unitary fusion category it commutes with whiskering,
the positivity law holds on both sides, and the inverses of the structural isomorphisms are
their daggers; in a unitary braided fusion category the same holds for the braiding.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

theorem dagger_id (X : C) : dagger (𝟙 X) = 𝟙 X := by
  have h := dagger_comp (dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, dagger_dagger, Category.comp_id] at h
  exact h.symm

theorem dagger_smul (c : ℂ) {X Y : C} (f : X ⟶ Y) :
    dagger (c • f) = starRingEnd ℂ c • dagger f :=
  map_smulₛₗ dagger c f

theorem dagger_eq_zero_iff {X Y : C} (f : X ⟶ Y) : dagger f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← dagger_dagger f, h, map_zero]
  · intro h
    rw [h, map_zero]

theorem dagger_bijective (X Y : C) : Function.Bijective (dagger : (X ⟶ Y) → (Y ⟶ X)) :=
  ⟨fun f g h => by rw [← dagger_dagger f, h, dagger_dagger],
    fun g => ⟨dagger g, dagger_dagger g⟩⟩

theorem dagger_hom_comp_dagger_inv {X Y : C} (e : X ≅ Y) :
    dagger e.hom ≫ dagger e.inv = 𝟙 Y := by
  rw [← dagger_comp, e.inv_hom_id, dagger_id]

theorem dagger_inv_comp_dagger_hom {X Y : C} (e : X ≅ Y) :
    dagger e.inv ≫ dagger e.hom = 𝟙 X := by
  rw [← dagger_comp, e.hom_inv_id, dagger_id]

/-- The dagger of an isomorphism is an isomorphism, with inverse the dagger of the inverse. -/
@[simps]
def daggerIso {X Y : C} (e : X ≅ Y) : Y ≅ X where
  hom := dagger e.hom
  inv := dagger e.inv
  hom_inv_id := dagger_hom_comp_dagger_inv e
  inv_hom_id := dagger_inv_comp_dagger_hom e

/-- If the dagger of an isomorphism is its inverse, the dagger of the inverse is the
isomorphism. -/
theorem dagger_inv_of_dagger_hom {X Y : C} (e : X ≅ Y) (h : dagger e.hom = e.inv) :
    dagger e.inv = e.hom := by
  rw [← h, dagger_dagger]

end DaggerCategory

open DaggerCategory

namespace IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

theorem eq_zero_of_comp_dagger_self {X Y : C} (f : X ⟶ Y) (h : f ≫ dagger f = 0) : f = 0 := by
  have h' : dagger (dagger f) ≫ dagger f = 0 := by rw [dagger_dagger, h]
  exact (dagger_eq_zero_iff f).1 (eq_zero_of_dagger_comp_self (dagger f) h')

theorem dagger_comp_self_eq_zero_iff {X Y : C} (f : X ⟶ Y) : dagger f ≫ f = 0 ↔ f = 0 :=
  ⟨eq_zero_of_dagger_comp_self f, fun h => by rw [h, Limits.comp_zero]⟩

theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, dagger_tensorHom, dagger_id, id_tensorHom]

theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : dagger (f ▷ Z) = dagger f ▷ Z := by
  rw [← tensorHom_id, dagger_tensorHom, dagger_id, tensorHom_id]

theorem dagger_associator_inv (X Y Z : C) : dagger (α_ X Y Z).inv = (α_ X Y Z).hom :=
  dagger_inv_of_dagger_hom _ (dagger_associator X Y Z)

theorem dagger_leftUnitor_inv (X : C) : dagger (λ_ X).inv = (λ_ X).hom :=
  dagger_inv_of_dagger_hom _ (dagger_leftUnitor X)

theorem dagger_rightUnitor_inv (X : C) : dagger (ρ_ X).inv = (ρ_ X).hom :=
  dagger_inv_of_dagger_hom _ (dagger_rightUnitor X)

end IsUnitaryFusion

namespace IsUnitaryBraidedFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]

theorem dagger_braiding_inv (X Y : C) : dagger (β_ X Y).inv = (β_ X Y).hom :=
  dagger_inv_of_dagger_hom _ (dagger_braiding X Y)

/-- The dagger of a double braiding is the inverse double braiding. -/
theorem dagger_braiding_comp_braiding (X Y : C) :
    dagger ((β_ X Y).hom ≫ (β_ Y X).hom) = (β_ Y X).inv ≫ (β_ X Y).inv := by
  rw [dagger_comp, dagger_braiding, dagger_braiding]

end IsUnitaryBraidedFusion

theorem isUnitaryModular_iff {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] :
    IsUnitaryModular C ↔ IsUnitaryBraidedFusion C ∧ HasTrivialMugerCenter C :=
  ⟨fun h => ⟨h.toIsUnitaryBraidedFusion, h.hasTrivialMugerCenter⟩,
    fun h => { h.1 with hasTrivialMugerCenter := h.2 }⟩

end TensorCat
