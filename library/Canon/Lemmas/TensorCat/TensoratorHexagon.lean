/-
Naturality of the two composites of the associativity hexagon of a functor with tensor
isomorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The two composites of the associativity hexagon

Let `F : C ⥤ D` be a functor between monoidal categories with isomorphisms
`J X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` that are natural in `X` and `Y`. The associativity law of a
monoidal functor compares two morphisms `(F X ⊗ F Y) ⊗ F Z ⟶ F (X ⊗ (Y ⊗ Z))`: the composite
of the associator of `D` with `J Y Z` and `J X (Y ⊗ Z)`, and the composite of `J X Y` and
`J (X ⊗ Y) Z` with the image of the associator of `C`.

* `TensorCat.Tensorator.tensorHom_comp_left`, `TensorCat.Tensorator.tensorHom_comp_right`:
  both composites are natural in `X`, `Y`, `Z`.
* `TensorCat.Tensorator.hom_ext_of_sum`: for an additive `F`, two morphisms out of
  `(F X ⊗ F Y) ⊗ F Z` are equal when they agree after the images of the inclusions of the
  summands of decompositions of `X`, `Y` and `Z`.
-/

namespace TensorCat

namespace Tensorator

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : C ⥤ D}
  {J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)}

/-- The composite of the associator of the target with the tensor isomorphisms is natural in
the three objects. -/
theorem tensorHom_comp_left
    (hJ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (J X' Y').hom = (J X Y).hom ≫ F.map (f ⊗ₘ g))
    {X X' Y Y' Z Z' : C} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : Z' ⟶ Z) :
    ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom =
      ((α_ (F.obj X') (F.obj Y') (F.obj Z')).hom ≫ F.obj X' ◁ (J Y' Z').hom ≫
        (J X' (Y' ⊗ Z')).hom) ≫ F.map (f ⊗ₘ (g ⊗ₘ h)) := by
  have h1 : (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) ≫ F.obj X ◁ (J Y Z).hom =
      F.obj X' ◁ (J Y' Z').hom ≫ (F.map f ⊗ₘ F.map (g ⊗ₘ h)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hJ g h, Category.comp_id, Category.id_comp]
  rw [← Category.assoc, associator_naturality, Category.assoc, ← Category.assoc _ _ (J X _).hom,
    h1, Category.assoc, hJ f (g ⊗ₘ h)]
  simp only [Category.assoc]

/-- The composite of the tensor isomorphisms with the image of a morphism out of
`(X ⊗ Y) ⊗ Z` is natural in the three objects. -/
theorem tensorHom_comp_right
    (hJ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (J X' Y').hom = (J X Y).hom ≫ F.map (f ⊗ₘ g))
    {X X' Y Y' Z Z' T : C} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : Z' ⟶ Z) (m : (X ⊗ Y) ⊗ Z ⟶ T) :
    ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map m =
      (J X' Y').hom ▷ F.obj Z' ≫ (J (X' ⊗ Y') Z').hom ≫ F.map (((f ⊗ₘ g) ⊗ₘ h) ≫ m) := by
  have h1 : ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (J X Y).hom ▷ F.obj Z =
      (J X' Y').hom ▷ F.obj Z' ≫ (F.map (f ⊗ₘ g) ⊗ₘ F.map h) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hJ f g, Category.comp_id, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc _ _ (F.map m), hJ (f ⊗ₘ g) h,
    Category.assoc, ← F.map_comp]

omit [MonoidalCategory C] in
/-- For an additive functor `F` to a category with additive tensor product, two morphisms out
of `(F X ⊗ F Y) ⊗ F Z` are equal when they agree after the tensor products of the images of
the morphisms `t₁ i`, `t₂ j`, `t₃ l`, for families `r`, `t` with `∑ i, r i ≫ t i = 𝟙`. -/
theorem hom_ext_of_sum [Preadditive C] [Preadditive D] [MonoidalPreadditive D] [F.Additive]
    {X Y Z : C} {T : D} {n₁ n₂ n₃ : ℕ} {X' : Fin n₁ → C} {Y' : Fin n₂ → C} {Z' : Fin n₃ → C}
    {r₁ : ∀ i, X ⟶ X' i} {t₁ : ∀ i, X' i ⟶ X} (h₁ : ∑ i, r₁ i ≫ t₁ i = 𝟙 X)
    {r₂ : ∀ i, Y ⟶ Y' i} {t₂ : ∀ i, Y' i ⟶ Y} (h₂ : ∑ i, r₂ i ≫ t₂ i = 𝟙 Y)
    {r₃ : ∀ i, Z ⟶ Z' i} {t₃ : ∀ i, Z' i ⟶ Z} (h₃ : ∑ i, r₃ i ≫ t₃ i = 𝟙 Z)
    {u v : (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ⟶ T}
    (H : ∀ i j l, ((F.map (t₁ i) ⊗ₘ F.map (t₂ j)) ⊗ₘ F.map (t₃ l)) ≫ u =
      ((F.map (t₁ i) ⊗ₘ F.map (t₂ j)) ⊗ₘ F.map (t₃ l)) ≫ v) : u = v := by
  have key : ∑ i, ∑ j, ∑ l, ((F.map (r₁ i) ⊗ₘ F.map (r₂ j)) ⊗ₘ F.map (r₃ l)) ≫
      ((F.map (t₁ i) ⊗ₘ F.map (t₂ j)) ⊗ₘ F.map (t₃ l)) =
      𝟙 ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z) := by
    simp only [tensorHom_comp_tensorHom, ← F.map_comp, ← tensor_sum, ← sum_tensor,
      ← F.map_sum, h₁, h₂, h₃, F.map_id, id_tensorHom_id]
  rw [← Category.id_comp u, ← Category.id_comp v, ← key]
  simp only [Preadditive.sum_comp, Category.assoc, H]

end Tensorator

end TensorCat
