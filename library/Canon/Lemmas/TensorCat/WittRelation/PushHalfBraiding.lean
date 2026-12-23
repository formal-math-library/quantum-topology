/-
Images of half-braidings under monoidal functors.
-/
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Images of half-braidings under monoidal functors

For a monoidal functor `F : C ⥤ E` and a half-braiding `b` of an object `x` of `C`, conjugating
`F (b U)` by the tensorator gives isomorphisms `F x ⊗ F U ≅ F U ⊗ F x`.  They satisfy the laws of
a half-braiding on the objects in the image of `F`; when these objects are enough they extend to a
half-braiding of `F x`.

* `TensorCat.pushHalfBraiding F b U`: the isomorphism at the image of `U`;
* `TensorCat.pushHalfBraiding_monoidal`: its value at a product of two images;
* `TensorCat.pushHalfBraiding_tensor`, `TensorCat.pushHalfBraiding_unit`: the half-braidings of a
  tensor product and of the unit object.
-/

universe v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : Type u'} [Category.{v'} E]
  [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal]

/-- The image of a half-braiding at the image of an object: the tensorator, the image of the
half-braiding, and the inverse of the tensorator. -/
def pushHalfBraiding {x : C} (b : HalfBraiding x) (U : C) : F.obj x ⊗ F.obj U ≅ F.obj U ⊗ F.obj x :=
  Functor.Monoidal.μIso F x U ≪≫ F.mapIso (b.β U) ≪≫ (Functor.Monoidal.μIso F U x).symm

/-- The morphism of the image of a half-braiding. -/
theorem pushHalfBraiding_hom {x : C} (b : HalfBraiding x) (U : C) :
    (pushHalfBraiding F b U).hom = μ F x U ≫ F.map (b.β U).hom ≫ δ F U x :=
  rfl

/-- The image of a half-braiding followed by the tensorator. -/
theorem pushHalfBraiding_comp_μ {x : C} (b : HalfBraiding x) (U : C) :
    (pushHalfBraiding F b U).hom ≫ μ F U x = μ F x U ≫ F.map (b.β U).hom := by
  simp [pushHalfBraiding_hom]

/-- The image of a half-braiding is natural at morphisms of the image. -/
theorem pushHalfBraiding_naturality {x : C} (b : HalfBraiding x) {U U' : C} (f : U ⟶ U') :
    F.obj x ◁ F.map f ≫ (pushHalfBraiding F b U').hom =
      (pushHalfBraiding F b U).hom ≫ F.map f ▷ F.obj x := by
  simp only [pushHalfBraiding_hom, Category.assoc, μ_natural_right_assoc]
  rw [← F.map_comp_assoc, b.naturality, F.map_comp_assoc, δ_natural_left]

/-- The image of a half-braiding at the product of two images is the composite of its values
at the two factors. -/
theorem pushHalfBraiding_monoidal {x : C} (b : HalfBraiding x) (U U' : C) :
    F.obj x ◁ μ F U U' ≫ (pushHalfBraiding F b (U ⊗ U')).hom ≫ δ F U U' ▷ F.obj x =
      (α_ _ _ _).inv ≫ (pushHalfBraiding F b U).hom ▷ F.obj U' ≫ (α_ _ _ _).hom ≫
        F.obj U ◁ (pushHalfBraiding F b U').hom ≫ (α_ _ _ _).inv := by
  simp only [pushHalfBraiding_hom, b.monoidal, F.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ]
  simp

/-- A morphism that commutes with two half-braidings at an object has an image that commutes
with their images. -/
theorem pushHalfBraiding_comm {x y : C} (b : HalfBraiding x) (c : HalfBraiding y) {f : x ⟶ y}
    {U : C} (h : f ▷ U ≫ (c.β U).hom = (b.β U).hom ≫ U ◁ f) :
    F.map f ▷ F.obj U ≫ (pushHalfBraiding F c U).hom =
      (pushHalfBraiding F b U).hom ≫ F.obj U ◁ F.map f := by
  simp only [pushHalfBraiding_hom, Category.assoc, μ_natural_left_assoc]
  rw [← F.map_comp_assoc, h, F.map_comp_assoc, δ_natural_right]

/-- The image of the half-braiding of a tensor product, through the tensorator: the half-braiding
`d` of `x ⊗ y` is the composite of the half-braidings `b` of `x` and `c` of `y`. -/
theorem pushHalfBraiding_tensor {x y : C} (b : HalfBraiding x) (c : HalfBraiding y)
    (d : HalfBraiding (x ⊗ y)) (U : C)
    (hd : (d.β U).hom = (α_ _ _ _).hom ≫ x ◁ (c.β U).hom ≫ (α_ _ _ _).inv ≫
      (b.β U).hom ▷ y ≫ (α_ _ _ _).hom) :
    μ F x y ▷ F.obj U ≫ (pushHalfBraiding F d U).hom =
      ((α_ _ _ _).hom ≫ F.obj x ◁ (pushHalfBraiding F c U).hom ≫ (α_ _ _ _).inv ≫
        (pushHalfBraiding F b U).hom ▷ F.obj y ≫ (α_ _ _ _).hom) ≫ F.obj U ◁ μ F x y := by
  simp only [pushHalfBraiding_hom, hd, F.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ]
  simp

/-- The image of the half-braiding of the unit object, through the unit comparison. -/
theorem pushHalfBraiding_unit (d : HalfBraiding (𝟙_ C)) (U : C)
    (hd : (d.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv) :
    ε F ▷ F.obj U ≫ (pushHalfBraiding F d U).hom =
      ((λ_ _).hom ≫ (ρ_ _).inv) ≫ F.obj U ◁ ε F := by
  simp only [pushHalfBraiding_hom, hd, F.map_comp, Category.assoc]
  simp

end TensorCat
