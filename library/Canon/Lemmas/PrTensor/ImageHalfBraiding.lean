/-
The image of a product of half-braidings under a monoidal functor.
-/
import Canon.Lemmas.TensorCat.TCSep.CenterDense

/-!
# Images of products of half-braidings

For a monoidal functor `U : W ⥤ P` the images of half-braidings
(`TensorCat.imageHalfBraiding`) are compatible with the tensor product and the unit of the
Drinfeld centre of `W`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁

variable {W : Type u₁} [Category.{v₁} W] [MonoidalCategory W] {P : Type u} [Category.{v} P]
  [MonoidalCategory P] (U : W ⥤ P) [U.Monoidal]

/-- A product of central objects has as image the product of the two images. -/
theorem imageHalfBraiding_tensor' (Z Z' : Center W) (X : W) :
    μ U Z.1 Z'.1 ▷ U.obj X ≫ (imageHalfBraiding U (Z ⊗ Z').2 X).hom =
      ((α_ (U.obj Z.1) (U.obj Z'.1) (U.obj X)).hom ≫
        U.obj Z.1 ◁ (imageHalfBraiding U Z'.2 X).hom ≫
          (α_ (U.obj Z.1) (U.obj X) (U.obj Z'.1)).inv ≫
            (imageHalfBraiding U Z.2 X).hom ▷ U.obj Z'.1 ≫
              (α_ (U.obj X) (U.obj Z.1) (U.obj Z'.1)).hom) ≫ U.obj X ◁ μ U Z.1 Z'.1 := by
  change μ U Z.1 Z'.1 ▷ U.obj X ≫ μ U (Z.1 ⊗ Z'.1) X ≫ U.map ((Z ⊗ Z').2.β X).hom ≫
    δ U X (Z.1 ⊗ Z'.1) = _
  simp only [imageHalfBraiding_hom, Center.tensor_β, Center.tensor_fst, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, U.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc, Category.comp_id,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- The unit object of the centre has as image the half-braiding of the unit. -/
theorem imageHalfBraiding_unit (X : W) :
    ε U ▷ U.obj X ≫ (imageHalfBraiding U (𝟙_ (Center W)).2 X).hom =
      ((λ_ (U.obj X)).hom ≫ (ρ_ (U.obj X)).inv) ≫ U.obj X ◁ ε U := by
  have h₁ : ε U ▷ U.obj X ≫ μ U (𝟙_ W) X ≫ U.map (λ_ X).hom = (λ_ (U.obj X)).hom :=
    (Functor.LaxMonoidal.left_unitality U X).symm
  have h₂ : U.map (ρ_ X).inv ≫ δ U X (𝟙_ W) = (ρ_ (U.obj X)).inv ≫ U.obj X ◁ ε U := by
    rw [← cancel_mono (μ U X (𝟙_ W)), Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
      Category.assoc, Functor.LaxMonoidal.right_unitality_inv]
  rw [imageHalfBraiding_hom, Category.assoc, ← h₂, ← h₁]
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  change ε U ▷ U.obj X ≫ μ U (𝟙_ W) X ≫ U.map ((λ_ X).hom ≫ (ρ_ X).inv) ≫ δ U X (𝟙_ W) = _
  simp only [U.map_comp, Category.assoc]

end TensorCat
