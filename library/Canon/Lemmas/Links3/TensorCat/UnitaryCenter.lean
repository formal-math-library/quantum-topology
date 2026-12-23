import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Published3.TensorCat.UnitaryCenter
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The unitary Drinfeld centre is a monoidal ∗-category

Unitary half-braidings are closed under tensor products. With the adjoints of its morphisms the
unitary Drinfeld centre of a monoidal ∗-category is a monoidal ∗-category, and its braiding is
unitary.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat DaggerCategory DrinfeldCenter

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsMonoidalStarCategory C]

/-- The unit object has a unitary half-braiding, and so has a tensor product of two objects with
unitary half-braidings. -/
instance unitaryCenter_isMonoidal : (unitaryCenter C).IsMonoidal where
  prop_unit U := by
    change dagger ((λ_ U).hom ≫ (ρ_ U).inv) = (ρ_ U).hom ≫ (λ_ U).inv
    rw [dagger_comp, IsMonoidalStarCategory.dagger_rightUnitor_inv,
      IsMonoidalStarCategory.dagger_leftUnitor]
  prop_tensor {X Y} hX hY U := by
    let x := (forget C).obj X
    let y := (forget C).obj Y
    let e : (x ⊗ y) ⊗ U ≅ U ⊗ x ⊗ y := α_ x y U ≪≫ whiskerLeftIso x (halfBraiding Y U) ≪≫
      (α_ x U y).symm ≪≫ whiskerRightIso (halfBraiding X U) y ≪≫ α_ U x y
    change dagger e.hom = e.inv
    simp [e, x, y, dagger_comp, IsMonoidalStarCategory.dagger_whiskerLeft,
      IsMonoidalStarCategory.dagger_whiskerRight, IsMonoidalStarCategory.dagger_associator,
      IsMonoidalStarCategory.dagger_associator_inv, hX U, hY U]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The unitary Drinfeld centre is a monoidal ∗-category. -/
theorem isMonoidalStarCategory_unitaryCenter :
    @IsMonoidalStarCategory (unitaryCenter C).FullSubcategory _ _ _ _ unitaryCenterAdjoint :=
  letI := unitaryCenterAdjoint (C := C)
  { dagger_tensorHom := fun f g => ObjectProperty.hom_ext _ <| hom_ext <|
      IsMonoidalStarCategory.dagger_tensorHom ((forget C).map f.hom) ((forget C).map g.hom)
    dagger_associator := fun X Y Z => by
      refine ObjectProperty.hom_ext _ (hom_ext ?_)
      change dagger ((forget C).map (α_ X.obj Y.obj Z.obj).hom) =
        (forget C).map (α_ X.obj Y.obj Z.obj).inv
      rw [forget_map_associator_hom, forget_map_associator_inv]
      exact IsMonoidalStarCategory.dagger_associator _ _ _
    dagger_leftUnitor := fun X => by
      refine ObjectProperty.hom_ext _ (hom_ext ?_)
      change dagger ((forget C).map (λ_ X.obj).hom) = (forget C).map (λ_ X.obj).inv
      rw [forget_map_leftUnitor_hom, forget_map_leftUnitor_inv]
      exact IsMonoidalStarCategory.dagger_leftUnitor _
    dagger_rightUnitor := fun X => by
      refine ObjectProperty.hom_ext _ (hom_ext ?_)
      change dagger ((forget C).map (ρ_ X.obj).hom) = (forget C).map (ρ_ X.obj).inv
      rw [forget_map_rightUnitor_hom, forget_map_rightUnitor_inv]
      exact IsMonoidalStarCategory.dagger_rightUnitor _ }

/-- The braiding of the unitary Drinfeld centre is unitary. -/
theorem unitaryCenterAdjoint_braiding (X Y : (unitaryCenter C).FullSubcategory) :
    unitaryCenterAdjoint.dagger (β_ X Y).hom = (β_ X Y).inv := by
  refine ObjectProperty.hom_ext _ (hom_ext ?_)
  change dagger ((forget C).map (β_ X.obj Y.obj).hom) = (forget C).map (β_ X.obj Y.obj).inv
  rw [forget_map_braiding_inv]
  exact X.property ((forget C).obj Y.obj)

end Published3
