/-
The central structure of a braided functor.
-/
import Canon.Published5.CentralStructure

/-!
# The central structure of a braided functor

A braided functor `F` between braided categories has a central structure, with the braiding
`F X ⊗ Y ≅ Y ⊗ F X` of the target as half-braiding.

* `Published5.CentralStructure.ofBraided`: this central structure.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor from a braided category to its centre is braided. -/
@[instance_reducible]
def braidedOfBraided : (Center.ofBraided C).Braided where
  braided X Y := Center.ext _ _ <|
    (Category.id_comp (β_ X Y).hom).trans (Category.comp_id (β_ X Y).hom).symm

attribute [local instance] braidedOfBraided

namespace CentralStructure

variable (F : B ⥤ C) [F.Braided]

/-- The central structure of a braided functor. -/
def ofBraided : CentralStructure F where
  centralFunctor := { toCenter := F ⋙ Center.ofBraided C }
  iso := Iso.refl F
  isMonoidal_iso :=
    { unit := by
        change (𝟙 _ ≫ 𝟙 _ ≫ Functor.LaxMonoidal.ε F) ≫ 𝟙 _ = _
        simp
      tensor := fun X Y => by
        change (𝟙 _ ≫ 𝟙 _ ≫ Functor.LaxMonoidal.μ F X Y) ≫ 𝟙 _ =
          (𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ≫ Functor.LaxMonoidal.μ F X Y
        simp }

/-- Its half-braiding is the braiding. -/
theorem halfBraiding_ofBraided (X : B) (Y : C) :
    (ofBraided F).halfBraiding X Y = β_ (F.obj X) Y := by
  ext
  change 𝟙 (F.obj X) ▷ Y ≫ (β_ (F.obj X) Y).hom ≫ Y ◁ 𝟙 (F.obj X) = _
  simp

end CentralStructure

end Published5

end
