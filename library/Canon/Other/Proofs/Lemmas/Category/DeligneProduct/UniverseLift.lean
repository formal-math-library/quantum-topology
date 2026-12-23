import Canon.Other.Proofs.Category.RightExactLinear
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Module.ULift

/-!
# An abelian category in larger universes

The test categories in the universal property of Deligne's tensor product lie in given universes.
A linear abelian category is carried there by `Canon.UniverseLift`, whose objects and morphisms
are lifted ones.
-/

universe a b w v u

namespace Canon

open CategoryTheory Limits

set_option linter.checkUnivs false in -- two lifts, for objects and for morphisms
/-- A category with its objects lifted to a larger universe, and its morphisms likewise. -/
structure UniverseLift (C : Type u) : Type (max u a b) where
  /-- The object lifted. -/
  down : C

namespace UniverseLift

variable (C : Type u) [Category.{v} C]

instance category : Category.{max v b} (UniverseLift.{a, b} C) where
  Hom X Y := ULift.{b} (X.down ⟶ Y.down)
  id X := ⟨𝟙 X.down⟩
  comp f g := ⟨f.down ≫ g.down⟩

/-- The lift of an object and of a morphism. -/
@[simps]
def up : C ⥤ UniverseLift.{a, b} C where
  obj X := ⟨X⟩
  map f := ⟨f⟩

/-- The functor back to the category lifted. -/
@[simps]
def downFunctor : UniverseLift.{a, b} C ⥤ C where
  obj X := X.down
  map f := f.down

/-- The equivalence with the lifted category. -/
def equivalence : C ≌ UniverseLift.{a, b} C where
  functor := up C
  inverse := downFunctor C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := ULift.ext _ _ (Category.id_comp _)

instance : (up.{a, b} C).IsEquivalence := (equivalence C).isEquivalence_functor

instance : (downFunctor.{a, b} C).IsEquivalence := (equivalence C).isEquivalence_inverse

section Preadditive

variable [Preadditive C]

instance preadditive : Preadditive (UniverseLift.{a, b} C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ULift.{b} (X.down ⟶ Y.down)))
  add_comp _ _ _ f f' g := ULift.ext _ _ (Preadditive.add_comp _ _ _ f.down f'.down g.down)
  comp_add _ _ _ f g g' := ULift.ext _ _ (Preadditive.comp_add _ _ _ f.down g.down g'.down)

instance : (up.{a, b} C).Additive where

instance : (downFunctor.{a, b} C).Additive where

variable (k : Type w) [Semiring k] [Linear k C]

instance linear : Linear k (UniverseLift.{a, b} C) where
  homModule X Y := inferInstanceAs (Module k (ULift.{b} (X.down ⟶ Y.down)))
  smul_comp _ _ _ r f g := ULift.ext _ _ (Linear.smul_comp _ _ _ r f.down g.down)
  comp_smul _ _ _ f r g := ULift.ext _ _ (Linear.comp_smul _ _ _ f.down r g.down)

instance : (up.{a, b} C).Linear k where

end Preadditive

noncomputable instance abelian [Abelian C] : Abelian (UniverseLift.{a, b} C) :=
  have : HasFiniteProducts (UniverseLift.{a, b} C) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (downFunctor C)⟩
  abelianOfEquivalence (downFunctor C)

/-- Lifting is linear and right exact. -/
theorem isRightExactLinear_up (k : Type w) [CommRing k] [Abelian C] [Linear k C] :
    IsRightExactLinear k (up.{a, b} C) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end UniverseLift

end Canon
