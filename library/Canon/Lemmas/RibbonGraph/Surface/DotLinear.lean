/-
The smallest category of colours as a linear braided category.
-/
import Canon.Lemmas.RibbonGraph.Witness
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The category with one morphism as a category of coefficients

The category `RibbonGraphB.Dot`, with one object and one morphism, is braided, preadditive and
linear over every ring, with a bilinear tensor product, and every automorphism of its identity
functor is a ribbon structure. It is the smallest category of coefficients for skein
categories: all its morphisms are equal, so every linear combination of values in it is zero.
-/

universe w v u

namespace RibbonGraphB

namespace Dot

open CategoryTheory MonoidalCategory

/-- The category with one morphism is braided. -/
instance braidedCategory : BraidedCategory.{v} Dot.{u} where
  braiding _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The category with one morphism is preadditive. -/
instance preadditive : Preadditive.{v} Dot.{u} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit.{v + 1})
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

/-- The category with one morphism is linear over every semiring. -/
instance linear (k : Type w) [Semiring k] : Linear.{w, v} k Dot.{u} where
  homModule _ _ := inferInstanceAs (Module k PUnit.{v + 1})
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- All morphisms of the category with one morphism are equal. -/
theorem hom_eq {X Y : Dot.{u}} (f g : (X ⟶ Y : Type v)) : f = g :=
  Subsingleton.elim (α := PUnit.{v + 1}) f g

/-- The tensor product of the category with one morphism is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive.{v} Dot.{u} where
  whiskerLeft_zero := hom_eq _ _
  zero_whiskerRight := hom_eq _ _
  whiskerLeft_add _ _ := hom_eq _ _
  add_whiskerRight _ _ := hom_eq _ _

/-- The tensor product of the category with one morphism is linear in each variable. -/
instance monoidalLinear (k : Type w) [Semiring k] : MonoidalLinear.{w, v} k Dot.{u} where
  whiskerLeft_smul _ _ _ _ _ := hom_eq _ _
  smul_whiskerRight _ _ _ _ _ := hom_eq _ _

/-- Every automorphism of the identity functor of the category with one morphism is a ribbon
structure. -/
theorem isRibbon (θ : 𝟭 Dot.{u} ≅ 𝟭 Dot.{u}) : TensorCat.IsRibbon θ :=
  ⟨fun _ _ => hom_eq _ _, fun _ => hom_eq _ _⟩

end Dot

end RibbonGraphB
