import Canon.Other.Proofs.Category.Center.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Central structures

An `A`-`B`-central structure on a monoidal category `C`, for braided categories `A` and `B`,
places `A` and the braiding reverse of `B` in the Drinfeld centre of `C`, centralizing each other.
Such categories are the 1-morphisms from `A` to `B` of the Morita 4-category of braided tensor
categories.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

open Functor.LaxMonoidal in
/-- An `A`-`B`-central structure on `C`: a cocontinuous linear braided functor from `A` to the
centre of `C` and one from the braiding reverse of `B`, whose images centralize each other, that
is, have trivial double braiding.


-/
structure CentralStructure (k : Type w) [CommRing k]
    (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
    [Linear k A]
    (B : Type u) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
    [Linear k B]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] where
  /-- The central functor on `A`. -/
  left : A ⥤ DrinfeldCenter C
  [leftBraided : left.Braided]
  /-- The central functor on the braiding reverse of `B`. -/
  right : B ⥤ DrinfeldCenter C
  [rightMonoidal : right.Monoidal]
  /-- The functor on `B` carries the inverse braiding to the braiding of the centre. -/
  right_braided (x y : B) :
    μ right x y ≫ right.map (β_ y x).inv = (β_ (right.obj x) (right.obj y)).hom ≫ μ right y x
  /-- The two images centralize each other. -/
  centralize (a : A) (b : B) :
    (β_ (left.obj a) (right.obj b)).hom ≫ (β_ (right.obj b) (left.obj a)).hom = 𝟙 _
  left_additive : (left ⋙ DrinfeldCenter.forget C).Additive
  left_linear : (left ⋙ DrinfeldCenter.forget C).Linear k
  left_preservesColimits : PreservesColimitsOfSize.{v, v} (left ⋙ DrinfeldCenter.forget C)
  right_additive : (right ⋙ DrinfeldCenter.forget C).Additive
  right_linear : (right ⋙ DrinfeldCenter.forget C).Linear k
  right_preservesColimits : PreservesColimitsOfSize.{v, v} (right ⋙ DrinfeldCenter.forget C)

namespace CentralStructure

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
  [Linear k A]
  {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [Linear k B]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]

instance (Z : CentralStructure.{w, v, u} k A B C) : Z.left.Braided := Z.leftBraided

instance (Z : CentralStructure.{w, v, u} k A B C) : Z.right.Monoidal := Z.rightMonoidal

end CentralStructure

end Canon
