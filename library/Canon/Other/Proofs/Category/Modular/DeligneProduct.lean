import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Deligne products of ribbon categories
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [Field k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P] [BraidedCategory P]
  [RibbonCategory P]

/-- A monoidal functor out of a product of two ribbon tensor categories exhibits its target as
their Deligne product as ribbon categories: all three are tensor categories (locally finite, rigid,
with bilinear tensor product and scalar endomorphisms of the unit), its underlying bifunctor is a
Deligne product, and it carries the pair of braidings to the braiding and the pair of twists to
the twist.


-/
structure IsRibbonDeligneProduct (F : C₁ × C₂ ⥤ P) [F.Monoidal] : Prop where
  /-- The underlying bifunctor is a Deligne product. -/
  isDeligneProduct : IsDeligneProduct k (Functor.curry.obj F)
  /-- The pair of braidings goes to the braiding of the target. -/
  map_braiding : ∀ X Y : C₁ × C₂,
    μ F X Y ≫ F.map (X := X ⊗ Y) (Y := Y ⊗ X) ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
  /-- The pair of twists goes to the twist of the target. -/
  map_twist : ∀ X : C₁ × C₂,
    F.map (X := X) (Y := X) ((RibbonCategory.twist X.1).hom, (RibbonCategory.twist X.2).hom) =
      (RibbonCategory.twist (F.obj X)).hom
  /-- The first factor is a tensor category. -/
  isTensorCategory_left : IsTensorCategory k C₁
  /-- The second factor is a tensor category. -/
  isTensorCategory_right : IsTensorCategory k C₂
  /-- The target is a tensor category. -/
  isTensorCategory_target : IsTensorCategory k P

end Canon
