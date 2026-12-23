import Canon.Other.Proofs.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Ribbon functors

Monoidal functors between ribbon categories that respect the braidings and the twists. Duals are
respected by every monoidal functor, so nothing is asked of them.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

/-- A ribbon functor: a monoidal functor between ribbon categories that carries the braiding to
the braiding and the twist to the twist.


-/
structure IsRibbonFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [RibbonCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D] (F : C ⥤ D) [F.Monoidal] :
    Prop where
  /-- The braiding goes to the braiding. -/
  map_braiding : ∀ X Y : C,
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
  /-- The twist goes to the twist. -/
  map_twist : ∀ X : C,
    F.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (F.obj X)).hom

end Canon
