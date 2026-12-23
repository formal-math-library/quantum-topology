import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Actions

/-!
# The identity as a cocontinuous module functor

The identity of a module category is a cocontinuous module functor. For a bimodule category,
acting on it by an object of the right category gives the right action of that object.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₄

variable (k : Type w) [CommRing k] (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The identity module functor. -/
def idObj : CocontinuousModuleFunctor k C M M where
  obj := ModuleFunctor.id k C M
  property := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 M))

variable {k C M} [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]

/-- The lineator of the right action of an object, as a module endofunctor. -/
theorem μₗ_action_idObj (d : D) (c : C) (m : M) :
    μₗ (d ⊙ₗ idObj k C M).obj.functor c m = (BimoduleCategory.middle k c m d).inv :=
  Category.id_comp _

end Canon.CocontinuousModuleFunctor
