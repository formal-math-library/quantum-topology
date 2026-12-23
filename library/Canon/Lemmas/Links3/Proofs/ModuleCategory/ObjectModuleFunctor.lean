import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Composition
import Canon.Published3.ModuleCategory.ObjectModuleFunctor

/-!
# The module functor of an object

The proofs on cocontinuous module functors have a functor from a module category to the module
functors out of the acting category, which sends an object `l` to `c ↦ c ⊙ₗ l`.  It is the official
one, whose values are cocontinuous if the action is.

## Main results

* `Published3.Links.ObjectModuleFunctor.fullyFaithful`: cocontinuous linear module functors form a
  full subcategory of the official module functors.
* `Published3.Links.ObjectModuleFunctor.actObj_eq`,
  `Published3.Links.ObjectModuleFunctor.actFunctor_comp`: the functors of objects.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Published3.Links.ObjectModuleFunctor

open Canon (CocontinuousModuleFunctor)
open Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃

variable (k : Type w) [CommRing k] (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (L : Type u₃) [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- The inclusion of the cocontinuous linear module functors into the module functors. -/
def inclusion : CocontinuousModuleFunctor k C M L ⥤ ModuleFunctor C M L where
  obj F := ⟨F.obj.functor⟩
  map α := ⟨α.hom.natTrans, α.hom.comm⟩

/-- The inclusion is fully faithful. -/
def fullyFaithful : (inclusion k C M L).FullyFaithful where
  preimage α := ObjectProperty.homMk ⟨α.natTrans, α.comm⟩

attribute [local instance] MonoidalCategory.selfLeftAction

variable {k C L} [Preadditive C] [Linear k C]
  (hL : ∀ l : L, Canon.IsCocontinuousLinear k (actionRight C l))

/-- **The module functor of an object.** -/
theorem actObj_eq (l : L) :
    (inclusion k C C L).obj (actObj hL l) = (objectModuleFunctor C L).obj l :=
  rfl

/-- **The functor from a module category to module functors.** -/
theorem actFunctor_comp : actFunctor hL ⋙ inclusion k C C L = objectModuleFunctor C L :=
  rfl

end Published3.Links.ObjectModuleFunctor
