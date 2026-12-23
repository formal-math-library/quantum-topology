import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Cocontinuous linear endofunctors

The cocontinuous linear endofunctors of a category are a monoidal subcategory of all endofunctors.
-/

open CategoryTheory Limits

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

/-- Cocontinuous linear endofunctors are closed under composition. -/
instance cocontinuousLinearFunctors_isMonoidal (k : Type w) [CommRing k] (M : Type u)
    [Category.{v} M] [Preadditive M] [Linear k M] :
    (cocontinuousLinearFunctors k M M).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (𝟭 M).Additive, inferInstanceAs ((𝟭 M).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 M))⟩
  prop_tensor _ _ hX hY := hX.comp hY

end Canon
