import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.Equivalence
import Canon.InfinityFoundations.SmallColimits

/-!
# Free cocompletions

## Main definition

* `Supplements.IsFreeCocompletion j`
-/

universe w u

open CategoryTheory

namespace Supplements

/-- The map `j` exhibits `X`, an infinity-category with small colimits, as the free cocompletion of
`C`: restriction along `j` is an equivalence from the functors out of `X` that preserve small
colimits to all functors out of `C`, for every infinity-category with small colimits as target. -/
def IsFreeCocompletion {C X : SSet.{u}} (j : C ⟶ X) : Prop :=
  ∀ (Y : SSet.{u}) [Y.Quasicategory], InfinityCat.HasSmallColimits.{w} Y →
    InfinityCat.IsEquivalence
      ((InfinityCat.cocontinuousFunctors.{w} X Y).ι ≫ (MonoidalClosed.pre j).app Y)

end Supplements
