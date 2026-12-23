/-
Every monoidal bicategory obeys the laws of the Drinfeld centre.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.LinearLaws
import Canon.Lemmas.Supplements.FreeLinear.Reflection

/-!
# The laws of the Drinfeld centre

The half-braided objects of a monoidal bicategory form a braided monoidal bicategory.  Its laws hold
when 2-morphisms can be added, and so they hold in the free linearisation of any monoidal
bicategory, which has the same objects and 1-morphisms and in which no two 2-morphisms become equal.

## Main results

* `Supplements.unitLaws`: the laws of the unit.
* `Supplements.centreLaws`: the laws of the centre.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions

namespace Supplements

instance (k : Type*) [Field k] {B : Type*} [Bicategory B] (M : MonoidalBicategory B) :
    (ModuleTwoCategory.regular (FreeLinear.monoidal k M)).IsLinear k where
  map₂_add_smul_right η _ _ r := FreeLinear.Combination.ext fun _ =>
    (map_add η.1 _ _).trans (congrArg (_ + ·) (map_smul η.1 r _))
  map₂_add_smul_left _ _ _ _ := rfl

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- **Every monoidal bicategory obeys the laws of the unit of the Drinfeld centre.** -/
theorem unitLaws : UnitLaws M :=
  FreeLinear.unitLaws_of ℚ (unitLaws_of_linear ℚ (FreeLinear.monoidal ℚ M))

/-- **Every monoidal bicategory obeys the laws of the Drinfeld centre.** -/
theorem centreLaws : CentreLaws M :=
  FreeLinear.centreLaws_of ℚ (unitLaws_of_linear ℚ (FreeLinear.monoidal ℚ M))
    (centreLaws_of_linear ℚ (FreeLinear.monoidal ℚ M))

end Supplements
