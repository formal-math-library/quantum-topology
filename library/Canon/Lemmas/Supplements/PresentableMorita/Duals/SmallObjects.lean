import Canon.Lemmas.Supplements.PresentableMorita.Duals.PointedFamilies

/-!
# The objects of small infinity-categories, with opposite arrows

## Main definitions

* `Supplements.smallObjects T`: the objects of the members of families of small
  infinity-categories, with the arrows of the infinity-categories that `T` makes of them.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Supplements

variable (T : CatInfty.{1} ⟶ CatInfty.{1})

/-- The objects of the members of families of small infinity-categories; the arrows are the opposite
ones if `T` takes infinity-categories to their opposites. -/
abbrev smallObjects : SSet.{1} :=
  catElements (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product ≫ T)

/-- They lie over the families. -/
abbrev smallObjectsProj : smallObjects T ⟶ CatInftyTimes.{0} :=
  catElements.proj _

end Supplements

end
