import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CatInftyTimes.Universe
import Canon.Lemmas.InfinityCat.Straightening.LeftPart

/-!
# Families of small infinity-categories with points

## Main definitions

* `Supplements.smallPoints`: the objects of the members of families of small infinity-categories.
* `Supplements.pointedFamilies`: the families of small infinity-categories with points.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Supplements

/-- The objects of the members of families of small infinity-categories. -/
abbrev smallPoints : SSet.{1} :=
  catElements (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)

/-- They lie over the families. -/
abbrev smallPointsProj : smallPoints ⟶ CatInftyTimes.{0} :=
  catElements.proj _

/-- The families of small infinity-categories with points; a functor comes with an equivalence
between the points. -/
abbrev pointedFamilies : SSet.{1} :=
  (Straightening.leftPart smallPointsProj : SSet.{1})

/-- The map that forgets the points. -/
abbrev pointedFamiliesProj : pointedFamilies ⟶ CatInftyTimes.{0} :=
  (Straightening.leftPart smallPointsProj).ι ≫ smallPointsProj

end Supplements

end
