import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram

/-!
# Presentable infinity-categories and their objects

The presentable infinity-categories, relative to a universe, are up to equivalence few in the next
one, in which their objects live too.  So there is a symmetric monoidal infinity-category of
presentable infinity-categories in that universe, and the objects form a fibration over it.

## Main definitions

* `Supplements.PrLModel`: such symmetric monoidal infinity-categories.
* `Supplements.PrLModel.points`: the objects, with opposite arrows.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Supplements

/-- The presentable infinity-categories, relative to the smallest universe, as a symmetric monoidal
infinity-category in the next one.  It is determined up to equivalence. -/
structure PrLModel where
  /-- The families of presentable infinity-categories. -/
  V : SSet.{1}
  /-- They lie over their finite sets. -/
  proj : V ⟶ NFin.{1}
  /-- They are families of presentable infinity-categories. -/
  toPrL : SSet.uliftFunctor.{2, 1}.obj V ⟶ PrLTensor.{0, 1}
  isSymmetricMonoidal : InfinityCat.IsSymmetricMonoidal proj
  isEquivalence : InfinityCat.IsEquivalence toPrL
  comp_proj : toPrL ≫ PrLTensor.proj = SSet.uliftFunctor.{2, 1}.map proj ≫ NFin.ofULift

namespace PrLModel

variable (S : PrLModel)

/-- The infinity-categories of the objects of `V`: the products of the members of families. -/
def categories : SSet.uliftFunctor.{2, 1}.obj S.V ⟶ CatInfty.{1} :=
  S.toPrL ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

variable (T : CatInfty.{1} ⟶ CatInfty.{1})

/-- The objects of the members of the families; the arrows are the opposite ones if `T` takes
infinity-categories to their opposites. -/
abbrev points : SSet.{1} := catElements (S.categories ≫ T)

/-- They lie over the families. -/
abbrev pointsProj : S.points T ⟶ S.V := catElements.proj (S.categories ≫ T)

end PrLModel

end Supplements

end
