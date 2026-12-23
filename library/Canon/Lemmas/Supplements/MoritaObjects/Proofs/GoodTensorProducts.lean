import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.InfinityCat.Proofs.SpacesTimesColimits
import Canon.Lemmas.InfinityCat.SpacesTimes.Proofs.PointedObjects
import Canon.Lemmas.Supplements.MoritaObjects.Basic
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# Spaces and pointed spaces have good relative tensor products

The product of spaces preserves geometric realizations in each variable.  Pointed spaces inherit
this, so that all relative tensor products of algebras in spaces and in pointed spaces exist.

## Main results

* `InfinityCat.SpacesTimes.hasGoodRelativeTensorProducts`
* `InfinityCat.PointedTimes.hasGoodRelativeTensorProducts`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- **Spaces have good relative tensor products.** -/
theorem SpacesTimes.hasGoodRelativeTensorProducts {D : SSet.{u + 1}} {r : D ⟶ NDelta.{u + 1} 1}
    (hr : IsDeltaOfSymmetric proj.{u} r) : HasGoodRelativeTensorProducts r :=
  have := isSymmetricMonoidal_proj.{u}
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isCompatibleWithColimitsOfShape_proj small_nDelta_one) hr

/-- **Pointed spaces have good relative tensor products.** -/
theorem PointedTimes.hasGoodRelativeTensorProducts {D : SSet.{u + 1}} {r : D ⟶ NDelta.{u + 1} 1}
    (hr : IsDeltaOfSymmetric proj.{u} r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{u + 1}
  have h := SpacesTimes.isPointedObjects_memberProduct.{u}
  have := SpacesTimes.isSymmetricMonoidal_proj.{u}
  have := h.1
  exact hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric (h.isCompatibleWithColimitsOfShape hk₀
    (SpacesTimes.isCompatibleWithColimitsOfShape_proj small_nDelta_one)) hr

end InfinityCat
