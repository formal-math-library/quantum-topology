import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleSection
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.QCohDescentPresentable
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField

/-!
# Existence of skyscrapers

Over a field of characteristic zero pullback to a point preserves small colimits and the sheaves
on the point have small mapping spaces.  So when the sheaves on a prestack are presentable, every
point has a skyscraper.

## Main results

* `DerivedGeometry.Prestack.exists_isSkyscraper_of_presentable`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- A point of a prestack with presentable category of sheaves has a skyscraper. -/
theorem exists_isSkyscraper_of_presentable {Y : Prestack k}
    [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) (σ : Prestack.point k ⟶ Y) :
    ∃ s, IsSkyscraper σ s := by
  have := quasicategory_dgAlgebra k
  have hS := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.point k)).isCoCartesianFibration
  have := hS.1
  have : Quasicategory (QCoh (Prestack.point k) : SSet.{u + 1}) :=
    quasicategory_fibre (qcohProj (Prestack.point k)) _
  obtain ⟨s, hs⟩ := exists_isRightAdjointValueAt hY
    (hasSmallFillers_of_locallySmall (isPresentable_qcoh_point inferInstance).2.1)
    (preservesSmallColimits_underlyingPullback_field σ) (structureSheaf (Prestack.point k))
  exact ⟨s, structureSheaf (Prestack.point k),
    (congrArg (fun v => IsTensorOf (qcohProj (Prestack.point k)) v _) (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf_point k).isTensorOf_const hS 0), hs⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
