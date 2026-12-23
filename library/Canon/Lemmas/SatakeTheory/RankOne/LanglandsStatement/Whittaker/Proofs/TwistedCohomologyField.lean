import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.FibreSmall
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyDeRham

/-!
# The twisted cohomology over a field of characteristic zero

Over a field of characteristic zero the sheaves on the point are the complexes, a stable
presentable category, and pullback preserves small colimits.  So the twisted cohomology exists on
the de Rham prestack of a prestack in groupoids with essentially small groupoids of points and
contractible paths over the indices of reduced algebras.

## Main results

* `DerivedGeometry.Prestack.isPresentable_qcoh_point`: the sheaves on the point are presentable.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The sheaves on the point are presentable.** -/
theorem isPresentable_qcoh_point (h : Quasicategory (QCoh (Prestack.point k) : SSet.{u + 1})) :
    @InfinityCat.IsPresentable.{u} (QCoh (Prestack.point k) : SSet.{u + 1}) h := by
  obtain ⟨-, -, e, he, -⟩ := exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) (Prestack.point k) trivialFibrations_point
  obtain ⟨hq, hp⟩ := exists_isPresentable_moduleCategory (groundSemifree k)
  exact he.isPresentable_iff.2 hp

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
