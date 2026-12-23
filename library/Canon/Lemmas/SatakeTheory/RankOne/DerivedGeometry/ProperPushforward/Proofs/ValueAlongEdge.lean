import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleHomologyShift

/-!
# Zero values of sheaves at dg points

The value of a sheaf at a dg point is a semifree module over its algebra, and it is zero in the
homotopy category exactly when it has no homology.

## Main results

* `DerivedGeometry.Prestack.valueTuple_eq_pointValue`: the value as a tuple.
* `DerivedGeometry.Prestack.isZero_pointValue_iff`: a value is zero when it has no homology.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.Limits

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The value at a point as a tuple is the module of the value over its algebra. -/
theorem valueTuple_eq_pointValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    valueTuple Y F y = oneTuple R (moduleOf R ((Prestack.pointValue hR).app _ F)) := by
  refine Eq.trans ?_ (tupleOf_moduleCategoryIncl R ((Prestack.pointValue hR).app _ F))
  rw [← NatTrans.comp_app_apply, pointValue_incl, ← tupleOf_sectionMap]
  refine congrArg tupleOf ?_
  have h : (sectionMap Y F).app _ y = (qcohFamily Y).app _
      (y, (SSet.const F : (dgPoints Y : SSet.{u + 1}) ⟶ _).app _ y) := by
    rw [sectionMap_eq]
    rfl
  exact h.trans (congrArg ((qcohFamily Y).app (op ⦋0⦌))
    (Prod.ext (const_app_zero y F).symm (const_app_zero F y)))

include hR in
/-- A sheaf is zero at a point exactly when the module of its value has no homology. -/
theorem isZero_pointValue_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZero ((SSet.hoFunctor.map (Prestack.pointValue hR)).toFunctor.obj (SSet.hoObj F)) ↔
      ∀ n, (moduleOf R ((Prestack.pointValue hR).app _ F)).toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  let := InfinityCat.hoPreadditive (isStableCategory_moduleCategory R)
  obtain ⟨z, hz⟩ := (isStableCategory_moduleCategory R).exists_zero
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · exact homologyVanishes_moduleOf_of_iso
      ((isZero_hoObj_of_isZeroVertex hz).iso h) ((isZeroVertex_moduleCategory_iff z).1 hz n)
  · exact isZero_hoObj_of_isZeroVertex ((isZeroVertex_moduleCategory_iff _).2 h)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
