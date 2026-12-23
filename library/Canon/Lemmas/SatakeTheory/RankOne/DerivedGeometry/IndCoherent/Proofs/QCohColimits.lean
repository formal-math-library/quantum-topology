import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable

/-!
# Colimits of quasi-coherent sheaves over a field of characteristic zero

Over a field of characteristic zero the small colimits of quasi-coherent sheaves on any prestack
are computed point by point.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.2.

## Main results

* `DerivedGeometry.Prestack.preservesSmallColimits_underlyingEvaluation`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Z : Prestack k)

/-- The evaluations of quasi-coherent sheaves preserve small colimits. -/
theorem preservesSmallColimits_underlyingEvaluation (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z y) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z
  have := hS.quasicategory
  have := (isStableCategory_underlying_modProj
    (v := (dgPoints.algebra Z).app _ y)).quasicategory
  exact (preservesSmallColimits_iff _).2 fun K hK d x hd => (hdet K hK d x hd.1).1 hd y

end SatakeTheory.RankOne.DerivedGeometry.Prestack
