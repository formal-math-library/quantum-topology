import Canon.Lemmas.LanglandsStatement.RationalPointModules
import Canon.Lemmas.SatakeTheory.ClosedCohomology.ClosedUnit

/-!
# A rational point as a closed subset of itself

On a rational point every module lives on every subset that is not empty, and the unit of its
cohomology is not zero.

## Main results

* `SatakeTheory.isZeroOn_of_disjoint_point`, `SatakeTheory.closedUnit_point_ne_zero`
-/

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
open LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))} [IsIso Y.hom] {Z : Set Y.left}
  (hne : Z.Nonempty)

include hne

/-- On a rational point nothing lies off a subset that is not empty. -/
theorem isZeroOn_of_disjoint_point (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (V : Y.left.Opens) (hV : Disjoint (V : Set Y.left) Z) : IsZeroOn M V := by
  have := RationalPoint.subsingleton Y
  obtain ⟨z, hz⟩ := hne
  obtain rfl : V = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx =>
    Set.disjoint_left.1 hV hx (Subsingleton.elim z x ▸ hz))
  exact fun W hW => subsingleton_of_forall_eq 0 fun _ =>
    dSections_ext_nhds fun z hz => (Set.notMem_empty z (hW hz)).elim

/-- The unit of the cohomology of a rational point is not zero. -/
theorem closedUnit_point_ne_zero [CharZero k] [Smooth Y.hom] [IsProper Y.hom] (hZ : IsClosed Z) :
    closedUnit hZ ≠ 0 := by
  obtain ⟨h, hh⟩ := RationalPoint.exists_degreeZero_ne_zero Y
  exact closedUnit_ne_zero hZ isHolonomicDModule_structureModule
    (isZeroOn_of_disjoint_point hne _) hh

end SatakeTheory
