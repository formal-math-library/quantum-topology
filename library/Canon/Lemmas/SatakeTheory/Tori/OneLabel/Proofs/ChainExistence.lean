import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# The parts of a chain at its start and at its end

The operation of a map of tuples of colours has a part at the start and one at the end.  Their
starts are the start and the end of the whole.

## Main results

* `SatakeTheory.Tori.start_lift_toStart`, `SatakeTheory.Tori.start_lift_toEnd`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.Tori

section Parts

variable {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z)

/-- The start of the part at the start is the start. -/
theorem start_lift_toStart : (GlobalCut.start (identityOperation Y)).lift (toStart f) =
    GlobalCut.start (mapOperation f) :=
  eq_start_of_inputs_eq_empty _ (Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.elim Bool.false_ne_true fun ⟨_, _, h⟩ => h)

/-- The start of the part at the end is the end. -/
theorem start_lift_toEnd : (GlobalCut.start (identityOperation Z)).lift (toEnd f) =
    finish (mapOperation f) :=
  Subtype.ext (GlobalNode.ext (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, Or.inl h.1⟩⟩)
    (Set.image_empty _))

end Parts

end SatakeTheory.Tori

end
