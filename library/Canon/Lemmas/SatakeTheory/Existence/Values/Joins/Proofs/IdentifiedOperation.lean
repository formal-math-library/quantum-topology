import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# The operation that identifies labels

Labels of a step of Hecke kind are identified along a surjection by an operation with one input.  It
is a part of the step with all labels and of the step with the labels that are left, and as a part
of each it has the first bundle, all steps and all labels.

## Main definitions

* `SatakeTheory.LocalHecke.identifyOperation`, with `SatakeTheory.LocalHecke.identifyToInput` and
  `SatakeTheory.LocalHecke.identifyToOutput`.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.LocalHecke

variable {n l : ℕ} {q : Fin (n + 1) → Fin (l + 1)} (hq : Function.Surjective q)

/-- **The operation that identifies labels**. -/
@[reducible] def identifyOperation : FactorisationOperation.{u + 1} :=
  operationAtOutput (identifyLabels.{u + 1} q hq) (alone (heckeColour.{u} l))

/-- The operation that identifies labels as a part of the step with all labels. -/
@[reducible] def identifyToInput :
    identifyOperation.{u} hq ⟶ FactorisationOperation.identity (heckeColour.{u} n) :=
  toInputPosition (f := identifyLabels.{u + 1} q hq) (i := alone (heckeColour.{u} n)) rfl

/-- The operation that identifies labels as a part of the step with the labels that are left. -/
@[reducible] def identifyToOutput :
    identifyOperation.{u} hq ⟶ FactorisationOperation.identity (heckeColour.{u} l) :=
  toOutputPosition (identifyLabels.{u + 1} q hq) (alone (heckeColour.{u} l))

/-- The map to the input keeps the first bundle. -/
theorem keepsStart_identifyToInput : KeepsStart (identifyToInput.{u} hq) :=
  ⟨rfl, fun {a b} _ hb => (Subsingleton.elim (α := Fin 1) a b : a = b) ▸ hb⟩

/-- The map to the output keeps the first bundle. -/
theorem keepsStart_identifyToOutput : KeepsStart (identifyToOutput.{u} hq) :=
  ⟨rfl, fun {a b} _ hb => (Subsingleton.elim (α := Fin 1) a b : a = b) ▸ hb⟩

/-- The map to the input reaches all steps and labels. -/
theorem reachesSteps_identifyToInput : ReachesSteps (identifyToInput.{u} hq) :=
  (isUnaryMap_identifyLabels q hq).reachesSteps_toInputIdentity _

/-- The map to the output reaches all steps and labels. -/
theorem reachesSteps_identifyToOutput : ReachesSteps (identifyToOutput.{u} hq) :=
  (isUnaryMap_identifyLabels q hq).reachesSteps_toOutputIdentity _

end SatakeTheory.LocalHecke
