/-
The soundness of a step on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeSound
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage
import Canon.Lemmas.NormalSurfaces.Knottedness.Step
import Canon.Lemmas.NormalSurfaces.Knottedness.StepTable

/-!
# Soundness of a step on tables

An accepted vector of a certificate gives a step of the complex.

## Main results

* `exists_isStep_of_stepTable`: the table of an accepted vector is that of a step.
-/

namespace NormalSurfaces.Knottedness

open PatternedComplex

/-- **An accepted vector makes a step.** -/
theorem exists_isStep_of_stepTable {C : PatternedComplex} (hC : C.IsSoundStage) {v : List ℕ}
    {t : DartTable} (h : stepTable C.table v = some t) : ∃ C', C'.table = t ∧ C.IsStep C' := by
  obtain ⟨R, w, hs, m, p, hm, hedge, hp⟩ := exists_purgeTable_of_stepTable h
  obtain ⟨C', hC', hP⟩ := hm.exists_isPurge_of_purgeTable hedge (hC.steady.cut _)
    (hC.capped.cut _)
    (hC.separateCaps.cut hC.steady _) (fun d hd => (marksOnSeams_cut hC.marksOnSeams _ d hd).1)
    (hC.closedMarks.cut hC.separateCaps hC.steady _) hp
  exact ⟨C', hC', R, w, hs, hP⟩

end NormalSurfaces.Knottedness
