/-
Knottedness in NP from one step of the hierarchy, with the start and the final test filled in.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndSound
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTestPolyTime
import Canon.NormalSurfaces.Knottedness.Proofs.Reduction
import Canon.NormalSurfaces.Knottedness.Proofs.StartGood
import Canon.NormalSurfaces.Knottedness.Proofs.StartSound

/-!
# The assembly

The start program and the final test are sound and complete, and the exterior of a knotted
polygon gives a good small stage. What is left is a step on tables that is sound and that lowers
a potential on good stages failing the test.

## Main results

* `Knottedness.inNP_knotDiagram_of_stepProgram`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Diagram
open Canon.Complexity (Word)

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The final test is sound. -/
theorem isPiUseful_of_endTest (C : PatternedComplex) (h : C.table.endTest = true) :
    C.IsPiUseful :=
  (C.endTest_table.1 h).isPiUseful

/-- **Knottedness is in NP given a step**: sound on sound stages, which it keeps sound, and on
good stages that fail the test able to lower the potential with a short vector, keeping them
good. -/
theorem inNP_knotDiagram_of_stepProgram {step : DartTable → List ℕ → Option DartTable}
    (hstepTime : PolyTime fun p : DartTable × List ℕ => step p.1 p.2)
    (hstep : ∀ (C C' : PatternedComplex) v, C.IsSoundStage → step C.table v = some C'.table →
      C'.IsSoundStage ∧ (C'.IsPiUseful → C.IsPiUseful))
    (Good : ℕ → PatternedComplex → Prop) (μ : ℕ → PatternedComplex → ℕ) (q r m : Polynomial ℕ)
    (hsize : ∀ b C, Good b C → C.size ≤ r.eval b)
    (hgood : ∀ b (C : PatternedComplex), C.IsGoodStage → C.IsSmallStage → (∀ d, C.IsCore d) →
      C.stagePotential ≤ b → Good b C)
    (hμ : ∀ b (C : PatternedComplex), C.IsSmallStage → (∀ d, C.IsCore d) →
      C.stagePotential ≤ b → μ b C ≤ m.eval b)
    (hstepGood : ∀ b C, Good b C → C.table.endTest = true ∨ ∃ v C',
      v.length ≤ q.eval C.size ∧ (∀ x ∈ v, x < 2 ^ q.eval C.size) ∧
      step C.table v = some C'.table ∧ Good b C' ∧ μ b C' < μ b C) :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} := by
  obtain ⟨p, hp⟩ := exists_startProgram_isGoodStage
  refine inNP_knotDiagram_of_step polyTime_startProgram hstepTime DartTable.polyTime_endTest
    Good μ p q r m hsize isPiUseful_of_endTest PatternedComplex.IsSoundStage hstep
    (fun D v t _ h => startProgram_sound D v t h) (fun D hD hknot => ?_) hstepGood
  obtain ⟨v, C, hv, hb, hs, hG, hS, hcore, hle⟩ := hp D hD hknot
  exact ⟨v, C, hv, hb, hs, hgood _ C hG hS hcore hle, hμ _ C hS hcore hle⟩

end NormalSurfaces.Knottedness
