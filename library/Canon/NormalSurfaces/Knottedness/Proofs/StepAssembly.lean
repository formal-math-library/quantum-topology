/-
Knottedness in NP from the completeness of one step.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Step
import Canon.Lemmas.NormalSurfaces.Knottedness.StepSound
import Canon.Lemmas.NormalSurfaces.Knottedness.StepTablePolyTime
import Canon.NormalSurfaces.Knottedness.Proofs.Assembly

/-!
# The assembly with the step program

The step on tables runs in polynomial time and only makes steps, which keep stages sound and
reflect π-usefulness on them. What is left is completeness: on good stages that fail the final
test some short vector makes a step that lowers the potential.

## Main results

* `Knottedness.inNP_knotDiagram_of_isStep`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Diagram

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **Knottedness is in NP given completeness of steps.** -/
theorem inNP_knotDiagram_of_isStep
    (Good : ℕ → PatternedComplex → Prop) (μ : ℕ → PatternedComplex → ℕ) (q r m : Polynomial ℕ)
    (hsize : ∀ b C, Good b C → C.size ≤ r.eval b)
    (hgood : ∀ b (C : PatternedComplex), C.IsGoodStage → C.IsSmallStage → (∀ d, C.IsCore d) →
      C.stagePotential ≤ b → Good b C)
    (hμ : ∀ b (C : PatternedComplex), C.IsSmallStage → (∀ d, C.IsCore d) →
      C.stagePotential ≤ b → μ b C ≤ m.eval b)
    (hstepGood : ∀ b C, Good b C → C.table.endTest = true ∨ ∃ v C',
      v.length ≤ q.eval C.size ∧ (∀ x ∈ v, x < 2 ^ q.eval C.size) ∧
      stepTable C.table v = some C'.table ∧ Good b C' ∧ μ b C' < μ b C) :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} := by
  refine inNP_knotDiagram_of_stepProgram (polyTime_stepTable PolyTime.fst' PolyTime.snd')
    (fun C C' v hC hv => ?_) Good μ q r m hsize hgood hμ hstepGood
  obtain ⟨C₁, hC₁, h⟩ := exists_isStep_of_stepTable hC hv
  obtain rfl := PatternedComplex.table_injective hC₁
  exact ⟨hC.of_isStep h, hC.isPiUseful_of_isStep h⟩

end NormalSurfaces.Knottedness
