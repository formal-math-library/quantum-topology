/-
Counting the components of a normal surface takes polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Counting.Assembly
import Canon.Lemmas.NormalSurfaces.Counting.CodeFP
import Canon.Lemmas.NormalSurfaces.Counting.IterationCost
import Canon.NormalSurfaces.Counting

/-!
# The answer of the counting algorithm is computed in polynomial time

The program on the list of an instance writes the answer of `countComponents`, so the latter is
in FP for the codes of instances and answers.

## Main results

* `NormalSurfaces.inFP_countComponents`.
-/

namespace NormalSurfaces

open Complexity OrbitCount

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)

/-- On the list of an instance the program writes the answer of the counting algorithm. -/
theorem countingProgram_inputList :
    countingProgram (inputList G x) =
      (answerIntegers (countComponents G x)).map absSign := by
  simp only [countingProgram, programStart_inputList, answerNumbers_map, countComponents,
    componentList, countingState, countingSteps, countingStart]

/-- **The components of a normal surface are counted in polynomial time.** -/
theorem inFP_countComponents (P : (Σ n, PartialGluing n × (Fin n × Fin 7 → ℕ)) → Prop) :
    InFP (fun I : {I // P I} => inputCode I.1.2.1 I.1.2.2) componentListCode
      fun I => countComponents I.1.2.1 I.1.2.2 :=
  inFP_intListCode_of_polyTime (enc := fun I : {I // P I} => inputList I.1.2.1 I.1.2.2)
    (out := answerIntegers) (fun _ _ h => Subtype.ext (inputList_injective h))
    answerIntegers_injective polyTime_countingProgram
    fun I => countingProgram_inputList I.1.2.1 I.1.2.2

end NormalSurfaces
