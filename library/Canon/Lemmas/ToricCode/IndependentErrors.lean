/-
Probabilities of configurations of independent errors.
-/
import Canon.ToricCode.NoisyMemory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

/-!
# Independent errors

If independent events, the errors at the places, all have the probability `p`, then the errors occur
exactly at the places of a configuration with the probability `ToricCode.bernoulliWeight p`.

## Main results

* `ToricCode.measureReal_eq_bernoulliWeight`
-/

open MeasureTheory ProbabilityTheory

namespace ToricCode

/-- **The weight of a configuration is its probability:** for independent errors `E i`, each of
probability `p`, it is the probability that they occur exactly at the places with `b i = 1`. -/
theorem measureReal_eq_bernoulliWeight {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {E : ι → Set Ω} (hE : iIndepSet E μ) (hm : ∀ i, MeasurableSet (E i)) {p : ℝ}
    (hp : ∀ i, μ.real (E i) = p) (b : ι → ZMod 2) :
    μ.real {ω | ∀ i, ω ∈ E i ↔ b i = 1} = bernoulliWeight p b := by
  have := hE.isProbabilityMeasure
  have h : {ω | ∀ i, ω ∈ E i ↔ b i = 1} = ⋂ i, if b i = 0 then (E i)ᶜ else E i := by
    ext ω
    refine (Set.mem_iInter.trans (forall_congr' fun i => ?_)).symm
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b i) with hb | hb <;> simp [hb]
  rw [h, measureReal_def, ((iIndepSet_iff_iIndep E μ).1 hE).meas_iInter fun i => ?_,
    ENNReal.toReal_prod]
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact (probReal_compl_eq_one_sub (hm i)).trans (by rw [hp])
    · exact hp i
  · have hi : MeasurableSet[MeasurableSpace.generateFrom {E i}] (E i) :=
      MeasurableSpace.measurableSet_generateFrom rfl
    split_ifs
    · exact hi.compl
    · exact hi

end ToricCode
