import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.WaveFunction

/-!
# The profile of `5₂` is even and continuous

The kernel of the profile of the partition functions of `5₂` does not change with the sign of `x`.
-/

noncomputable section

open MeasureTheory

namespace QuantisationTheory.FiveTwo

/-- The profile is even in `x`. -/
theorem signedWaveFunction_neg (s : ℤˣ) (ħ x : ℝ) :
    signedWaveFunction s ħ (-x) = signedWaveFunction s ħ x := by
  have h : waveFunction ħ (-x) = waveFunction ħ x := by
    unfold waveFunction waveFunctionC paramIntegrand waveKernel
    congr 1
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Complex.ofReal_neg, neg_sq, ← sub_eq_add_neg, sub_neg_eq_add]
    congr 2
    exact mul_comm _ _
  rw [signedWaveFunction, signedWaveFunction, h]

/-- The profile is continuous in `x`. -/
theorem continuous_signedWaveFunction (s : ℤˣ) {ħ : ℝ} (hħ : 0 < ħ) :
    Continuous (signedWaveFunction s ħ) :=
  continuousOn_univ.1 ((contDiffOn_signedWaveFunction s).continuousOn.comp
    (f := fun x : ℝ => (ħ, x)) (by fun_prop) fun _ _ => ⟨hħ, Set.mem_univ _⟩)

end QuantisationTheory.FiveTwo

end
