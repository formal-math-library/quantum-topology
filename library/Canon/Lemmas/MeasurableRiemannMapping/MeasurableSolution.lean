/-
Normalised quasiconformal maps with a given measurable coefficient.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.MeasurableRiemannMapping.Limit
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing

/-!
# Normalised solutions

Every measurable coefficient of length at most `k < 1` has a normalised solution, and the
normalised solutions with one bound are equicontinuous on discs.

## Main results

* `Kleinian.Teichmueller.exists_solution`: every coefficient has a normalised solution.
* `Kleinian.Teichmueller.exists_forall_norm_sub_le_of_isNormalisedQC`: equicontinuity on discs.
-/

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open MeasurableRiemann

namespace Kleinian.Teichmueller

variable {k : ℝ} {μ : ℂ → ℂ}

/-- A normalised solution exists for every measurable coefficient of length at most `k < 1`. -/
theorem exists_solution (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : AEStronglyMeasurable μ volume)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) :
    ∃ (F : ℂ ≃ₜ ℂ) (p : ℂ → ℂ), F 0 = 0 ∧ F 1 = 1 ∧
      HasWeakWirtinger F p fun z => μ z * p z := by
  have hloc := locallyIntegrable_of_ae_bound hμ hb
  choose e he _ hbel using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hloc n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hb n)
  obtain ⟨F, p, -, -, h0, h1, -, hp⟩ := exists_hasWeakWirtinger_limit h₀ h₁ he
    (fun n => (contDiff_mollifyCutoff hloc n).continuous.aestronglyMeasurable)
    (fun n => ae_of_all _ (norm_mollifyCutoff_le hb n)) (fun n => ae_of_all _ (hbel n))
    (ae_tendsto_mollifyCutoff hloc)
  exact ⟨F, p, h0, h1, hp⟩

/-- Quasiconformal maps with a given bound are equicontinuous on discs. -/
theorem exists_forall_norm_sub_le_of_isNormalisedQC (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ F : ℂ ≃ₜ ℂ, IsNormalisedQC k F → ∀ z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ →
      ‖F z - F w‖ ≤ ε := by
  obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le h₀ h₁ R (show 0 < ε / 3 by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun F hF z w hz hzw => ?_⟩
  obtain ⟨e, he, hnear⟩ := hF.exists_isNormalised_near h₀ h₁ (R + 1) (show 0 < ε / 3 by positivity)
  have hw : ‖w‖ ≤ R + 1 := by
    linarith [norm_le_norm_add_norm_sub z w, min_le_right δ 1]
  have h2 := hδe e he z w hz (hzw.trans (min_le_left _ _))
  calc ‖F z - F w‖ = ‖(F z - e z) + (e z - e w) + (e w - F w)‖ := by ring_nf
    _ ≤ ‖F z - e z‖ + ‖e z - e w‖ + ‖e w - F w‖ := norm_add₃_le
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
      gcongr
      · exact norm_sub_rev (e z) (F z) ▸ (hnear z (hz.trans (by linarith))).1
      · exact (hnear w hw).1
    _ = ε := by ring

end Kleinian.Teichmueller
