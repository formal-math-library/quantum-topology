/-
Quasiconformal maps are Hölder continuous.
-/
import Canon.Lemmas.Kleinian.Schwarzian.AffineChange
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Hölder continuity of quasiconformal maps

Normalised quasiconformal maps with a given bound are equicontinuous, and a change of scale gives
maps of the same kind. So the image of a small disc is at most half as large as that of one whose
radius is a fixed multiple, at all scales.

## Main results

* `MeasurableRiemann.IsNormalisedQC.exists_forall_norm_sub_le_rpow`: Hölder continuity on discs.
-/

open Complex

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ}

/-- **Quasiconformal maps are Hölder continuous** on discs, uniformly. -/
theorem IsNormalisedQC.exists_forall_norm_sub_le_rpow (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ F : ℂ ≃ₜ ℂ, IsNormalisedQC k F → ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖F z - F w‖ ≤ C * ‖z - w‖ ^ α := by
  obtain ⟨M, hM0, hM⟩ := Kleinian.Schwarzian.exists_forall_norm_le_of_isNormalisedQC h₀ h₁ (R + 1)
  obtain ⟨η, hη, hηF⟩ := Kleinian.Teichmueller.exists_forall_norm_sub_le_of_isNormalisedQC h₀ h₁ 0
    one_half_pos
  set δ := min η (1 / 2)
  have hδ : 0 < δ := lt_min hη one_half_pos
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  set α := Real.logb δ (1 / 2)
  have hα : 0 < α := Real.logb_pos_of_base_lt_one hδ hδ1 one_half_pos one_half_lt_one
  have hδα : δ ^ α = 1 / 2 := Real.rpow_logb hδ hδ1.ne one_half_pos
  refine ⟨4 * M, α, by positivity, hα, fun F hF z w hz hw => ?_⟩
  have hhalf : ∀ a : ℝ, 0 < a → ∀ v : ℂ, ‖v‖ ≤ δ * a →
      ‖F (v + w) - F w‖ ≤ 1 / 2 * ‖F (a + w) - F w‖ := fun a ha v hv => by
    obtain ⟨F', hF', he⟩ := Kleinian.Schwarzian.exists_isNormalisedQC_affine h₀ h₁ hF ha.ne' w
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have h1 := hηF F' hF' 0 (v / a) (by simp) (by
      rw [zero_sub, norm_neg, norm_div, norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ ha]
      exact hv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
    have h2 : F (a + w) - F w ≠ 0 := sub_ne_zero.2 (F.injective.ne (by simpa using ha'))
    rwa [hF'.map_zero, zero_sub, norm_neg, he, mul_div_cancel₀ _ ha', norm_div,
      div_le_iff₀ (norm_pos_iff.2 h2)] at h1
  have hdist : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖F (u + w) - F w‖ ≤ 2 * M := fun u hu => by
    have h1 := hM F hF (u + w) (by linarith [norm_add_le u w])
    have h2 := hM F hF w (by linarith)
    linarith [norm_sub_le (F (u + w)) (F w)]
  have hiter : ∀ n : ℕ, ‖F ((δ ^ n : ℝ) + w) - F w‖ ≤ (1 / 2) ^ n * (2 * M) := fun n => by
    induction n with
    | zero => simpa using hdist 1 (by simp)
    | succ n ih =>
      refine (hhalf (δ ^ n) (by positivity) _ ?_).trans ?_
      · rw [norm_real, Real.norm_of_nonneg (by positivity), pow_succ']
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by norm_num)
  rcases eq_or_ne z w with rfl | hzw
  · rw [sub_self, norm_zero]
    positivity
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  rcases le_or_gt ‖z - w‖ 1 with h1 | h1
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hpos h1 hδ hδ1
    have h2 : ‖F z - F w‖ ≤ (1 / 2) ^ n * (2 * M) := by
      rcases n with _ | n
      · simpa using hdist (z - w) h1
      · have h3 := hhalf (δ ^ n) (by positivity) (z - w) (by rwa [← pow_succ'])
        rw [sub_add_cancel] at h3
        rw [pow_succ', mul_assoc]
        exact h3.trans (mul_le_mul_of_nonneg_left (hiter n) (by norm_num))
    have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ ‖z - w‖ ^ α := by
      rw [← hδα, ← Real.rpow_mul_natCast hδ.le, mul_comm, Real.rpow_natCast_mul hδ.le]
      exact Real.rpow_le_rpow (by positivity) hn.le hα.le
    refine h2.trans ?_
    rw [pow_succ] at h3
    nlinarith
  · have h2 := hM F hF z (by linarith)
    have h3 := hM F hF w (by linarith)
    nlinarith [norm_sub_le (F z) (F w), Real.one_le_rpow h1.le hα.le]

end MeasurableRiemann
