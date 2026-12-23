/-
Shifting the centre of the second factor of a bidisc off a countable set.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality

/-!
# Moving the central disc off a countable set

A compact countable set in the open bidisc misses the central disc after a homeomorphism that
fixes everything outside the open bidisc: translate by a small vector of the second factor, fading
out near the boundary sphere.

* `TopologicalFour.Skyscraper.exists_centreShift`.
-/

open Metric Set
open scoped NNReal

namespace TopologicalFour.Skyscraper

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A homeomorphism fixing the outside of the open bidisc moves a compact countable set of the
open bidisc off the central disc. -/
theorem exists_centreShift {F : Set (E₁ × E)} (hFc : F.Countable) (hF : IsCompact F)
    (hFb : ∀ z ∈ F, ‖z‖ < 1) :
    ∃ T : E₁ × E ≃ₜ E₁ × E, (∀ z, 1 ≤ ‖z‖ → T z = z) ∧ (∀ z, ‖T z‖ < 1 ↔ ‖z‖ < 1) ∧
      ∀ z ∈ F, (T z).2 ≠ 0 := by
  -- the set stays a positive distance from the sphere
  obtain ⟨δ, hδ, hFδ⟩ : ∃ δ > 0, ∀ z ∈ F, ‖z‖ ≤ 1 - δ := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hF.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨1 - ‖z₀‖, sub_pos.2 (hFb z₀ hz₀), fun z hz => ?_⟩
      rw [sub_sub_cancel]
      exact isMaxOn_iff.1 hmax z hz
  obtain ⟨p, hp, hpF⟩ : ∃ p : E, ‖p‖ < δ / 2 ∧ p ∉ Prod.snd '' F := by
    by_contra! h
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    have hsub : (fun t : ℝ => t • v) '' Ioo (-(δ / 2)) (δ / 2) ⊆ Prod.snd '' F := by
      rintro _ ⟨t, ht, rfl⟩
      refine h _ ?_
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_lt]
      exact ht
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
    have hc : (Ioo (-(δ / 2)) (δ / 2)).Countable :=
      countable_of_injective_of_countable_image (smul_left_injective ℝ hv0).injOn
        ((hFc.image _).mono hsub)
    exact Cardinal.Real.Ioo_countable_iff.not.2 (by linarith) hc
  set β : E₁ × E → ℝ := fun z => max 0 (min 1 ((1 - ‖z‖) / δ)) with hβ
  have hβlip : ∀ z w, |β z - β w| ≤ ‖z - w‖ / δ := fun z w => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ?_
    rw [← sub_div, abs_div, abs_of_pos hδ,
      show 1 - ‖z‖ - (1 - ‖w‖) = ‖w‖ - ‖z‖ by ring]
    gcongr
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le z w
  set f : E₁ × E → E₁ × E := fun z => z - β z • ((0 : E₁), p) with hf
  have hq : ‖((0 : E₁), p)‖ = ‖p‖ := by simp
  have happ : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ (E₁ × E) : E₁ × E →L[ℝ] E₁ × E)) univ (1 / 2 : ℝ≥0) := by
    intro z _ w _
    have e : f z - f w - (z - w) = (β w - β z) • ((0 : E₁), p) := by
      simp only [hf]; module
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, e, norm_smul, hq,
      Real.norm_eq_abs]
    calc |β w - β z| * ‖p‖ ≤ ‖w - z‖ / δ * (δ / 2) :=
          mul_le_mul (hβlip w z) hp.le (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖z - w‖ := by
          rw [norm_sub_rev]; push_cast; field_simp
  have hnorm : ‖((ContinuousLinearEquiv.refl ℝ (E₁ × E)).symm : E₁ × E →L[ℝ] E₁ × E)‖₊ = 1 := by
    rw [ContinuousLinearEquiv.refl_symm]
    exact ContinuousLinearMap.nnnorm_id
  set T := happ.toHomeomorph f (Or.inr (by rw [hnorm, inv_one]; norm_num)) with hT
  have hTf : ∀ z, T z = f z := fun z => rfl
  have hfix : ∀ z, 1 ≤ ‖z‖ → T z = z := fun z hz => by
    have : β z = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hδ.le))
    simp [hTf, hf, this]
  refine ⟨T, hfix, fun z => ?_, fun z hz h => hpF ⟨z, hz, ?_⟩⟩
  · rw [← not_le, ← not_le, not_iff_not]
    refine ⟨fun h => ?_, fun h => by rw [hfix z h]; exact h⟩
    rw [← T.injective (hfix _ h)]
    exact h
  · have : β z = 1 := by
      rw [hβ]
      simp only
      rw [min_eq_left ((one_le_div hδ).2 (by linarith [hFδ z hz])), max_eq_right zero_le_one]
    rw [hTf, hf] at h
    simpa [this, sub_eq_zero] using h

end TopologicalFour.Skyscraper
