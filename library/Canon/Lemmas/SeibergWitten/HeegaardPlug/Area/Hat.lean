/-
A smooth hat on the line and the two halves of its derivative.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth hat

* `SeibergWitten.HeegaardPlug.exists_hat`: a smooth function with a hump at zero whose derivative is
  positive on one side and negative on the other.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A smooth step that rises on an interval, with its derivative. -/
theorem exists_step : ∃ g h : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ (∀ t, HasDerivAt g (h t) t) ∧
    (∀ t ≤ 1 / 8, g t = 0) ∧ (∀ t ≥ 3 / 8, g t = 1) ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧ (∀ t, 0 ≤ h t) ∧
    (∃ t, h t ≠ 0) ∧ ∀ t ∉ Icc (1 / 8) (3 / 8), h t = 0 := by
  set g : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 1 / 2) with hg
  have hgs : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hgs.differentiable (by simp) t).hasDerivAt
  have h0 : ∀ t ≤ 1 / 8, g t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t ≥ 3 / 8, g t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hm : Monotone g := fun s t hst => Real.smoothTransition.monotone (by linarith)
  refine ⟨g, deriv g, hgs, contDiff_infty_iff_deriv.1 hgs |>.2, hd, h0, h1,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t => hm.deriv_nonneg, ?_, fun t ht => ?_⟩
  · by_contra! hz
    have h2 := is_const_of_deriv_eq_zero (hgs.differentiable (by simp)) hz 0 1
    rw [h0 0 (by norm_num), h1 1 (by norm_num)] at h2
    exact zero_ne_one h2
  · rcases lt_or_ge t (1 / 8) with h | h
    · have h3 : g =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with s hs using h0 s (le_of_lt hs)
      rw [h3.deriv_eq, deriv_const]
    · have h4 : 3 / 8 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have h3 : g =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h4] with s hs using h1 s (le_of_lt hs)
      rw [h3.deriv_eq, deriv_const]

/-- A smooth function with a hump at zero, and the two halves of its derivative. -/
theorem exists_hat : ∃ f : ℝ → ℝ, ∃ h : Bool → ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ i, ContDiff ℝ ∞ (h i)) ∧
    (∀ t, HasDerivAt f (h false t - h true t) t) ∧ (∀ t ∉ Icc (-3 / 8) (3 / 8), f t = 0) ∧
    (∀ t, 0 ≤ f t) ∧ 0 < f 0 ∧ (∀ i t, 0 ≤ h i t) ∧ (∀ i, ∃ t, h i t ≠ 0) ∧
    (∀ t ∉ Icc (-3 / 8) (-1 / 8), h false t = 0) ∧ ∀ t ∉ Icc (1 / 8) (3 / 8), h true t = 0 := by
  obtain ⟨g, h, hg, hh, hd, h0, h1, h01, hh0, ⟨t₀, ht₀⟩, hI⟩ := exists_step
  refine ⟨fun t => (1 - g (-t)) * (1 - g t), fun i t => if i then h t else h (-t), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (hg.comp contDiff_neg)).mul (contDiff_const.sub hg)
  · rintro (_ | _)
    · exact hh.comp contDiff_neg
    · exact hh
  · intro t
    have hz : ∀ s, g (-s) * h s = 0 := fun s => by
      by_cases hs : s ∈ Icc (1 / 8) (3 / 8)
      · rw [h0 (-s) (by linarith [hs.1]), zero_mul]
      · rw [hI s hs, mul_zero]
    have e1 := hz t
    have e2 := hz (-t)
    rw [neg_neg] at e2
    refine (((hd (-t)).comp t (hasDerivAt_neg t)).const_sub 1 |>.mul
      ((hd t).const_sub 1)).congr_deriv ?_
    simp only [Function.comp_apply, Bool.false_eq_true, if_false, if_true]
    linear_combination e1 - e2
  · intro t ht
    rcases lt_or_ge t (-3 / 8) with h2 | h2
    · simp [h1 (-t) (by linarith)]
    · simp [h1 t (le_of_lt (not_le.1 fun h' => ht ⟨h2, h'⟩))]
  · exact fun t => mul_nonneg (by linarith [(h01 (-t)).2]) (by linarith [(h01 t).2])
  · simp [h0 0 (by norm_num)]
  · rintro (_ | _) t <;> exact hh0 _
  · rintro (_ | _)
    · exact ⟨-t₀, by simpa using ht₀⟩
    · exact ⟨t₀, ht₀⟩
  · exact fun t ht => hI _ fun h' => ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · exact hI

end SeibergWitten.HeegaardPlug
