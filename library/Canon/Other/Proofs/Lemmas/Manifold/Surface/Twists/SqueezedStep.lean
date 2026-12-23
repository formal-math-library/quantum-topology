import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TwistLoop
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Steep steps

As the band narrows, the twisting step becomes steep where it takes values between zero and one,
so its graph crosses a given graph of bounded slope exactly once.

## Main results

* `Canon.eventually_lt_deriv_squeezedStep`
* `Canon.eventually_crossing_squeezedStep`
-/

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace Canon

/-- Where the step is within a multiple of the width of a value between zero and one, it is as
steep as desired, for all small widths. -/
theorem eventually_lt_deriv_squeezedStep {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ R, |squeezedStep r R - c| ≤ C * r →
      |R| < r ∧ C < deriv (squeezedStep r) R := by
  set d := min c (1 - c) / 2 with hd
  have hd0 : 0 < d := by
    have : 0 < min c (1 - c) := lt_min hc.1 (by linarith [hc.2])
    positivity
  have hdc : c - d > 0 ∧ c + d < 1 := by
    constructor <;> linarith [min_le_left c (1 - c), min_le_right c (1 - c)]
  set A := {z : ℝ | |Band.step z - c| ≤ d} with hA
  have hAI : A ⊆ Ioo (-(1 / 2)) (1 / 2) := fun z hz => by
    obtain ⟨z₁, z₂⟩ := abs_le.1 (show |Band.step z - c| ≤ d from hz)
    constructor <;> by_contra! h
    · rw [Band.step, Real.smoothTransition.zero_of_nonpos (by linarith)] at z₁
      linarith
    · rw [Band.step, Real.smoothTransition.one_of_one_le (by linarith)] at z₂
      linarith
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_le ((Band.contDiff_step.continuous.sub continuous_const).abs) continuous_const)
    (hAI.trans Ioo_subset_Icc_self)
  have hpos : ∀ z ∈ A, 0 < deriv Band.step z := fun z hz => by
    obtain ⟨h₁, h₂⟩ := hAI hz
    rw [show Band.step = fun s : ℝ => Real.smoothTransition (s + 1 / 2) from rfl,
      deriv_comp_add_const]
    exact deriv_smoothTransition_pos (by linarith) (by linarith)
  obtain ⟨μ, hμ, hμA⟩ : ∃ μ > 0, ∀ z ∈ A, μ ≤ deriv Band.step z := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z₀, hz₀, hmin⟩ :=
      hAc.exists_isMinOn h (Band.contDiff_step.continuous_deriv (by simp)).continuousOn
    exact ⟨_, hpos z₀ hz₀, fun z hz => hmin hz⟩
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), C * r < d ∧ C * r < μ :=
    (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
      (gt_mem_nhds hd0)).and
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
      (gt_mem_nhds hμ))
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with r hr hr0
  obtain ⟨hrd, hrμ⟩ := hr
  have hr0 : 0 < r := hr0
  intro R hR
  obtain ⟨R₁, R₂⟩ := abs_le.1 hR
  have hin : |R| < r := by
    by_contra! h
    rcases le_abs.1 h with h | h
    · rw [squeezedStep_of_ge hr0 h] at R₂
      linarith
    · rw [squeezedStep_of_le hr0 (by linarith)] at R₁
      linarith
  refine ⟨hin, ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, squeezeLine r z = R := ⟨_, squeezeLine_tan hr0 hin⟩
  rw [squeezedStep_squeezeLine hr0] at hR
  have hz : z ∈ A := le_trans hR hrd.le
  set k := r * (2 / Real.pi) * (1 / (1 + z ^ 2))
  have hk : HasDerivAt (squeezeLine r) k z := (Real.hasDerivAt_arctan z).const_mul _
  have hcomp := ((contDiff_squeezedStep hr0).differentiable (by simp)
    (squeezeLine r z)).hasDerivAt.comp z hk
  rw [show squeezedStep r ∘ squeezeLine r = Band.step from
    funext (squeezedStep_squeezeLine hr0)] at hcomp
  have h₁ := hμA z hz
  rw [hcomp.deriv] at h₁
  have hD0 : 0 ≤ deriv (squeezedStep r) (squeezeLine r z) :=
    (monotone_squeezedStep hr0).deriv_nonneg
  have hkr : k ≤ r := by
    have h2 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.two_le_pi])
    have h3 : 1 / (1 + z ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg z])
    calc k ≤ r * (2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ r * 1 * 1 := by gcongr
      _ = r := by ring
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_left hkr hD0, mul_le_mul_of_nonneg_right hle hr0.le]

/-- For all small widths the graph of the step crosses a path of bounded slope whose height
increases exactly once, and in the sense of the step. -/
theorem eventually_crossing_squeezedStep {L₁ L₂ : ℝ → ℝ} {η μ C c : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (h₁ : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L₁ t ∧ |deriv L₁ t| ≤ C)
    (h₂ : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L₂ t ∧ μ ≤ deriv L₂ t)
    (hL₁ : L₁ 0 = c) (hL₂ : L₂ 0 = 0) (hrange : ∀ t ∈ Icc (-η) η, L₁ t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ t₀ ∈ Ioo (-η) η,
      squeezedStep r (L₂ t₀) = L₁ t₀ ∧ |L₂ t₀| < r ∧
      0 < deriv (squeezedStep r) (L₂ t₀) * deriv L₂ t₀ - deriv L₁ t₀ ∧
      ∀ t ∈ Ioo (-η) η, squeezedStep r (L₂ t) = L₁ t → t = t₀ := by
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  have hc : c ∈ Ioo (0 : ℝ) 1 := hL₁ ▸ hrange 0 h0
  have hC : 0 ≤ C := (abs_nonneg _).trans (h₁ 0 h0).2
  have hd₁ : DifferentiableOn ℝ L₁ (Icc (-η) η) := fun t ht => (h₁ t ht).1.differentiableWithinAt
  have hd₂ : DifferentiableOn ℝ L₂ (Icc (-η) η) := fun t ht => (h₂ t ht).1.differentiableWithinAt
  have hmono : ∀ s ∈ Icc (-η) η, ∀ t ∈ Icc (-η) η, s ≤ t → μ * (t - s) ≤ L₂ t - L₂ s :=
    (convex_Icc (-η) η).mul_sub_le_image_sub_of_le_deriv hd₂.continuousOn
      (hd₂.mono interior_subset) fun t ht => (h₂ t (interior_subset ht)).2
  have hlip : ∀ t ∈ Icc (-η) η, |L₁ t - c| ≤ C * |t| := fun t ht => by
    simpa [hL₁, Real.norm_eq_abs] using (convex_Icc (-η) η).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (h₁ u hu).1) (fun u hu => (h₁ u hu).2) h0 ht
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), r < μ * η := gt_mem_nhds (by positivity)
  filter_upwards [eventually_lt_deriv_squeezedStep hc (C / μ), nhdsWithin_le_nhds hsmall,
    self_mem_nhdsWithin] with r hsteep hrμ hr0
  have hr0 : 0 < r := hr0
  set h : ℝ → ℝ := fun t => squeezedStep r (L₂ t) - L₁ t with hh
  -- zeros lie in the band
  have hzero : ∀ t ∈ Icc (-η) η, h t = 0 → |L₂ t| < r ∧ |L₁ t - c| ≤ C / μ * r := by
    intro t ht ht0
    have hin : |L₂ t| < r := by
      by_contra! hge
      obtain ⟨r₁, r₂⟩ := hrange t ht
      rcases le_abs.1 hge with hge | hge
      · simp only [hh, squeezedStep_of_ge hr0 hge] at ht0
        linarith
      · simp only [hh, squeezedStep_of_le hr0 (show L₂ t ≤ -r by linarith)] at ht0
        linarith
    have hbd : μ * |t| ≤ |L₂ t| := by
      rcases le_total 0 t with h | h
      · have := hmono 0 h0 t ht h
        rw [hL₂] at this
        rw [abs_of_nonneg h]
        linarith [le_abs_self (L₂ t)]
      · have := hmono t ht 0 h0 h
        rw [hL₂] at this
        rw [abs_of_nonpos h]
        linarith [neg_abs_le (L₂ t)]
    refine ⟨hin, (hlip t ht).trans ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith
  have hderiv : ∀ t ∈ Icc (-η) η,
      HasDerivAt h (deriv (squeezedStep r) (L₂ t) * deriv L₂ t - deriv L₁ t) t := fun t ht =>
    (((contDiff_squeezedStep hr0).differentiable (by simp) (L₂ t)).hasDerivAt.comp t
      (h₂ t ht).1.hasDerivAt).sub (h₁ t ht).1.hasDerivAt
  -- the step is steep between two zeros
  have hpos : ∀ a ∈ Icc (-η) η, ∀ b ∈ Icc (-η) η, h a = 0 → h b = 0 → ∀ t ∈ Icc a b,
      0 < deriv (squeezedStep r) (L₂ t) * deriv L₂ t - deriv L₁ t :=
        fun a ha b hb ha0 hb0 t ht => by
    have htI : t ∈ Icc (-η) η := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have m₁ : L₂ a ≤ L₂ t := by nlinarith [hmono a ha t htI ht.1, ht.1]
    have m₂ : L₂ t ≤ L₂ b := by nlinarith [hmono t htI b hb ht.2, ht.2]
    obtain ⟨a₁, a₂⟩ := abs_le.1 (hzero a ha ha0).2
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hzero b hb hb0).2
    have p₁ := monotone_squeezedStep hr0 m₁
    have p₂ := monotone_squeezedStep hr0 m₂
    simp only [hh, sub_eq_zero] at ha0 hb0
    obtain ⟨-, hs⟩ := hsteep (L₂ t) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hl := (abs_le.1 (h₁ t htI).2).2
    have hge := mul_le_mul_of_nonneg_left (h₂ t htI).2
      (monotone_squeezedStep hr0).deriv_nonneg (a := deriv (squeezedStep r) (L₂ t))
    have : C < deriv (squeezedStep r) (L₂ t) * μ := by rwa [← div_lt_iff₀ hμ]
    linarith
  have hcont : ContinuousOn h (Icc (-η) η) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have huniq : ∀ a ∈ Icc (-η) η, ∀ b ∈ Icc (-η) η, a < b → h a = 0 → h b ≠ 0 :=
    fun a ha b hb hab ha0 hb0 => by
    obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero hab (hcont.mono (Icc_subset_Icc ha.1 hb.2))
      (ha0.trans hb0.symm)
    rw [(hderiv s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩).deriv] at hs0
    linarith [hpos a ha b hb ha0 hb0 s (Ioo_subset_Icc_self hs)]
  obtain ⟨t₀, ht₀, hz⟩ : ∃ t ∈ Ioo (-η) η, h t = 0 := by
    have e₁ : L₂ (-η) ≤ -r := by
      have := hmono (-η) ⟨le_rfl, by linarith⟩ 0 h0 (by linarith)
      rw [hL₂] at this
      linarith
    have e₂ : r ≤ L₂ η := by
      have := hmono 0 h0 η ⟨by linarith, le_rfl⟩ hη.le
      rw [hL₂] at this
      linarith
    have hlo : h (-η) < 0 := by
      simp only [hh, squeezedStep_of_le hr0 e₁]
      linarith [(hrange (-η) ⟨le_rfl, by linarith⟩).1]
    have hhi : 0 < h η := by
      simp only [hh, squeezedStep_of_ge hr0 e₂]
      linarith [(hrange η ⟨by linarith, le_rfl⟩).2]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo (by linarith) hcont (mem_Ioo.2 ⟨hlo, hhi⟩)
    exact ⟨t, ht, ht0⟩
  have ht₀' := Ioo_subset_Icc_self ht₀
  refine ⟨t₀, ht₀, sub_eq_zero.1 hz, (hzero t₀ ht₀' hz).1,
    hpos t₀ ht₀' t₀ ht₀' hz hz t₀ ⟨le_rfl, le_rfl⟩, fun t ht hteq => ?_⟩
  rcases lt_trichotomy t t₀ with hlt | heq | hlt
  · exact absurd hz (huniq t (Ioo_subset_Icc_self ht) t₀ ht₀' hlt (sub_eq_zero.2 hteq))
  · exact heq
  · exact absurd (sub_eq_zero.2 hteq) (huniq t₀ ht₀' t (Ioo_subset_Icc_self ht) hlt hz)

end Canon
