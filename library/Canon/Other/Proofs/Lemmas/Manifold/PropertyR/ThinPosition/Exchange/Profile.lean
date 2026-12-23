import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Profiles near a level with one extremum or none

A function that rises through a thin band below a level, and later falls through it, is changed in
between to one that has one non-degenerate maximum below the level, at any prescribed point of an
interval around the change; one that falls through the band above and later through the band
below is changed to one that falls all the time.

## Main results

* `Canon.ThinPosition.exists_peak`, `Canon.ThinPosition.exists_descent`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.ThinPosition

/-- A weight that is one on `[A₁, B₁]` and zero outside `(A₀, B₀)`, rising and then falling. -/
lemma exists_weight {A₀ A₁ B₁ B₀ : ℝ} (hA : A₀ < A₁) (hB : B₁ < B₀) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc A₁ B₁, φ t = 1) ∧ (∀ t ≤ A₀, φ t = 0) ∧ (∀ t, B₀ ≤ t → φ t = 0) ∧
      (∀ t ≤ B₁, 0 ≤ deriv φ t) ∧ (∀ t, A₁ ≤ t → deriv φ t ≤ 0) := by
  set u : ℝ → ℝ := fun t => smoothTransition ((t - A₀) / (A₁ - A₀))
  set v : ℝ → ℝ := fun t => smoothTransition ((B₀ - t) / (B₀ - B₁))
  have hu : ContDiff ℝ ∞ u :=
    (Real.smoothTransition.contDiff).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hv : ContDiff ℝ ∞ v :=
    (Real.smoothTransition.contDiff).comp ((contDiff_const.sub contDiff_id).div_const _)
  have humono : Monotone u := fun s t hst =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hvmono : Antitone v := fun s t hst =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hu1 : ∀ t, A₁ ≤ t → u t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hv1 : ∀ t ≤ B₁, v t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hd : ∀ t, deriv (fun t => u t * v t) t = deriv u t * v t + u t * deriv v t := fun t =>
    deriv_mul (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)
  have hdv : ∀ t ≤ B₁, deriv v t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [hv1 t ht]; exact Real.smoothTransition.le_one _)
  have hdu : ∀ t, A₁ ≤ t → deriv u t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [hu1 t ht]; exact Real.smoothTransition.le_one _)
  refine ⟨fun t => u t * v t, hu.mul hv, fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp [hu1 t ht.1, hv1 t ht.2]
  · simp [u, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hA).le)]
  · simp [v, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hB).le)]
  · rw [hd, hdv t ht, mul_zero, add_zero]
    exact mul_nonneg humono.deriv_nonneg (Real.smoothTransition.nonneg _)
  · rw [hd, hdu t ht, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) hvmono.deriv_nonpos

/-- The derivative of a blend of two functions. -/
lemma deriv_blend {h P φ : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t)
    (hP : DifferentiableAt ℝ P t) (hφ : DifferentiableAt ℝ φ t) :
    deriv (fun t => h t + φ t * (P t - h t)) t =
      (1 - φ t) * deriv h t + φ t * deriv P t + deriv φ t * (P t - h t) := by
  have := hh.hasDerivAt.add (hφ.hasDerivAt.mul (hP.hasDerivAt.sub hh.hasDerivAt))
  refine this.deriv.trans ?_
  simp only [Pi.sub_apply]
  ring

/-- A function rising to a level and later falling from it is changed in between to one with a
single maximum, below the level, at a prescribed point. -/
theorem exists_peak {h : ℝ → ℝ} {t₀ a b t₁ y₀ δ : ℝ} (hh : ContDiff ℝ ∞ h) (hδ : 0 < δ)
    (h0a : t₀ < a) (hab : a < b) (hb1 : b < t₁) (hup : ∀ t ∈ Icc t₀ a, 0 < deriv h t)
    (hdown : ∀ t ∈ Icc b t₁, deriv h t < 0) (ht₀ : h t₀ = y₀ - δ) (ha : h a = y₀)
    (hb : h b = y₀) (ht₁ : h t₁ = y₀ - δ) :
    ∃ m₀ m₁, m₀ ∈ Ioo t₀ a ∧ m₁ ∈ Ioo b t₁ ∧ ∀ m ∈ Ioo m₀ m₁, ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧
      (∃ e > 0, ∀ t, t ≤ t₀ + e ∨ t₁ - e ≤ t → s t = h t) ∧
      (∀ t ∈ Ico t₀ m, 0 < deriv s t) ∧ deriv s m = 0 ∧ deriv (deriv s) m < 0 ∧
      (∀ t ∈ Ioc m t₁, deriv s t < 0) ∧ ∀ t ∈ Icc t₀ t₁, s t ∈ Ico (y₀ - δ) y₀ := by
  have hc := hh.continuous
  have hmonoL : StrictMonoOn h (Icc t₀ a) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hup t (Ioo_subset_Icc_self ht)
  have hmonoR : StrictAntiOn h (Icc b t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hdown t (Ioo_subset_Icc_self ht)
  obtain ⟨A, hA, hAv⟩ := intermediate_value_Ioo h0a.le hc.continuousOn
    (show y₀ - δ / 2 ∈ Ioo (h t₀) (h a) by rw [ht₀, ha]; constructor <;> linarith)
  obtain ⟨B, hB, hBv⟩ := intermediate_value_Ioo' hb1.le hc.continuousOn
    (show y₀ - δ / 2 ∈ Ioo (h t₁) (h b) by rw [ht₁, hb]; constructor <;> linarith)
  refine ⟨A, B, hA, hB, fun m hm => ?_⟩
  set κ := δ / (8 * (t₁ - t₀) ^ 2)
  have hκ : 0 < κ := div_pos hδ (mul_pos (by norm_num) (pow_pos (by linarith) 2))
  set P : ℝ → ℝ := fun t => y₀ - δ / 4 - κ * (t - m) ^ 2
  have hP : ∀ t, HasDerivAt P (-(2 * κ * (t - m))) t := fun t =>
    (((((hasDerivAt_id t).sub_const m).pow 2).const_mul κ).const_sub (y₀ - δ / 4)).congr_deriv
      (by simp; ring)
  have hPlow : ∀ t ∈ Icc t₀ t₁, y₀ - δ / 2 ≤ P t := fun t ht => by
    have hsq : (t - m) ^ 2 ≤ (t₁ - t₀) ^ 2 := by
      apply sq_le_sq'
      · linarith [ht.1, hm.2, hB.2]
      · linarith [ht.2, hm.1, hA.1]
    have hpos : (0 : ℝ) < (t₁ - t₀) ^ 2 := pow_pos (by linarith) 2
    have : κ * (t₁ - t₀) ^ 2 = δ / 8 := by
      simp only [κ]
      have : t₁ - t₀ ≠ 0 := by linarith
      field_simp
    have := mul_le_mul_of_nonneg_left hsq hκ.le
    simp only [P]
    linarith
  obtain ⟨φ, hφ, hφ01, hφ1, hφA, hφB, hφup, hφdown⟩ :=
    exists_weight (show (t₀ + A) / 2 < A by linarith [hA.1])
      (show B < (B + t₁) / 2 by linarith [hB.2])
  have hPc : ContDiff ℝ ∞ P :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  set s := fun t => h t + φ t * (P t - h t)
  have hs' : ∀ t, deriv s t =
      (1 - φ t) * deriv h t + φ t * (-(2 * κ * (t - m))) + deriv φ t * (P t - h t) := fun t => by
    rw [← (hP t).deriv]
    exact deriv_blend (hh.differentiable (by simp) t) (hP t).differentiableAt
      (hφ.differentiable (by simp) t)
  have hmid : ∀ t ∈ Icc A B, s t = P t := fun t ht => by simp [s, hφ1 t ht]
  have hsm : deriv s =ᶠ[𝓝 m] fun t => -(2 * κ * (t - m)) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
    have : s =ᶠ[𝓝 t] P := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using hmid x (Ioo_subset_Icc_self hx)
    rw [this.deriv_eq, (hP t).deriv]
  refine ⟨s, hh.add (hφ.mul (hPc.sub hh)), ⟨min (A - t₀) (t₁ - B) / 2, ?_, fun t ht => ?_⟩,
    fun t ht => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact half_pos (lt_min (by linarith [hA.1]) (by linarith [hB.2]))
  · have h1 := min_le_left (A - t₀) (t₁ - B)
    have h2 := min_le_right (A - t₀) (t₁ - B)
    simp only [s]
    rcases ht with ht | ht
    · rw [hφA t (by linarith), zero_mul, add_zero]
    · rw [hφB t (by linarith), zero_mul, add_zero]
  · rw [hs']
    rcases le_or_gt A t with hAt | hAt
    · rw [hφ1 t ⟨hAt, (ht.2.trans hm.2).le⟩]
      have hφ0 : deriv φ t = 0 := le_antisymm (hφdown t hAt) (hφup t (ht.2.trans hm.2).le)
      rw [hφ0]
      nlinarith [ht.2]
    · have h1 := hup t ⟨ht.1, (hAt.trans hA.2).le⟩
      have h2 : 0 < 2 * κ * (m - t) := mul_pos (by linarith) (by linarith [hm.1])
      have h3 : 0 ≤ P t - h t := by
        have := hmonoL ⟨ht.1, (hAt.trans hA.2).le⟩ ⟨hA.1.le, hA.2.le⟩ hAt
        linarith [hPlow t ⟨ht.1, by linarith [hA.2]⟩]
      have h4 := mul_nonneg (hφup t (by linarith [hm.1, hm.2])) h3
      rcases (hφ01 t).2.eq_or_lt with he | he
      · rw [he]; linarith
      · nlinarith [mul_pos (sub_pos.2 he) h1, (hφ01 t).1]
  · rw [hsm.eq_of_nhds]; simp
  · rw [hsm.deriv_eq]
    refine lt_of_eq_of_lt
      ((((hasDerivAt_id m).sub_const m).const_mul (2 * κ)).neg).deriv ?_
    linarith
  · rw [hs']
    rcases le_or_gt t B with hBt | hBt
    · rw [hφ1 t ⟨(hm.1.trans ht.1).le, hBt⟩]
      have hφ0 : deriv φ t = 0 :=
        le_antisymm (hφdown t (hm.1.trans ht.1).le) (hφup t hBt)
      rw [hφ0]
      nlinarith [ht.1]
    · have h1 := hdown t ⟨(hB.1.trans hBt).le, ht.2⟩
      have h2 : 0 < 2 * κ * (t - m) := mul_pos (by linarith) (by linarith [ht.1])
      have h3 : 0 ≤ P t - h t := by
        have := hmonoR ⟨hB.1.le, hB.2.le⟩ ⟨(hB.1.trans hBt).le, ht.2⟩ hBt
        linarith [hPlow t ⟨by linarith [hB.1], ht.2⟩]
      have h4 := mul_nonpos_of_nonpos_of_nonneg (hφdown t (by linarith [hm.1, hm.2])) h3
      rcases (hφ01 t).2.eq_or_lt with he | he
      · rw [he]; linarith
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 he) h1, (hφ01 t).1]
  · have hPu : P t ≤ y₀ - δ / 4 := by
      have := mul_nonneg hκ.le (sq_nonneg (t - m))
      simp only [P]
      linarith
    have hPl := hPlow t ht
    obtain ⟨hφ0, hφ1'⟩ := hφ01 t
    rcases lt_or_ge t A with hAt | hAt
    · have hl := hmonoL.monotoneOn ⟨le_rfl, h0a.le⟩ ⟨ht.1, (hAt.trans hA.2).le⟩ ht.1
      have hu := hmonoL ⟨ht.1, (hAt.trans hA.2).le⟩ ⟨hA.1.le, hA.2.le⟩ hAt
      constructor <;> simp only [s] <;> nlinarith
    rcases le_or_gt t B with hBt | hBt
    · rw [hmid t ⟨hAt, hBt⟩]
      constructor <;> linarith
    · have hl := hmonoR.antitoneOn ⟨(hB.1.trans hBt).le, ht.2⟩ ⟨hb1.le, le_rfl⟩ ht.2
      have hu := hmonoR ⟨hB.1.le, hB.2.le⟩ ⟨(hB.1.trans hBt).le, ht.2⟩ hBt
      constructor <;> simp only [s] <;> nlinarith

/-- A function falling to a level from above and later from it to below is changed in between to
one that falls all the time. -/
theorem exists_descent {h : ℝ → ℝ} {t₀ a b t₁ y₀ δ : ℝ} (hh : ContDiff ℝ ∞ h) (hδ : 0 < δ)
    (h0a : t₀ < a) (hab : a < b) (hb1 : b < t₁) (hleft : ∀ t ∈ Icc t₀ a, deriv h t < 0)
    (hright : ∀ t ∈ Icc b t₁, deriv h t < 0) (ht₀ : h t₀ = y₀ + δ) (ha : h a = y₀)
    (hb : h b = y₀) (ht₁ : h t₁ = y₀ - δ) :
    ∃ m₀ m₁, m₀ ∈ Ioo t₀ a ∧ m₁ ∈ Ioo b t₁ ∧ ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧
      (∃ e > 0, ∀ t, t ≤ t₀ + e ∨ t₁ - e ≤ t → s t = h t) ∧
      ∀ t ∈ Icc t₀ t₁, deriv s t < 0 := by
  have hc := hh.continuous
  have hmonoL : StrictAntiOn h (Icc t₀ a) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hleft t (Ioo_subset_Icc_self ht)
  have hmonoR : StrictAntiOn h (Icc b t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hright t (Ioo_subset_Icc_self ht)
  obtain ⟨A, hA, hAv⟩ := intermediate_value_Ioo' h0a.le hc.continuousOn
    (show y₀ + δ / 2 ∈ Ioo (h a) (h t₀) by rw [ht₀, ha]; constructor <;> linarith)
  obtain ⟨B, hB, hBv⟩ := intermediate_value_Ioo' hb1.le hc.continuousOn
    (show y₀ - δ / 2 ∈ Ioo (h t₁) (h b) by rw [ht₁, hb]; constructor <;> linarith)
  refine ⟨A, B, hA, hB, ?_⟩
  set κ := δ / (2 * (t₁ - t₀))
  have hκ : 0 < κ := div_pos hδ (by linarith)
  set P : ℝ → ℝ := fun t => y₀ + δ / 4 - κ * (t - t₀)
  have hP : ∀ t, HasDerivAt P (-κ) t := fun t =>
    ((((hasDerivAt_id t).sub_const t₀).const_mul κ).const_sub (y₀ + δ / 4)).congr_deriv
      (by simp)
  have hPin : ∀ t ∈ Icc t₀ t₁, y₀ - δ / 4 ≤ P t ∧ P t ≤ y₀ + δ / 4 := fun t ht => by
    have hpos : (0 : ℝ) < t₁ - t₀ := by linarith
    have : κ * (t₁ - t₀) = δ / 2 := by
      simp only [κ]
      field_simp
    have h1 := mul_le_mul_of_nonneg_left (show t - t₀ ≤ t₁ - t₀ by linarith [ht.2]) hκ.le
    have h2 := mul_nonneg hκ.le (sub_nonneg.2 ht.1)
    simp only [P]
    constructor <;> linarith
  obtain ⟨φ, hφ, hφ01, hφ1, hφA, hφB, hφup, hφdown⟩ :=
    exists_weight (show (t₀ + A) / 2 < A by linarith [hA.1])
      (show B < (B + t₁) / 2 by linarith [hB.2])
  have hPc : ContDiff ℝ ∞ P :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨fun t => h t + φ t * (P t - h t), hh.add (hφ.mul (hPc.sub hh)),
    ⟨min (A - t₀) (t₁ - B) / 2, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · exact half_pos (lt_min (by linarith [hA.1]) (by linarith [hB.2]))
  · have h1 := min_le_left (A - t₀) (t₁ - B)
    have h2 := min_le_right (A - t₀) (t₁ - B)
    rcases ht with ht | ht
    · simp [hφA t (by linarith)]
    · simp [hφB t (by linarith)]
  · rw [deriv_blend (hh.differentiable (by simp) t) (hP t).differentiableAt
      (hφ.differentiable (by simp) t), (hP t).deriv]
    obtain ⟨hφ0, hφ1'⟩ := hφ01 t
    rcases lt_or_ge t A with hAt | hAt
    · have hd := hleft t ⟨ht.1, (hAt.trans hA.2).le⟩
      have hu := hmonoL ⟨ht.1, (hAt.trans hA.2).le⟩ ⟨hA.1.le, hA.2.le⟩ hAt
      have h4 := mul_nonpos_of_nonneg_of_nonpos (hφup t (by linarith [hA.2, hB.1]))
        (show P t - h t ≤ 0 by linarith [(hPin t ht).2])
      rcases hφ1'.eq_or_lt with he | he
      · rw [he]; linarith
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 he) hd]
    rcases le_or_gt t B with hBt | hBt
    · rw [hφ1 t ⟨hAt, hBt⟩, le_antisymm (hφdown t hAt) (hφup t hBt)]
      linarith
    · have hd := hright t ⟨(hB.1.trans hBt).le, ht.2⟩
      have hu := hmonoR ⟨hB.1.le, hB.2.le⟩ ⟨(hB.1.trans hBt).le, ht.2⟩ hBt
      have h4 := mul_nonpos_of_nonpos_of_nonneg (hφdown t (by linarith [hA.2, hB.1]))
        (show 0 ≤ P t - h t by linarith [(hPin t ht).1])
      rcases hφ1'.eq_or_lt with he | he
      · rw [he]; linarith
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 he) hd]

end Canon.ThinPosition

end
