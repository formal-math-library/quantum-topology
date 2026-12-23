import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Changing the sign of a function on one side of an isolated zero

A smooth function with an isolated zero is changed only near it, and only a little, into one which
has near that zero one more, simple, zero on a chosen side.

## Main results

* `Canon.exists_flip_graph`: the changed function.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon

/-- A smooth function with an isolated zero at the origin is changed by less than `η` and only
within `ρ` of it so that there it has one more zero, a simple one, on the positive side. -/
theorem exists_flip_graph_right {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = 0) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hne : ∀ x, 0 < |x| → |x| ≤ ρ → p x ≠ 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ H 0 = 0 ∧ (∀ x, ρ ≤ |x| → H x = p x) ∧
      (∀ x, |H x - p x| ≤ η) ∧
      ∃ x₁, 0 < x₁ ∧ x₁ < ρ ∧ H x₁ = 0 ∧ deriv H x₁ ≠ 0 ∧
        ∀ x, 0 < |x| → |x| ≤ ρ → x ≠ x₁ → H x ≠ 0 := by
  -- a radius on which everything is small
  obtain ⟨b, hb, hbρ, hbsmall⟩ : ∃ b > 0, b ≤ ρ ∧
      ∀ x, |x| ≤ b → |p x| ≤ η / 4 ∧ expNegInvGlue x ≤ η / 4 ∧ expNegInvGlue (-x) ≤ η / 4 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), |p x| < η / 4 ∧ expNegInvGlue x < η / 4 ∧
        expNegInvGlue (-x) < η / 4 := by
      have hf : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous
      refine ((hp.continuous.abs.tendsto' 0 0 (by simp [hp0])).eventually
        (gt_mem_nhds (by positivity))).and (((hf.tendsto' 0 0 expNegInvGlue.zero).eventually
          (gt_mem_nhds (by positivity))).and ?_)
      exact ((hf.comp continuous_neg).tendsto' 0 0 (by simp [expNegInvGlue.zero])).eventually
        (gt_mem_nhds (by positivity))
    obtain ⟨b, hb, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    refine ⟨min b ρ, lt_min hb hρ, min_le_right _ _, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsub (show x ∈ Metric.closedBall 0 b by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx.trans (min_le_left _ _))
    exact ⟨h1.le, h2.le, h3.le⟩
  -- the two signs
  obtain ⟨l, hl, hlp⟩ : ∃ l : ℝ, (l = 1 ∨ l = -1) ∧ ∀ x ∈ Ico (-b) 0, 0 < l * p x := by
    have hne' : ∀ x ∈ Ico (-b) 0, p x ≠ 0 := fun x hx => hne x (abs_pos.2 hx.2.ne)
      (by rw [abs_of_neg hx.2]; linarith [hx.1])
    have hb' : -b ∈ Ico (-b) 0 := ⟨le_rfl, by linarith⟩
    rcases (hne' _ hb').lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun x hx => ?_⟩
      by_contra hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ico.intermediate_value hb' hx hp.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p (-b)) (p x) from ⟨h.le, by linarith⟩)
      exact hne' z hz hz0
    · refine ⟨1, .inl rfl, fun x hx => ?_⟩
      by_contra hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ico.intermediate_value hx hb' hp.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p x) (p (-b)) from ⟨by linarith, h.le⟩)
      exact hne' z hz hz0
  obtain ⟨k, hk, hkp⟩ : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ ∀ x ∈ Ioc 0 b, 0 < k * p x := by
    have hne' : ∀ x ∈ Ioc 0 b, p x ≠ 0 := fun x hx => hne x (abs_pos.2 hx.1.ne')
      (by rw [abs_of_pos hx.1]; linarith [hx.2])
    have hb' : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
    rcases (hne' _ hb').lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun x hx => ?_⟩
      by_contra hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioc.intermediate_value hb' hx hp.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p b) (p x) from ⟨h.le, by linarith⟩)
      exact hne' z hz hz0
    · refine ⟨1, .inl rfl, fun x hx => ?_⟩
      by_contra hcon
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioc.intermediate_value hx hb' hp.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p x) (p b) from ⟨by linarith, h.le⟩)
      exact hne' z hz hz0
  -- the flat model, the two cut-offs and the part on the right
  let φ : ContDiffBump (0 : ℝ) := ⟨b / 2, b, half_pos hb, half_lt_self hb⟩
  set f : ℝ → ℝ := expNegInvGlue with hfdef
  have hfs : ContDiff ℝ ∞ f := expNegInvGlue.contDiff
  set σ : ℝ → ℝ := fun x => Real.smoothTransition ((b / 2 - x) / (b / 4)) with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hσ0 : ∀ x, b / 2 ≤ x → σ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  set H : ℝ → ℝ := fun x =>
    (1 - φ x) * p x + φ x * (l * f (-x) + k * f x) - 2 * σ x * (φ x * (k * f x)) with hH
  have hφ1 : ∀ x, |x| ≤ b / 2 → φ x = 1 := fun x hx =>
    φ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  have hφ0 : ∀ x, b ≤ |x| → φ x = 0 := fun x hx =>
    φ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  have hf0 : ∀ x, x ≤ 0 → f x = 0 := fun x hx => expNegInvGlue.zero_of_nonpos hx
  have hHs : ContDiff ℝ ∞ H :=
    (((contDiff_const.sub φ.contDiff).mul hp).add (φ.contDiff.mul
      ((contDiff_const.mul (hfs.comp contDiff_neg)).add (contDiff_const.mul hfs)))).sub
      ((contDiff_const.mul hσs).mul (φ.contDiff.mul (contDiff_const.mul hfs)))
  have hmid : ∀ x ∈ Ioo 0 (b / 2), H x = k * f x * (1 - 2 * σ x) := fun x hx => by
    simp only [hH]
    rw [hφ1 x (by rw [abs_of_pos hx.1]; linarith [hx.2]), hf0 (-x) (by linarith [hx.1])]
    ring
  set x₁ := 3 * b / 8 with hx₁
  have hσ1 : σ x₁ = 1 / 2 := by
    simp only [hσ, hx₁]
    rw [show (b / 2 - 3 * b / 8) / (b / 4) = 1 / 2 by field_simp; ring, smoothTransition_half]
  have hx₁mem : x₁ ∈ Ioo 0 (b / 2) := ⟨by positivity, by rw [hx₁]; linarith⟩
  have hfx₁ : 0 < f x₁ := expNegInvGlue.pos_of_pos hx₁mem.1
  refine ⟨H, hHs, ?_, fun x hx => ?_, fun x => ?_, x₁, hx₁mem.1,
    by linarith [hx₁mem.2], ?_, ?_, fun x hx0 hxρ hx1 => ?_⟩
  · simp [hH, hφ1 0 (by simp; linarith), hf0 0 le_rfl]
  · simp only [hH]
    rw [hφ0 x (hbρ.trans hx)]
    ring
  · rcases lt_or_ge b |x| with hxb | hxb
    · simp only [hH]
      rw [hφ0 x hxb.le]
      simpa using hη.le
    · obtain ⟨h1, h2, h3⟩ := hbsmall x hxb
      have hl1 : |l| = 1 := by rcases hl with h | h <;> simp [h]
      have hk1 : |k| = 1 := by rcases hk with h | h <;> simp [h]
      have hφa : |φ x| ≤ 1 := abs_le.2 ⟨by linarith [φ.nonneg (x := x)], φ.le_one⟩
      have e1 : H x - p x = φ x * (l * f (-x) + k * f x - p x - 2 * σ x * (k * f x)) := by
        simp only [hH]; ring
      rw [e1, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hφa).trans ?_
      have a1 : |l * f (-x)| ≤ η / 4 := by
        rw [abs_mul, hl1, one_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]; exact h3
      have a3 : |2 * σ x * (k * f x) - k * f x| ≤ η / 4 := by
        rw [show 2 * σ x * (k * f x) - k * f x = (2 * σ x - 1) * (k * f x) by ring, abs_mul,
          abs_mul k, hk1, one_mul, abs_of_nonneg (expNegInvGlue.nonneg x)]
        refine (mul_le_of_le_one_left (expNegInvGlue.nonneg x) ?_).trans h2
        rw [abs_le]
        have := Real.smoothTransition.nonneg ((b / 2 - x) / (b / 4))
        have := Real.smoothTransition.le_one ((b / 2 - x) / (b / 4))
        simp only [hσ]
        constructor <;> linarith
      rw [show l * f (-x) + k * f x - p x - 2 * σ x * (k * f x) =
        l * f (-x) - p x - (2 * σ x * (k * f x) - k * f x) by ring]
      linarith [abs_sub (l * f (-x) - p x) (2 * σ x * (k * f x) - k * f x),
        abs_sub (l * f (-x)) (p x)]
  · rw [hmid x₁ hx₁mem, hσ1]
    ring
  · have hev : H =ᶠ[𝓝 x₁] fun x => k * f x * (1 - 2 * σ x) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx₁mem) hmid
    have hd : deriv σ x₁ = deriv Real.smoothTransition (1 / 2) * -(1 / (b / 4)) := by
      have h := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
        ((b / 2 - x₁) / (b / 4))).hasDerivAt.comp x₁
        (((hasDerivAt_id x₁).const_sub (b / 2)).div_const (b / 4))
      rw [show σ = Real.smoothTransition ∘ fun x => (b / 2 - id x) / (b / 4) from rfl, h.deriv,
        show (b / 2 - x₁) / (b / 4) = 1 / 2 by rw [hx₁]; field_simp; ring]
      ring
    have h2 := ((hfs.differentiable (by simp) x₁).hasDerivAt.const_mul k).mul
      (((hσs.differentiable (by simp) x₁).hasDerivAt.const_mul 2).const_sub 1)
    rw [hev.deriv_eq, show (fun x => k * f x * (1 - 2 * σ x)) =
      (fun y => k * f y) * fun x => 1 - 2 * σ x from rfl, h2.deriv, hσ1, hd]
    have hT := deriv_smoothTransition_pos (x := 1 / 2) (by norm_num) (by norm_num)
    have hk0 : k ≠ 0 := by rcases hk with h | h <;> simp [h]
    simp only [mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), sub_self, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero hk0 hfx₁.ne')
      (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero hT.ne'
        (neg_ne_zero.2 (one_div_ne_zero (by linarith))))))
  · rcases lt_or_ge |x| b with hxb | hxb
    swap
    · simp only [hH]
      rw [hφ0 x hxb]
      simpa using hne x hx0 hxρ
    have hφn : 0 ≤ φ x := φ.nonneg
    have hφl : φ x ≤ 1 := φ.le_one
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · intro h0
      have h1 := hlp x ⟨by linarith [abs_lt.1 hxb], hx⟩
      have h2 : 0 < f (-x) := expNegInvGlue.pos_of_pos (by linarith)
      have h3 : l * H x = (1 - φ x) * (l * p x) + φ x * (l * l * f (-x)) := by
        simp only [hH, hf0 x hx.le]; ring
      rw [h0, mul_zero, show l * l = 1 by rcases hl with h | h <;> simp [h], one_mul] at h3
      rcases eq_or_lt_of_le hφn with h | h
      · rw [← h] at h3; linarith
      · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hφl) h1.le]
    · simp at hx0
    · rcases lt_or_ge x (b / 2) with hxm | hxm
      · rw [hmid x ⟨hx, hxm⟩]
        refine mul_ne_zero (mul_ne_zero (by rcases hk with h | h <;> simp [h])
          (expNegInvGlue.pos_of_pos hx).ne') fun h => hx1 ?_
        have h' : Real.smoothTransition ((b / 2 - x) / (b / 4)) = 1 / 2 := by
          simp only [hσ] at h; linarith
        have hy0 : 0 < (b / 2 - x) / (b / 4) := div_pos (by linarith) (by linarith)
        have hy1 : (b / 2 - x) / (b / 4) < 1 := by
          by_contra hy
          rw [Real.smoothTransition.one_of_one_le (not_lt.1 hy)] at h'
          norm_num at h'
        have h'' := smoothTransition_strictMonoOn.injOn ⟨hy0.le, hy1.le⟩
          (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
          (h'.trans smoothTransition_half.symm)
        rw [div_eq_iff (by linarith)] at h''
        rw [hx₁]
        linarith
      · intro h0
        have h1 := hkp x ⟨hx, by linarith [abs_lt.1 hxb]⟩
        have h2 : 0 < f x := expNegInvGlue.pos_of_pos hx
        have h3 : k * H x = (1 - φ x) * (k * p x) + φ x * (k * k * f x) := by
          simp only [hH, hσ0 x hxm, hf0 (-x) (by linarith)]; ring
        rw [h0, mul_zero, show k * k = 1 by rcases hk with h | h <;> simp [h], one_mul] at h3
        rcases eq_or_lt_of_le hφn with h | h
        · rw [← h] at h3; linarith
        · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hφl) h1.le]

/-- A smooth function with an isolated zero at the origin is changed by less than `η` and only
within `ρ` of it so that there it has one more zero, a simple one, on the side of `s`. -/
theorem exists_flip_graph {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = 0) {ρ η s : ℝ}
    (hs : s = 1 ∨ s = -1) (hρ : 0 < ρ) (hη : 0 < η)
    (hne : ∀ x, 0 < |x| → |x| ≤ ρ → p x ≠ 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ H 0 = 0 ∧ (∀ x, ρ ≤ |x| → H x = p x) ∧
      (∀ x, |H x - p x| ≤ η) ∧
      ∃ x₁, 0 < s * x₁ ∧ |x₁| < ρ ∧ H x₁ = 0 ∧ deriv H x₁ ≠ 0 ∧
        ∀ x, 0 < |x| → |x| ≤ ρ → x ≠ x₁ → H x ≠ 0 := by
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have ha : ∀ x, |s * x| = |x| := fun x => by rcases hs with h | h <;> simp [h]
  have hp' : ContDiff ℝ ∞ fun x => p (s * x) := hp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨H, hH, hH0, hHp, hHη, x₁, h1, h2, h3, h4, h5⟩ := exists_flip_graph_right
    hp' (by simp [hp0]) hρ hη fun x hx hxρ => hne _ (by rwa [ha]) (by rwa [ha])
  refine ⟨fun x => H (s * x), hH.comp (contDiff_const.mul contDiff_id), by simp [hH0],
    fun x hx => by simp [hHp (s * x) (by rwa [ha]), ← mul_assoc, hs2],
    fun x => by simpa [← mul_assoc, hs2] using hHη (s * x), s * x₁,
    by rwa [← mul_assoc, hs2, one_mul], by rwa [ha, abs_of_pos h1],
    by simpa [← mul_assoc, hs2] using h3, ?_, fun x hx hxρ hne' =>
      h5 (s * x) (by rwa [ha]) (by rwa [ha]) fun e => hne' (by rw [← e, ← mul_assoc, hs2, one_mul])⟩
  rw [deriv_comp_mul_left (f := H), ← mul_assoc, hs2, one_mul, smul_eq_mul]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one hs2) h4

end Canon

end
