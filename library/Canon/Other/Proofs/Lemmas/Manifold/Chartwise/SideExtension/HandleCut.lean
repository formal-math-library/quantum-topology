import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cutting a side along a meridian disc

In a meridian chart the side is the solid cylinder. Cutting it along a slab round the disc gives
the side of a function that has, in the chart, the signs of a fixed model: negative on the middle
plane, and the old function where the slab ends.

## Main definitions

* `Canon.Chartwise.IsMeridianChart`, `Canon.Chartwise.slab`, `Canon.Chartwise.handleModel`,
  `Canon.Chartwise.IsHandleCut`

## Main results

* `Canon.Chartwise.exists_slab_subset`, `Canon.Chartwise.IsMeridianChart.exists_cutFunction`,
  `Canon.Chartwise.IsMeridianChart.exists_isHandleCut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth chart about a round disc in which the side `0 < h` is the open solid cylinder and its
edge the cylinder. -/
structure IsMeridianChart (h : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target
  disc_subset : closedBall 0 1 ×ˢ {0} ⊆ e.source
  pos_iff : ∀ p ∈ e.source, 0 < h (e p) ↔ ‖p.1‖ < 1
  eq_zero_iff : ∀ p ∈ e.source, h (e p) = 0 ↔ ‖p.1‖ = 1

/-- The closed neighbourhood of the disc within which the cut is made. -/
def slab (τ : ℝ) : Set (ℂ × ℝ) := closedBall 0 (1 + τ) ×ˢ Icc (-τ) τ

/-- The shape of the side after the cut: nothing in the middle plane, the solid cylinder above and
below the height `τ`. -/
def handleModel (τ : ℝ) (p : ℂ × ℝ) : ℝ :=
  1 - ‖p.1‖ ^ 2 - 2 * Real.exp 1 * expNegInvGlue (1 - (p.2 / τ) ^ 2)

/-- The function `h₁` cuts the side `0 ≤ h` along the slab of thickness `τ` in the chart. -/
structure IsHandleCut (h : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ) (h₁ : N → ℝ) :
    Prop where
  pos : 0 < τ
  slab_subset : slab τ ⊆ e.source
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₁
  regular : ∀ x, h₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₁ x ≠ 0
  pos_iff_chart : ∀ p ∈ e.source, 0 < h₁ (e p) ↔ 0 < handleModel τ p
  eq_zero_iff_chart : ∀ p ∈ e.source, h₁ (e p) = 0 ↔ handleModel τ p = 0
  pos_iff : ∀ x ∉ e '' slab τ, 0 < h₁ x ↔ 0 < h x
  eq_zero_iff : ∀ x ∉ e '' slab τ, h₁ x = 0 ↔ h x = 0

/-- The slab is compact. -/
theorem isCompact_slab (τ : ℝ) : IsCompact (slab τ) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- Thin slabs lie in any neighbourhood of the disc. -/
theorem exists_slab_subset {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hD : closedBall 0 1 ×ˢ {0} ⊆ U) :
    ∃ τ₀ > (0 : ℝ), ∀ τ, τ ≤ τ₀ → slab τ ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_singleton).exists_thickening_subset_open hU hD
  refine ⟨δ / 2, half_pos hδ, fun τ hτ p ⟨hp1, hp2⟩ => hsub ?_⟩
  have hp1' := mem_closedBall_zero_iff.1 hp1
  have hd2 : dist p.2 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact ((abs_le.2 hp2).trans hτ).trans_lt (half_lt_self hδ)
  by_cases h : ‖p.1‖ ≤ 1
  · refine mem_thickening_iff.2 ⟨(p.1, 0), ⟨mem_closedBall_zero_iff.2 h, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hd2
  · have h0 : 0 < ‖p.1‖ := zero_lt_one.trans (not_le.1 h)
    refine mem_thickening_iff.2 ⟨(‖p.1‖⁻¹ • p.1, 0), ⟨?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rw [Prod.dist_eq]
      refine max_lt ?_ hd2
      rw [dist_eq_norm, show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by
          rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (not_le.1 h).le)), sub_mul,
        one_mul, inv_mul_cancel₀ h0.ne']
      linarith

/-- The model is smooth. -/
theorem contDiff_handleModel (τ : ℝ) : ContDiff ℝ ∞ (handleModel τ) :=
  (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).sub
    (contDiff_const.mul (expNegInvGlue.contDiff.comp
      (contDiff_const.sub ((contDiff_snd.div_const τ).pow 2))))

/-- The model never exceeds the cylinder's equation. -/
theorem handleModel_le (τ : ℝ) (p : ℂ × ℝ) : handleModel τ p ≤ 1 - ‖p.1‖ ^ 2 :=
  sub_le_self _ (mul_nonneg (by positivity) (expNegInvGlue.nonneg _))

/-- Beyond the height `τ` the model is the cylinder's equation. -/
theorem handleModel_of_le {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : τ ≤ |p.2|) :
    handleModel τ p = 1 - ‖p.1‖ ^ 2 := by
  have h1 : 1 ≤ (p.2 / τ) ^ 2 := by
    rw [← sq_abs, abs_div, abs_of_pos hτ]
    exact one_le_pow₀ ((one_le_div hτ).2 hp)
  rw [handleModel, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- The model is negative on the middle plane. -/
theorem handleModel_neg {τ : ℝ} (w : ℂ) : handleModel τ (w, 0) < 0 := by
  have h1 : expNegInvGlue (1 - ((0 : ℝ) / τ) ^ 2) = Real.exp (-1) := by
    simp [expNegInvGlue]
  have h2 : 2 * Real.exp 1 * Real.exp (-1) = 2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [handleModel, h1, h2]
  linarith [sq_nonneg ‖w‖]

/-- Outside the slab the model has the signs of the cylinder's equation. -/
theorem handleModel_iff_of_notMem {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : p ∉ slab τ) :
    (0 < handleModel τ p ↔ ‖p.1‖ < 1) ∧ (handleModel τ p = 0 ↔ ‖p.1‖ = 1) := by
  have h0 := norm_nonneg p.1
  by_cases h : τ ≤ |p.2|
  · rw [handleModel_of_le hτ h]
    constructor <;> constructor <;> intro h1 <;> nlinarith
  · have h1 : 1 + τ < ‖p.1‖ := not_le.1 fun h2 =>
      hp ⟨mem_closedBall_zero_iff.2 h2, abs_le.1 (not_le.1 h).le⟩
    have h2 : handleModel τ p < 0 := (handleModel_le τ p).trans_lt (by nlinarith)
    exact ⟨iff_of_false h2.not_gt (by linarith), iff_of_false h2.ne (by linarith)⟩

/-- The zero level of the model is regular. -/
theorem fderiv_handleModel_ne_zero {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : handleModel τ p = 0) :
    fderiv ℝ (handleModel τ) p ≠ 0 := fun hd => by
  have hh := ((contDiff_handleModel τ).differentiable (by simp) p).hasFDerivAt
  rw [hd] at hh
  by_cases hw : p.1 = 0
  · -- along the axis the glue function has non-zero slope where it takes the value needed
    set x := 1 - (p.2 / τ) ^ 2
    have hval : 2 * Real.exp 1 * expNegInvGlue x = 1 := by
      simp only [handleModel, hw, norm_zero] at hp
      linarith
    have hx : 0 < x := not_le.1 fun hle => by
      rw [expNegInvGlue.zero_of_nonpos hle, mul_zero] at hval
      exact zero_ne_one hval
    have hz : p.2 ≠ 0 := fun h => by
      have h2 : p = (p.1, 0) := Prod.ext rfl h
      rw [h2] at hp
      exact (handleModel_neg p.1).ne hp
    have hz' : HasDerivAt (fun u : ℝ => 1 - (u / τ) ^ 2) (-(2 * (p.2 / τ) * (1 / τ))) p.2 := by
      simpa using (((hasDerivAt_id' p.2).div_const τ).pow 2).const_sub 1
    have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
        simpa using ((hasDerivAt_inv hx.ne').neg).exp
      exact h1.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun y hy => by
        simp [expNegInvGlue, hy.not_ge])
    have hfull := ((hg.comp p.2 hz').const_mul (2 * Real.exp 1)).const_sub (1 - ‖p.1‖ ^ 2)
    have hl : HasDerivAt (fun u : ℝ => ((p.1, u) : ℂ × ℝ)) (0, 1) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    have hline := hh.comp_hasDerivAt_of_eq p.2 hl (by simp)
    have h0 := hfull.unique hline
    simp only [_root_.zero_apply, neg_eq_zero, mul_eq_zero, Real.exp_ne_zero, inv_eq_zero,
      pow_eq_zero_iff two_ne_zero, hx.ne', one_div, hτ.ne', div_eq_zero_iff, hz, two_ne_zero,
      or_self] at h0
  · -- elsewhere the radial derivative does not vanish
    have h1 : HasDerivAt (fun s : ℝ => handleModel τ (s • p.1, p.2)) (-(2 * ‖p.1‖ ^ 2)) 1 := by
      have h := (((hasDerivAt_id' (1 : ℝ)).smul_const p.1).norm_sq).const_sub 1
      have h' := h.sub_const (2 * Real.exp 1 * expNegInvGlue (1 - (p.2 / τ) ^ 2))
      simp only [one_smul, real_inner_self_eq_norm_sq] at h'
      exact h'
    have hl : HasDerivAt (fun s : ℝ => ((s • p.1, p.2) : ℂ × ℝ)) ((1 : ℝ) • p.1, 0) 1 :=
      HasDerivAt.prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const p.1) (hasDerivAt_const (1 : ℝ) p.2)
    have h2 := hh.comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
    have h0 := h1.unique h2
    simp [hw] at h0

/-- A function can be cut along a slab in a meridian chart: the cut keeps it near every point off
the chart and has no critical zero where the function has none. -/
theorem IsMeridianChart.exists_cutFunction [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : IsMeridianChart h e) {τ : ℝ} (hτ : 0 < τ)
    (hsub : slab τ ⊆ e.source) : ∃ h₁ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₁ ∧
      (∀ p ∈ e.source, (0 < h₁ (e p) ↔ 0 < handleModel τ p) ∧
        (h₁ (e p) = 0 ↔ handleModel τ p = 0)) ∧
      (∀ x ∉ e '' slab τ, (0 < h₁ x ↔ 0 < h x) ∧ (h₁ x = 0 ↔ h x = 0)) ∧
      (∀ x ∉ e.target, h₁ =ᶠ[𝓝 x] h) ∧
      ∀ x, (h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) → h₁ x = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₁ x ≠ 0 := by
  classical
  obtain ⟨b, hb, hb1, hbc, hbs⟩ := exists_contDiff_bump (isCompact_slab τ) e.open_source hsub
  set χ : ℂ × ℝ → ℝ := Real.smoothTransition ∘ b
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hb
  have hχc : HasCompactSupport χ := hbc.comp_left Real.smoothTransition.zero
  have hχs : tsupport χ ⊆ e.source :=
    (tsupport_comp_subset Real.smoothTransition.zero b).trans hbs
  have hclosed : IsClosed (e '' tsupport χ) :=
    (hχc.isCompact.image_of_continuousOn (e.continuousOn.mono hχs)).isClosed
  let h₁ : N → ℝ := fun x => if x ∈ e.target then
    (1 - χ (e.symm x)) * h x + χ (e.symm x) * handleModel τ (e.symm x) else h x
  have hin : ∀ p ∈ e.source, h₁ (e p) = (1 - χ p) * h (e p) + χ p * handleModel τ p :=
    fun p hp => by simp only [h₁, if_pos (e.map_source hp), e.left_inv hp]
  have hout : ∀ x ∉ e '' tsupport χ, h₁ x = h x := fun x hx => by
    by_cases hxe : x ∈ e.target
    · simp only [h₁, if_pos hxe]
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx ⟨_, h', e.right_inv hxe⟩]
      ring
    · exact if_neg hxe
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₁ := fun x => by
    by_cases hxe : x ∈ e.target
    · have h1 := he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hxe)
      have hc := hχ.contMDiff.contMDiffAt.comp x h1
      have hm := (contDiff_handleModel τ).contMDiff.contMDiffAt.comp x h1
      exact (((contMDiffAt_const.sub hc).mul hh.contMDiffAt).add (hc.mul hm)).congr_of_eventuallyEq
        (eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy => if_pos hy)
    · exact hh.contMDiffAt.congr_of_eventuallyEq (eventually_of_mem (hclosed.isOpen_compl.mem_nhds
        fun ⟨p, hp, hpx⟩ => hxe (hpx ▸ e.map_source (hχs hp))) hout)
  have hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ1 : ∀ p ∈ slab τ, χ p = 1 := fun p hp => by simp [χ, hb1.self_of_nhdsSet p hp]
  -- outside the slab the two functions have the same signs
  have hsame : ∀ p ∈ e.source, p ∉ slab τ → (0 < h (e p) ↔ 0 < handleModel τ p) ∧
      (h (e p) = 0 ↔ handleModel τ p = 0) := fun p hp hps => by
    obtain ⟨h1, h2⟩ := handleModel_iff_of_notMem hτ hps
    exact ⟨(he.pos_iff p hp).trans h1.symm, (he.eq_zero_iff p hp).trans h2.symm⟩
  have hchart : ∀ p ∈ e.source, (0 < h₁ (e p) ↔ 0 < handleModel τ p) ∧
      (h₁ (e p) = 0 ↔ handleModel τ p = 0) := fun p hp => by
    rw [hin p hp]
    by_cases hps : p ∈ slab τ
    · simp [hχ1 p hps]
    obtain ⟨h1, h2⟩ := hsame p hp hps
    obtain ⟨hc0, hc1⟩ := hχ01 p
    have hc1' : 0 ≤ 1 - χ p := by linarith
    rcases lt_trichotomy (handleModel τ p) 0 with hm | hm | hm
    · have hh0 : h (e p) < 0 :=
        (not_lt.1 fun h' => hm.not_gt (h1.1 h')).lt_of_ne fun h' => hm.ne (h2.1 h')
      have : (1 - χ p) * h (e p) + χ p * handleModel τ p < 0 := by
        rcases hc1.lt_or_eq with hlt | heq
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) hh0)
            (mul_nonpos_of_nonneg_of_nonpos hc0 hm.le)
        · simp [heq, hm]
      exact ⟨iff_of_false this.not_gt hm.not_gt, iff_of_false this.ne hm.ne⟩
    · simp [h2.2 hm, hm]
    · have hh0 := h1.2 hm
      have : 0 < (1 - χ p) * h (e p) + χ p * handleModel τ p := by
        rcases hc1.lt_or_eq with hlt | heq
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hh0) (mul_nonneg hc0 hm.le)
        · simp [heq, hm]
      exact ⟨iff_of_true this hm, iff_of_false this.ne' hm.ne'⟩
  have hoff : ∀ x ∉ e '' slab τ, (0 < h₁ x ↔ 0 < h x) ∧ (h₁ x = 0 ↔ h x = 0) := fun x hx => by
    by_cases hxe : x ∈ e.target
    · have hp := e.map_target hxe
      have hps : e.symm x ∉ slab τ := fun h' => hx ⟨_, h', e.right_inv hxe⟩
      obtain ⟨h1, h2⟩ := hchart _ hp
      obtain ⟨h3, h4⟩ := hsame _ hp hps
      rw [e.right_inv hxe] at h1 h2 h3 h4
      exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    · simp only [h₁, if_neg hxe, and_self, iff_self]
  refine ⟨h₁, hsmooth, hchart, hoff, fun x hx => eventually_of_mem (hclosed.isOpen_compl.mem_nhds
    fun ⟨p, hp, hpx⟩ => hx (hpx ▸ e.map_source (hχs hp))) hout, fun x hreg hx0 hd => ?_⟩
  by_cases hxe : x ∈ e.target
  · -- in the chart the derivative is a positive combination of two derivatives of one sign
    set p := e.symm x
    have hp : p ∈ e.source := e.map_target hxe
    have hpx : e p = x := e.right_inv hxe
    have hm0 : handleModel τ p = 0 := (hchart p hp).2.1 (hpx.symm ▸ hx0)
    have hhe : ContDiffAt ℝ ∞ (fun q => h (e q)) p := contMDiffAt_iff_contDiffAt.1
      (hh.contMDiffAt.comp p (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)))
    have hH := (hhe.differentiableAt (by simp)).hasFDerivAt
    have hM := ((contDiff_handleModel τ).differentiable (by simp) p).hasFDerivAt
    have hC := (hχ.differentiable (by simp) p).hasFDerivAt
    have hF : HasFDerivAt (fun q => h₁ (e q)) (0 : (ℂ × ℝ) →L[ℝ] ℝ) p := by
      have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h₁ (e p) :=
        (hsmooth (e p)).mdifferentiableAt (by simp)
      have h2 := (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
        (n := ∞) (by simp)
      have h3 := (h1.hasMFDerivAt.comp p h2.hasMFDerivAt)
      have hd' : ∀ y, y = x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₁ y = 0 := fun y hy => by
        subst hy
        exact hd
      rw [hd' _ hpx] at h3
      refine hasMFDerivAt_iff_hasFDerivAt.1 (h3.congr_mfderiv ?_)
      exact ContinuousLinearMap.zero_comp _
    have hF' : HasFDerivAt (fun q => (1 - χ q) * h (e q) + χ q * handleModel τ q) _ p :=
      ((hC.const_sub 1).mul hH).add (hC.mul hM)
    have heq := hF'.unique (hF.congr_of_eventuallyEq
      (eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => (hin q hq).symm))
    by_cases hps : p ∈ slab τ
    · refine fderiv_handleModel_ne_zero hτ hm0 (ContinuousLinearMap.ext fun v => ?_)
      have hχflat : fderiv ℝ χ p = 0 := by
        have h1 : χ =ᶠ[𝓝 p] fun _ => 1 := (hb1.filter_mono (nhds_le_nhdsSet hps)).mono
          fun q hq => by simp [χ, hq]
        rw [h1.fderiv_eq, fderiv_fun_const]
        rfl
      have := DFunLike.congr_fun heq v
      simpa [hχ1 p hps, hχflat] using this
    · obtain ⟨hs1, hs2⟩ := hsame p hp hps
      have hh0 : h (e p) = 0 := hs2.2 hm0
      -- the two derivatives are non-negative where the other is positive
      obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ (handleModel τ) p v := by
        obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (handleModel τ) p v ≠ 0 := by
          by_contra! hall
          exact fderiv_handleModel_ne_zero hτ hm0 (ContinuousLinearMap.ext hall)
        rcases hv.lt_or_gt with hneg | hpos
        · exact ⟨-v, by rw [map_neg]; linarith⟩
        · exact ⟨v, hpos⟩
      have hline : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
        simpa using (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
          (f := fun s : ℝ => p + s • v)
      have hvh : 0 ≤ fderiv ℝ (fun q => h (e q)) p v := by
        by_contra hneg
        have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
        have hm' := hM.comp_hasDerivAt_of_eq 0 hl (by simp)
        have hh' := hH.comp_hasDerivAt_of_eq 0 hl (by simp)
        have e1 := (hasDerivAt_iff_tendsto_slope_zero.1 hm').eventually_const_lt hv
        have e2 := (hasDerivAt_iff_tendsto_slope_zero.1 hh').eventually_lt_const (not_le.1 hneg)
        have e3 : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • v ∈ e.source ∧ p + s • v ∉ slab τ :=
          hline.eventually ((eventually_mem_set.2 (e.open_source.mem_nhds hp)).and
            (eventually_mem_set.2 ((isCompact_slab τ).isClosed.isOpen_compl.mem_nhds hps)))
        obtain ⟨s, ⟨⟨hs, hse, hsS⟩, hm1⟩, hh1⟩ :=
          ((((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
            (e3.filter_mono nhdsWithin_le_nhds)).and
              (e1.filter_mono (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne'))).and
            (e2.filter_mono (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne'))).exists
        simp only [comp_apply, zero_smul, add_zero, zero_add, hm0, hh0, sub_zero,
          smul_eq_mul] at hm1 hh1
        have h5 := pos_of_mul_pos_right hm1 (inv_nonneg.2 (le_of_lt hs))
        exact ((pos_iff_neg_of_mul_neg hh1).1 (inv_pos.2 hs)).not_gt
          ((hsame _ hse hsS).1.2 h5)
      have hsum := DFunLike.congr_fun heq v
      simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul,
        hm0, hh0, zero_mul, add_zero, _root_.zero_apply] at hsum
      obtain ⟨hc0, hc1⟩ := hχ01 p
      rcases hc0.lt_or_eq with hcpos | hc0'
      · nlinarith [mul_pos hcpos hv]
      · -- where the weight vanishes the old function decides
        refine hreg (hpx ▸ hh0) ?_
        have hz : fderiv ℝ (fun q => h (e q)) p = 0 := ContinuousLinearMap.ext fun w => by
          have hw := DFunLike.congr_fun heq w
          simpa [hm0, hh0, ← hc0'] using hw
        have h6 : (fun y => h y) =ᶠ[𝓝 x] (fun q => h (e q)) ∘ e.symm :=
          eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy => by simp [e.right_inv hy]
        have h7 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (fun q => h (e q)) (e.symm x) 0 :=
          hasMFDerivAt_iff_hasFDerivAt.2 (hH.congr_fderiv hz)
        have h8 := ((he.contMDiffOn_symm.contMDiffAt
          (e.open_target.mem_nhds hxe)).mdifferentiableAt (by simp)).hasMFDerivAt
        refine ((h7.comp x h8).congr_of_eventuallyEq h6).mfderiv.trans ?_
        exact ContinuousLinearMap.zero_comp _
  · have h1 : h₁ =ᶠ[𝓝 x] h := eventually_of_mem (hclosed.isOpen_compl.mem_nhds
      fun ⟨p, hp, hpx⟩ => hxe (hpx ▸ e.map_source (hχs hp))) hout
    have h2 : h x = 0 := h1.eq_of_nhds ▸ hx0
    exact hreg h2 ((h1.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).symm.trans hd)

/-- A meridian chart of a side can be cut along any slab inside it. -/
theorem IsMeridianChart.exists_isHandleCut [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : IsMeridianChart h e) {τ : ℝ} (hτ : 0 < τ)
    (hsub : slab τ ⊆ e.source) : ∃ h₁, IsHandleCut h e τ h₁ := by
  obtain ⟨h₁, hs, hc, ho, -, hr⟩ := he.exists_cutFunction hh hτ hsub
  exact ⟨h₁, hτ, hsub, hs, fun x => hr x (hreg x), fun p hp => (hc p hp).1,
    fun p hp => (hc p hp).2, fun x hx => (ho x hx).1, fun x hx => (ho x hx).2⟩

end Canon.Chartwise
