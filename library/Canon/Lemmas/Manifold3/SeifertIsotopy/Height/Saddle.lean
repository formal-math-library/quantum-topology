/-
Splitting the saddle circle over the pants of Seifert blocks into two critical points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two saddles

The height on the base, pulled back to the pants times the circle, is critical along a circle
over the saddle `3/8`. A small multiple of the cosine of the fibre coordinate, cut off near the
saddle, leaves two critical points of it.

## Main definitions

* `Manifold3.SeifertBlocks.Sweep.pantsHeight`

## Main results

* `Manifold3.SeifertBlocks.Sweep.exists_fderiv_pantsHeight_eq_zero_iff`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks.Sweep

/-- The saddle of the height on the base. -/
def saddle : ℂ := ((3 / 8 : ℝ) : ℂ)

/-- The cut-off around the saddle. -/
def saddleCut (z : ℂ) : ℝ :=
  Real.smoothTransition ((1 / 256 - ‖z - saddle‖ ^ 2) * (1024 / 3))

/-- The height on the pants times the circle. -/
def pantsHeight (ε : ℝ) (p : ℝ × ℂ) : ℝ :=
  planeHeight p.2 + ε * saddleCut p.2 * Real.cos p.1

/-- Away from the disc of radius `1/16` about the saddle its cut-off vanishes. -/
theorem saddleCut_of_le {z : ℂ} (h : 1 / 256 ≤ ‖z - saddle‖ ^ 2) : saddleCut z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- In the disc of radius `1/32` about the saddle its cut-off is one. -/
theorem saddleCut_of_ge {z : ℂ} (h : ‖z - saddle‖ ^ 2 ≤ 1 / 1024) : saddleCut z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off around the saddle is smooth. -/
theorem contDiff_saddleCut : ContDiff ℝ ∞ saddleCut :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul contDiff_const)

/-- The disc about the saddle lies in the middle of the pants. -/
theorem middle_of_near_saddle {z : ℂ} (h : ‖z - saddle‖ ≤ 1 / 16) :
    1 / 8 < ‖z‖ ∧ 1 / 8 < ‖z - hole‖ ∧ ‖z‖ < 3 := by
  have hs : ‖saddle‖ = 3 / 8 := by
    rw [saddle, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsh : ‖saddle - hole‖ = 3 / 8 := by
    rw [saddle, hole, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num [abs_of_neg]
  have h1 := norm_sub_norm_le saddle (saddle - z)
  rw [sub_sub_cancel, hs, norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (saddle - hole) (saddle - z)
  rw [sub_sub_sub_cancel_left, hsh, norm_sub_rev saddle z] at h2
  have h3 := norm_add_le (z - saddle) saddle
  rw [sub_add_cancel, hs] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The disc about the saddle lies in the pants. -/
theorem mem_domain_of_near_saddle {z : ℂ} (h : ‖z - saddle‖ ≤ 1 / 16) : z ∈ domain := by
  obtain ⟨h0, h1, h3⟩ := middle_of_near_saddle h
  refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
  rintro (rfl | rfl)
  · norm_num at h0
  · norm_num [hole] at h1

/-- Near the saddle the height on the pants is the potential plus a multiple of the cosine. -/
theorem pantsHeight_eq_of_near_saddle {z : ℂ} (h : ‖z - saddle‖ ^ 2 ≤ 1 / 1024) (ε φ : ℝ) :
    pantsHeight ε (φ, z) = potential z + ε * Real.cos φ := by
  obtain ⟨h0, h1, h3⟩ := middle_of_near_saddle (z := z) (by nlinarith [norm_nonneg (z - saddle)])
  simp [pantsHeight, saddleCut_of_ge h,
    (planeHeight_eventuallyEq_middle h0 h1 h3).eq_of_nhds]

/-- The saddle is a critical point of the height on the base. -/
theorem fderiv_planeHeight_saddle : fderiv ℝ planeHeight saddle = 0 := by
  obtain ⟨h0, h1, h3⟩ := middle_of_near_saddle (z := saddle) (by norm_num)
  rw [(planeHeight_eventuallyEq_middle h0 h1 h3).fderiv_eq,
    (hasFDerivAt_potential (norm_pos_iff.1 (by linarith))
      (sub_ne_zero.1 (norm_pos_iff.1 (by linarith)))).fderiv]
  have hd : saddle - hole = -saddle := by
    rw [saddle, hole]; push_cast; ring
  rw [hd, norm_neg, map_neg, smul_neg, add_neg_cancel, neg_zero]

/-- The cut-off is flat at the saddle. -/
theorem fderiv_saddleCut_saddle : fderiv ℝ saddleCut saddle = 0 := by
  have h : saddleCut =ᶠ[𝓝 saddle] fun _ => (1 : ℝ) := by
    filter_upwards [ball_mem_nhds saddle (show (0 : ℝ) < 1 / 32 by norm_num)] with z hz
    rw [mem_ball_iff_norm] at hz
    exact saddleCut_of_ge (by nlinarith [norm_nonneg (z - saddle)])
  rw [h.fderiv_eq, fderiv_const_apply]

/-- The height on the pants times the circle is smooth. -/
theorem contDiffAt_pantsHeight (ε : ℝ) {p : ℝ × ℂ} (hp : p.2 ∈ domain) :
    ContDiffAt ℝ ∞ (pantsHeight ε) p :=
  ((contDiffAt_planeHeight hp).comp p contDiffAt_snd).add
    ((contDiffAt_const.mul ((contDiff_saddleCut.contDiffAt).comp p contDiffAt_snd)).mul
      (Real.contDiff_cos.contDiffAt.comp p contDiffAt_fst))

/-- The differential of the height on the pants times the circle. -/
theorem hasFDerivAt_pantsHeight (ε : ℝ) {p : ℝ × ℂ} (hp : p.2 ∈ domain) :
    HasFDerivAt (pantsHeight ε)
      ((fderiv ℝ planeHeight p.2 + (ε * Real.cos p.1) • fderiv ℝ saddleCut p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ) +
        (-(ε * saddleCut p.2 * Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
  have hG := (((contDiffAt_planeHeight hp).differentiableAt (by simp)).hasFDerivAt).comp p
    hasFDerivAt_snd
  have hS := (((contDiff_saddleCut.differentiable (by simp)) p.2).hasFDerivAt).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hC := (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  refine (hG.add ((hS.const_mul ε).mul hC)).congr_fderiv ?_
  ext v <;> simp <;> ring

/-- **For a small parameter the height has two critical points over the pants in each period.** -/
theorem exists_fderiv_pantsHeight_eq_zero_iff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ p : ℝ × ℂ, p.2 ∈ domain →
      (fderiv ℝ (pantsHeight ε) p = 0 ↔ p.2 = saddle ∧ Real.sin p.1 = 0) := by
  set K : Set ℂ := closedBall saddle (1 / 16) \ ball saddle (1 / 32)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKd : ∀ z ∈ K, z ∈ domain ∧ z ≠ saddle := fun z hz => by
    refine ⟨mem_domain_of_near_saddle (mem_closedBall_iff_norm.1 hz.1), ?_⟩
    rintro rfl
    exact hz.2 (mem_ball_self (by norm_num))
  have hKne : K.Nonempty := ⟨saddle + ((1 / 16 : ℝ) : ℂ), by
    simp [K, mem_ball_iff_norm, abs_of_pos]; norm_num⟩
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ planeHeight z‖) K := fun z hz =>
    ((((contDiffAt_planeHeight (hKd z hz).1).fderiv_right (m := ∞) le_rfl).continuousAt).norm
      ).continuousWithinAt
  obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨L, hL⟩ := (hK.image_of_continuousOn
    ((contDiff_saddleCut.continuous_fderiv (by simp)).norm.continuousOn)).bddAbove
  set m := ‖fderiv ℝ planeHeight z₁‖
  have hm : 0 < m := norm_pos_iff.2
    (fderiv_planeHeight_ne_zero (hKd z₁ hz₁).1 (hKd z₁ hz₁).2)
  refine ⟨m / (2 * (|L| + 1)), by positivity, fun ε hε hε' p hp => ?_⟩
  rw [(hasFDerivAt_pantsHeight ε hp).fderiv]
  constructor
  · intro h
    have hz : fderiv ℝ planeHeight p.2 + (ε * Real.cos p.1) • fderiv ℝ saddleCut p.2 = 0 :=
      ContinuousLinearMap.ext fun v => by
        simpa using congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (0, v)) h
    have hφ : ε * saddleCut p.2 * Real.sin p.1 = 0 := by
      simpa using congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (1, 0)) h
    by_cases hs : p.2 = saddle
    · refine ⟨hs, ?_⟩
      rw [hs, saddleCut_of_ge (by norm_num), mul_one] at hφ
      exact (mul_eq_zero.1 hφ).resolve_left hε.ne'
    refine absurd hz ?_
    by_cases hk : p.2 ∈ K
    · intro h0
      have hb : ‖fderiv ℝ saddleCut p.2‖ ≤ |L| + 1 :=
        (hL (mem_image_of_mem _ hk)).trans (by linarith [le_abs_self L])
      have hn : m ≤ ‖fderiv ℝ planeHeight p.2‖ := hmin hk
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hε] at hn
      have hc := mul_le_mul (mul_le_mul hε' (Real.abs_cos_le_one p.1) (abs_nonneg _)
        (by positivity)) hb (norm_nonneg _) (by positivity)
      have hhalf : m / (2 * (|L| + 1)) * 1 * (|L| + 1) = m / 2 := by field_simp
      linarith
    · have hflat : fderiv ℝ saddleCut p.2 = 0 := by
        rcases lt_or_ge ‖p.2 - saddle‖ (1 / 32) with h1 | h1
        · have : saddleCut =ᶠ[𝓝 p.2] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
              continuous_const).mem_nhds h1] with z (hz : ‖z - saddle‖ < 1 / 32)
            exact saddleCut_of_ge (by nlinarith [norm_nonneg (z - saddle)])
          rw [this.fderiv_eq, fderiv_const_apply]
        · have h2 : 1 / 16 < ‖p.2 - saddle‖ := by
            by_contra h2
            exact hk ⟨mem_closedBall_iff_norm.2 (not_lt.1 h2),
              fun h => not_lt.2 h1 (mem_ball_iff_norm.1 h)⟩
          have : saddleCut =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const
              (continuous_id.sub continuous_const).norm).mem_nhds h2]
              with z (hz : 1 / 16 < ‖z - saddle‖)
            exact saddleCut_of_le (by nlinarith)
          rw [this.fderiv_eq, fderiv_const_apply]
      rw [hflat, smul_zero, add_zero]
      exact fderiv_planeHeight_ne_zero hp hs
  · rintro ⟨hs, hsin⟩
    simp [hs, hsin, fderiv_planeHeight_saddle, fderiv_saddleCut_saddle]

end Manifold3.SeifertBlocks.Sweep
