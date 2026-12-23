/-
Limits of sections near pullbacks of vortices.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.WeakLimit
import Canon.Lemmas.Analysis.LipschitzSubsequence
import Canon.Lemmas.Analysis.MeanConvergence
import Canon.Lemmas.SeibergWitten.PlaneVortex.WeakVortex
import Canon.Lemmas.SeibergWitten.VortexPosition.RadialLimit

/-!
# Limits are pullbacks of vortices

Sections on growing balls of `ℂ × ℂ` that nearly obey the vortex equations and have length one away
from `ℂ × {0}` converge, after changes of gauge and for a subsequence, to the pullback of a vortex
on the second factor. In the radial gauge the sections are Lipschitz on balls, so there is a
convergent subsequence. Its limit is holomorphic along the first factor in the sense of
distributions and bounded, so it does not depend on the first factor, and on the second factor it
solves the vortex equations in the sense of distributions.

## Main results

* `SeibergWitten.VortexPosition.isVortex_of_tendstoUniformlyOn`: limits in the radial gauge.
* `SeibergWitten.VortexPosition.exists_subseq_tendsto_vortex`: convergent subsequences.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open PlaneVortex

/-- The limit of the connections is continuous. -/
theorem continuous_limitConnection {κ : ℝ} {W : ℂ × ℂ → ℂ} (hW : Continuous W) (v : ℂ × ℂ) :
    Continuous fun p => limitConnection κ W p v := by
  have h1 : Continuous fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, t * (κ * (1 - ‖W (t • p)‖ ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  unfold limitConnection
  fun_prop

section Sequence

variable {κ K : ℝ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  (hκ : 0 < κ) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsNearPullback κ K (δ n) (R n) (w n) (A n)) {W : ℂ × ℂ → ℂ}
  (hW : ∀ B, TendstoUniformlyOn w W atTop (closedBall 0 B))
  (hr : ∀ n, ∀ p ∈ ball 0 (R n), A n p p = 0)

include hκ hK hδ hR h hr hW in
/-- The terms with the connection converge weakly. -/
theorem tendsto_integral_form_mul {ψ : ℂ × ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (v : ℂ × ℂ) : Tendsto (fun n => ∫ p, ψ p * (A n p v * w n p)) atTop
      (𝓝 (∫ p, ψ p * (limitConnection κ W p v * W p))) := by
  have hWc := continuous_of_tendstoUniformlyOn hR h hW
  obtain ⟨B, hB⟩ := hc.isBounded.subset_ball (0 : ℂ × ℂ)
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  have h1 (f : ℂ × ℂ → ℝ) (g : ℂ × ℂ → ℂ) :
      ∫ p in ball 0 B, f p * (ψ p * g p) = ∫ p, ψ p * (f p * g p) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_]
    · congr with p
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hB h)]
      simp
  simp only [← h1]
  have hm : ∀ᶠ n in atTop, closedBall (0 : ℂ × ℂ) B ⊆ ball 0 (R n) :=
    (hR.eventually_gt_atTop B).mono fun n hn => closedBall_subset_ball hn
  refine tendsto_integral_mul_of_mean (C := M * 2)
    (tendsto_integral_abs_form_sub hκ hK hδ hR h hW hr B v) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hm] with n hn
    exact ((((h n).contDiffOn_form.continuousOn.mono hn).clm_apply
      continuousOn_const).integrableOn_compact (isCompact_closedBall 0 B)).mono_set
        ball_subset_closedBall
  · exact ((continuous_limitConnection hWc v).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 B)).mono_set ball_subset_closedBall
  · filter_upwards [hm] with n hn
    exact ((continuous_ofReal.comp hψ).continuousOn.mul ((h n).contDiffOn.continuousOn.mono
      (ball_subset_closedBall.trans hn))).aestronglyMeasurable measurableSet_ball
  · filter_upwards [hm, hδ.eventually_le_const one_pos] with n hn hn'
    refine ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_
    rw [norm_mul, norm_real]
    exact mul_le_mul (hM p) (((h n).norm_le p (hn (ball_subset_closedBall hp))).trans
      (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  · exact ae_restrict_of_forall_mem measurableSet_ball fun p hp =>
      ((hW B).tendsto_at (ball_subset_closedBall hp)).const_mul _

include hκ hK hδ hR h hr hW in
/-- **The limit of the sections** is holomorphic for the limit of the connections, weakly. -/
theorem integral_fderiv_mul_eq {ψ : ℂ × ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (x : ℂ × ℂ) : ∫ p, (fderiv ℝ ψ p (I • x) - I * fderiv ℝ ψ p x) * W p =
      ∫ p, ψ p * ((I * limitConnection κ W p (I • x) + limitConnection κ W p x) * W p) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hWc := continuous_of_tendstoUniformlyOn hR h hW
  obtain ⟨B, hB⟩ := hc.isBounded.subset_ball (0 : ℂ × ℂ)
  have hm : ∀ᶠ n in atTop, closedBall (0 : ℂ × ℂ) B ⊆ ball 0 (R n) :=
    (hR.eventually_gt_atTop B).mono fun n hn => closedBall_subset_ball hn
  have hψ' (v : ℂ × ℂ) : Continuous fun p => fderiv ℝ ψ p v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' (v : ℂ × ℂ) : HasCompactSupport fun p => fderiv ℝ ψ p v := hc.fderiv_apply ℝ v
  have hP (v : ℂ × ℂ) : Tendsto (fun n => ∫ p, fderiv ℝ ψ p v * w n p) atTop
      (𝓝 (∫ p, fderiv ℝ ψ p v * W p)) := by
    have h1 (g : ℂ × ℂ → ℂ) :
        ∫ p in ball 0 B, fderiv ℝ ψ p v * g p = ∫ p, fderiv ℝ ψ p v * g p := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      rw [image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ ψ p v) fun h =>
        hp (hB (tsupport_fderiv_apply_subset ℝ v h))]
      simp
    simp only [← h1]
    refine tendsto_integral_mul_of_mean (C := 2) (by simp) ?_ ?_ ?_ ?_ ?_
    · exact .of_forall fun n => ((hψ' v).integrable_of_hasCompactSupport (hc' v)).integrableOn
    · exact ((hψ' v).integrable_of_hasCompactSupport (hc' v)).integrableOn
    · filter_upwards [hm] with n hn
      exact ((h n).contDiffOn.continuousOn.mono
        (ball_subset_closedBall.trans hn)).aestronglyMeasurable measurableSet_ball
    · filter_upwards [hm, hδ.eventually_le_const one_pos] with n hn hn'
      exact ae_restrict_of_forall_mem measurableSet_ball fun p hp =>
        ((h n).norm_le p (hn (ball_subset_closedBall hp))).trans (by linarith)
    · exact ae_restrict_of_forall_mem measurableSet_ball fun p hp =>
        (hW B).tendsto_at (ball_subset_closedBall hp)
  have hQ := tendsto_integral_form_mul hκ hK hδ hR h hW hr hψ.continuous hc
  have key : Tendsto (fun n => -(∫ p, fderiv ℝ ψ p (I • x) * w n p) +
      I * (∫ p, ψ p * (A n p (I • x) * w n p)) - I * (-(∫ p, fderiv ℝ ψ p x * w n p) +
        I * ∫ p, ψ p * (A n p x * w n p))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => (∫ p, |ψ p|) * (δ n * ‖x‖)) ?_
      (by simpa using (hδ.mul_const ‖x‖).const_mul (∫ p, |ψ p|))
    filter_upwards [hm] with n hn
    have hs : tsupport ψ ⊆ ball 0 (R n) := hB.trans (ball_subset_closedBall.trans hn)
    have i1 (v : ℂ × ℂ) := HolomorphicDisc.integrable_smul_of_tsupport_subset (μ := volume)
      isOpen_ball (((h n).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
        (continuousOn_const (c := v))) hψ.continuous hc hs
    have i2 (v : ℂ × ℂ) := HolomorphicDisc.integrable_smul_of_tsupport_subset (μ := volume)
      isOpen_ball (F := fun p => A n p v * w n p)
        ((continuous_ofReal.comp_continuousOn ((h n).contDiffOn_form.continuousOn.clm_apply
          continuousOn_const)).mul (h n).contDiffOn.continuousOn) hψ.continuous hc hs
    have i3 (v : ℂ × ℂ) : Integrable fun p => ψ p • covariantDeriv (A n) (w n) p v := by
      refine ((i1 v).add ((i2 v).const_mul I)).congr (.of_forall fun p => ?_)
      simp only [covariantDeriv, Pi.add_apply, real_smul]
      ring
    have h1 (v : ℂ × ℂ) : -(∫ p, fderiv ℝ ψ p v * w n p) + I * ∫ p, ψ p * (A n p v * w n p) =
        ∫ p, ψ p • covariantDeriv (A n) (w n) p v := by
      have h2 := HolomorphicDisc.integral_smul_fderiv_eq (μ := volume) isOpen_ball
        ((h n).contDiffOn.of_le (by simp)) hψ hc hs v
      simp only [real_smul] at h2 i1 i2 ⊢
      rw [← h2, ← integral_const_mul, ← integral_add (i1 v) ((i2 v).const_mul I)]
      congr with p
      rw [covariantDeriv]
      ring
    rw [h1, h1, ← integral_const_mul, ← integral_sub (i3 _) ((i3 _).const_mul _),
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hψ.continuous.integrable_of_hasCompactSupport
      hc).abs.mul_const _) (.of_forall fun p => ?_)
    rw [mul_smul_comm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    by_cases hp : p ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left ((h n).norm_sub_le p (hs hp) x) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have h1 := tendsto_nhds_unique key (((hP (I • x)).neg.add ((hQ (I • x)).const_mul I)).sub
    (((hP x).neg.add ((hQ x).const_mul I)).const_mul I))
  have i1 (v : ℂ × ℂ) : Integrable fun p => (fderiv ℝ ψ p v : ℂ) * W p :=
    ((continuous_ofReal.comp (hψ' v)).mul hWc).integrable_of_hasCompactSupport
      ((hc' v).comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have i2 (v : ℂ × ℂ) : Integrable fun p => (ψ p : ℂ) * (limitConnection κ W p v * W p) :=
    ((continuous_ofReal.comp hψ.continuous).mul ((continuous_ofReal.comp
      (continuous_limitConnection hWc v)).mul hWc)).integrable_of_hasCompactSupport
        (hc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have h2 : ∫ p, (fderiv ℝ ψ p (I • x) - I * fderiv ℝ ψ p x) * W p =
      (∫ p, fderiv ℝ ψ p (I • x) * W p) - I * ∫ p, fderiv ℝ ψ p x * W p := by
    rw [← integral_const_mul, ← integral_sub (i1 _) ((i1 _).const_mul _)]
    congr with p
    ring
  have h3 : ∫ p, ψ p * ((I * limitConnection κ W p (I • x) + limitConnection κ W p x) * W p) =
      I * (∫ p, ψ p * (limitConnection κ W p (I • x) * W p)) +
        ∫ p, ψ p * (limitConnection κ W p x * W p) := by
    rw [← integral_const_mul, ← integral_add ((i2 _).const_mul _) (i2 _)]
    congr with p
    ring
  rw [h2, h3]
  linear_combination h1 - (∫ p, ψ p * (limitConnection κ W p x * W p)) * I_mul_I

include hκ hK hδ hR h hr hW in
/-- The limit of the sections does not depend on the first factor. -/
theorem apply_eq_apply_zero (ζ z : ℂ) : W (ζ, z) = W (0, z) := by
  refine WeakHolomorphic.apply_eq_of_bounded (continuous_of_tendstoUniformlyOn hR h hW)
    (norm_le_one_of_tendstoUniformlyOn hδ hR h hW) (fun ψ hψ hc => ?_) ζ z
  simpa [limitConnection] using integral_fderiv_mul_eq hκ hK hδ hR h hW hr hψ hc (1, 0)

include hκ hK hδ hR h hr in
/-- The sections are bounded and Lipschitz on balls. -/
theorem exists_lipschitzOnWith (B : ℝ) : ∃ C : ℝ≥0, ∀ᶠ n in atTop,
    (∀ p ∈ closedBall 0 B, ‖w n p‖ ≤ C) ∧ LipschitzOnWith C (w n) (closedBall 0 B) := by
  let C := 2 + (K + (20 * (κ * K + κ + 3) + 60) * |B| * 2)
  refine ⟨⟨C, by positivity⟩, ?_⟩
  filter_upwards [hR.eventually_gt_atTop B, hδ.eventually_le_const one_pos] with n hn hn'
  have hs := closedBall_subset_ball (x := (0 : ℂ × ℂ)) hn
  refine ⟨fun p hp => ((h n).norm_le p (hs hp)).trans ?_,
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun p hp =>
      ((h n).contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hs hp))).differentiableAt (by simp))
        fun p hp => ?_⟩
  · have : 0 ≤ K + (20 * (κ * K + κ + 3) + 60) * |B| * 2 := by positivity
    change 1 + δ n ≤ C
    linarith
  · have h1 := (h n).norm_fderiv_le hκ.le hK.le hn' (hr n) (hs hp)
    have h2 : ‖p‖ ≤ |B| := (mem_closedBall_zero_iff.1 hp).trans (le_abs_self B)
    refine NNReal.coe_le_coe.1 (h1.trans ?_)
    change _ ≤ 2 + (K + (20 * (κ * K + κ + 3) + 60) * |B| * 2)
    refine le_add_of_nonneg_of_le zero_le_two ?_
    gcongr

include hκ hK hδ hR h hr hW in
/-- **The limit** is a vortex on the second factor. -/
theorem isVortex_of_tendstoUniformlyOn :
    IsVortex κ (radialConnection fun z => ((κ * (1 - ‖W (0, z)‖ ^ 2) : ℝ) : ℂ))
      fun z => W (0, z) := by
  have hWc := continuous_of_tendstoUniformlyOn hR h hW
  have hW1 := norm_le_one_of_tendstoUniformlyOn hδ hR h hW
  have hWα := apply_eq_apply_zero hκ hK hδ hR h hW hr
  refine isVortex_of_weak hκ (fun r => ?_) (fun z => hW1 _) ?_ rfl fun φ hφ hc => ?_
  · obtain ⟨C, hC⟩ := exists_lipschitzOnWith hκ hK hδ hR h hr r
    refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    have hm {z : ℂ} (hz : z ∈ ball 0 r) : ((0, z) : ℂ × ℂ) ∈ closedBall 0 r := by
      simpa [Prod.norm_def] using (mem_ball_zero_iff.1 hz).le
    refine le_of_tendsto (((hW r).tendsto_at (hm hx)).dist ((hW r).tendsto_at (hm hy)))
      (hC.mono fun n hn => ?_)
    simpa [Prod.dist_eq] using hn.2.dist_le_mul _ (hm hx) _ (hm hy)
  · have h1 := (integrable_pow_mul_exp_neg hK 0).const_mul K
    simp only [pow_zero, one_mul] at h1
    refine h1.mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hW1 _)))]
    have h2 := (hW ‖z‖).tendsto_at (x := (0, z)) (by simp [Prod.norm_def])
    refine le_of_tendsto_of_tendsto ((h2.norm.pow 2).const_sub 1)
      (by simpa using hδ.const_add (K * Real.exp (-(‖z‖ / K)))) ?_
    filter_upwards [hR.eventually_gt_atTop ‖z‖] with n hn
    exact (h n).one_sub_le (0, z) (by simpa [Prod.norm_def] using hn)
  · obtain ⟨χ, hχ, hχc, hχ1⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∫ z, χ z = 1 :=
      let χ : ContDiffBump (0 : ℂ) := default
      ⟨χ.normed volume, χ.contDiff_normed, χ.hasCompactSupport_normed, χ.integral_normed⟩
    have hψc : HasCompactSupport fun p : ℂ × ℂ => χ p.1 * φ p.2 := by
      refine .intro (hχc.isCompact.prod hc.isCompact) fun p hp => ?_
      rcases not_and_or.1 (mem_prod.not.1 hp) with h1 | h1
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]
    have hd (p : ℂ × ℂ) (v : ℂ) :
        fderiv ℝ (fun p : ℂ × ℂ => χ p.1 * φ p.2) p (0, v) = χ p.1 * fderiv ℝ φ p.2 v := by
      have h1 : HasFDerivAt (fun p : ℂ × ℂ => χ p.1 * φ p.2) _ p :=
        ((hχ.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
          ((hφ.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
      rw [h1.fderiv]
      simp
    have hψ : ContDiff ℝ ∞ fun p : ℂ × ℂ => χ p.1 * φ p.2 :=
      (hχ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
    have h1 := integral_fderiv_mul_eq hκ hK hδ hR h hW hr hψ hψc (0, 1)
    have h2 (f : ℂ → ℂ) : ∫ p : ℂ × ℂ, (χ p.1 : ℂ) * f p.2 = ∫ z, f z := by
      rw [Measure.volume_eq_prod, integral_prod_mul (fun z => (χ z : ℂ)),
        integral_complex_ofReal, hχ1, ofReal_one, one_mul]
    rw [← h2, ← h2]
    convert h1 using 3 with p p
    · rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, hd, hd, hWα p.1 p.2]
      push_cast
      ring
    · rw [radialConnection_ofReal, limitConnection, limitConnection, hWα p.1 p.2]
      have h3 (t : ℝ) : W (t • p) = W (0, t * p.2) := by
        rw [← hWα (t * p.1) (t * p.2)]
        rfl
      simp only [h3, Prod.smul_mk, smul_eq_mul, mul_one, I_im, I_re, one_im, one_re]
      generalize (∫ t in (0 : ℝ)..1, t * (κ * (1 - ‖W (0, t * p.2)‖ ^ 2))) = J
      push_cast
      linear_combination χ p.1 * φ p.2 * J * W (0, p.2) *
        (I * re_add_im p.2 - p.2.im * I_mul_I)

end Sequence

section Pullback

variable {κ K : ℝ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  (hκ : 0 < κ) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsNearPullback κ K (δ n) (R n) (w n) (A n))

include hκ hK hδ hR h in
/-- **Limits are pullbacks of vortices.** -/
theorem exists_subseq_tendsto_vortex : ∃ (s : ℕ → ℕ) (q α : ℂ → ℂ) (θ : ℕ → ℂ × ℂ → ℝ),
    StrictMono s ∧ IsVortex κ q α ∧ (∀ n, ContDiffOn ℝ ∞ (θ n) (ball 0 (R (s n)))) ∧
      ∀ B, TendstoUniformlyOn (fun n p => exp (θ n p * I) * w (s n) p) (fun p => α p.2) atTop
          (closedBall 0 B) ∧
        ∃ C, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) B, ‖A (s n) p - fderiv ℝ (θ n) p‖ ≤ C := by
  choose θ hθ hw hr using fun n => (h n).exists_radial
  obtain ⟨s, W, hs, hW⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    (exists_lipschitzOnWith hκ hK hδ hR hw hr)
  have hδs := hδ.comp hs.tendsto_atTop
  have hRs := hR.comp hs.tendsto_atTop
  have hws (n : ℕ) := hw (s n)
  have hrs (n : ℕ) := hr (s n)
  refine ⟨s, _, _, fun n => θ (s n), hs, isVortex_of_tendstoUniformlyOn hκ hK hδs hRs hws hW hrs,
    fun n => hθ (s n), fun B => ⟨(hW B).congr_right fun p _ =>
      apply_eq_apply_zero hκ hK hδs hRs hws hW hrs p.1 p.2,
        (20 * (κ * K + κ + 3) + 60) * B, ?_⟩⟩
  filter_upwards [hRs.eventually_gt_atTop B, hδs.eventually_le_const one_pos] with n hn hn' p hp
  refine ((hws n).norm_form_le hκ.le hK.le hn' (hrs n) (closedBall_subset_ball hn hp)).trans ?_
  gcongr
  exact mem_closedBall_zero_iff.1 hp

end Pullback

end SeibergWitten.VortexPosition
