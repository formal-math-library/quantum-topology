/-
Almost vortices on large discs converge to vortices on the plane.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.LipschitzSubsequence
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscLimit
import Canon.Lemmas.SeibergWitten.PlaneVortex.RadialGauge

/-!
# Almost vortices

Pairs of a connection and a function on larger and larger discs, which obey the vortex equations up
to errors that tend to zero uniformly on compact sets, converge to a vortex on the plane, in the
radial gauge and after passing to a subsequence.

## Implementation notes

The limit of the functions is a holomorphic function times an exponential `exp u`, and in the radial
gauge the derivatives of `u` are as smooth as the curvature, which is a function of the limit.  So
the limit is smooth.

## Main result

* `SeibergWitten.PlaneVortex.exists_subseq_isVortex`: **almost vortices converge to vortices.**
-/

open Complex Set Metric Filter Topology MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The connection in the radial gauge with the given curvature. -/
def radialConnection (F : ℂ → ℂ) (z : ℂ) : ℂ := I * z * ∫ s in (0 : ℝ)..1, s * F (s * z)

/-- Connections in the radial gauge are as smooth as their curvatures. -/
theorem contDiff_radialConnection {n : ℕ} {F : ℂ → ℂ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (radialConnection F) := by
  refine (contDiff_const.mul contDiff_id).mul (contDiffOn_univ.1
    (contDiffOn_nat_intervalIntegral_of_convex convex_univ uniqueDiffOn_univ n (ψ := fun z s =>
      s * F (s * z)) (ContDiff.contDiffOn ?_)))
  have h : ContDiff ℝ n fun p : ℂ × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
  exact h.mul (hF.comp (h.mul contDiff_fst))

/-- Connections in the radial gauge converge with their curvatures. -/
theorem tendstoUniformlyOn_radialConnection {F : ℕ → ℂ → ℂ} {F' : ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ n in atTop, ContinuousOn (F n) (closedBall 0 K)) (hc' : Continuous F')
    (h : TendstoUniformlyOn F F' atTop (closedBall 0 K)) :
    TendstoUniformlyOn (fun n => radialConnection (F n)) (radialConnection F') atTop
      (closedBall 0 K) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hc, Metric.tendstoUniformlyOn_iff.1 h (ε / (|K| + 1)) (by positivity)]
    with n hn hn' z hz
  have hm : ∀ s ∈ uIcc (0 : ℝ) 1, s * z ∈ closedBall (0 : ℂ) K := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans hz
  have hi {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 K)) :
      IntervalIntegrable (fun s : ℝ => s * G (s * z)) volume 0 1 :=
    (continuous_ofReal.continuousOn.mul (hG.comp (by fun_prop) hm)).intervalIntegrable
  rw [dist_eq_norm, radialConnection, radialConnection, ← mul_sub,
    ← intervalIntegral.integral_sub (hi hc'.continuousOn) (hi hn), norm_mul, norm_mul, norm_I,
    one_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => s * F' (s * z) - s * F n (s * z)) (C := ε / (|K| + 1)) fun s hs => by
      have hs' := uIoc_subset_uIcc hs
      have h2 := (hn' _ (hm s hs')).le
      rw [uIcc_of_le zero_le_one] at hs'
      rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hs'.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hs'.2).trans h2
  rw [sub_zero, abs_one, mul_one, le_div_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right ((mem_closedBall_zero_iff.1 hz).trans (le_abs_self K))
    (norm_nonneg (∫ s in (0 : ℝ)..1, (s * F' (s * z) - s * F n (s * z))))
  rcases (norm_nonneg (∫ s in (0 : ℝ)..1, (s * F' (s * z) - s * F n (s * z)))).eq_or_lt with h3 | h3
  · rwa [← h3, mul_zero]
  · linarith

variable {κ : ℝ} {q α : ℕ → ℂ → ℂ} {α' : ℂ → ℂ} {R : ℕ → ℝ}

/-- The curvature of a vortex. -/
private def curvature (κ : ℝ) (α : ℂ → ℂ) (z : ℂ) : ℂ := κ * (1 - α z * conj (α z))

/-- The curvatures of almost vortices converge. -/
private theorem tendstoUniformlyOn_curvature {K : ℝ} (hκ : 0 < κ)
    (hc : ∀ᶠ n in atTop, ContinuousOn (α n) (closedBall 0 K))
    (hcurv : TendstoUniformlyOn (fun n z => 2 * (wirtinger (q n) z).im - κ * (1 - ‖α n z‖ ^ 2))
      (fun _ => 0) atTop (closedBall 0 K)) (hα' : TendstoUniformlyOn α α' atTop (closedBall 0 K)) :
    TendstoUniformlyOn (fun n z => ((2 * (wirtinger (q n) z).im : ℝ) : ℂ)) (curvature κ α') atTop
      (closedBall 0 K) := by
  have hcK := isCompact_closedBall (0 : ℂ) K
  have h1 := (conjCLE : ℂ →L[ℝ] ℂ).uniformContinuous.comp_tendstoUniformlyOn hα'
  have hα'c := hα'.continuousOn hc.frequently
  have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcK).1
    (hα'.tendstoLocallyUniformlyOn.fun_mul₀ h1.tendstoLocallyUniformlyOn hα'c
      (conjCLE.continuous.comp_continuousOn hα'c))
  rw [Metric.tendstoUniformlyOn_iff] at h2 hcurv ⊢
  intro ε hε
  filter_upwards [hcurv (ε / 2) (by positivity), h2 (ε / (2 * κ)) (by positivity)]
    with n hn hn' z hz
  have h3 := hn z hz
  have h4 := hn' z hz
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h4
  rw [dist_zero_left, ← norm_real] at h3
  rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at h4
  rw [dist_comm, dist_eq_norm, curvature, show ((2 * (wirtinger (q n) z).im : ℝ) : ℂ) -
    κ * (1 - α' z * conj (α' z)) = ((2 * (wirtinger (q n) z).im - κ * (1 - ‖α n z‖ ^ 2) : ℝ) : ℂ) -
      κ * (α n z * conj (α n z) - α' z * conj (α' z)) by rw [mul_conj' (α n z)]; push_cast; ring]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, norm_real κ, Real.norm_of_nonneg hκ.le]
  linarith

/-- On all discs `α` is a holomorphic function times an exponential, whose derivatives are given by
the connection `q` and the curvature `F`. -/
private def IsFactored (q α F : ℂ → ℂ) : Prop :=
  ∀ K > 0, ∃ (χ : ContDiffBump (0 : ℂ)) (u h : ℂ → ℂ), χ.rIn = K ∧ DifferentiableOn ℝ u (ball 0 K) ∧
    DifferentiableOn ℂ h (ball 0 K) ∧ ∀ z ∈ ball 0 K, α z = exp (u z) * h z ∧
      wirtingerBar u z = I / 2 * q z ∧ wirtinger u z =
        -(1 / 2) * MeasurableRiemann.cauchyTransform (fun w => χ w * F w) z + I / 2 * conj (q z)

/-- The limits of almost vortices factor. -/
private theorem isFactored_of_tendsto {q' F' : ℂ → ℂ} (hR : Tendsto R atTop atTop)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball 0 (R n))) (hα : ∀ n, ContDiffOn ℝ ∞ (α n) (ball 0 (R n)))
    (hdbar : ∀ K, TendstoUniformlyOn (fun n => dbar (q n) (α n)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hF : ∀ K, TendstoUniformlyOn (fun n z => ((2 * (wirtinger (q n) z).im : ℝ) : ℂ)) F' atTop
      (closedBall 0 K)) (hq' : ∀ K, TendstoUniformlyOn q q' atTop (closedBall 0 K))
    (hα' : ∀ K, TendstoUniformlyOn α α' atTop (closedBall 0 K)) : IsFactored q' α' F' := by
  intro K hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually_ge_atTop (K + 2))
  have hs (n : ℕ) : ball (0 : ℂ) (K + 2) ⊆ ball 0 (R (n + N)) := ball_subset_ball (hN _ (by omega))
  have ht {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : ∀ K, TendstoUniformlyOn f g atTop (closedBall 0 K)) :
      TendstoUniformlyOn (fun n => f (n + N)) g atTop (ball 0 (K + 2)) := fun v hv =>
    (tendsto_add_atTop_nat N).eventually (((h (K + 2)).mono ball_subset_closedBall) v hv)
  let χ : ContDiffBump (0 : ℂ) := ⟨K, K + 1, hK, by linarith⟩
  obtain ⟨u, h, h1⟩ := exists_eq_exp_mul (χ := χ) (show K + 1 < K + 2 by linarith)
    (fun n => (hq (n + N)).mono (hs n)) (fun n => (hα (n + N)).mono (hs n)) (ht hq') (ht hα')
    (ht hF) (ht hdbar)
  exact ⟨χ, u, h, rfl, h1⟩

/-- The limits of almost vortices are smooth. -/
private theorem IsFactored.contDiff {α' : ℂ → ℂ} (hα' : Continuous α')
    (h : IsFactored (radialConnection (curvature κ α')) α' (curvature κ α')) : ContDiff ℝ ∞ α' := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 hα'
  | succ n ih =>
    have hF : ContDiff ℝ n (curvature κ α') :=
      contDiff_const.mul (contDiff_const.sub (ih.mul (conjCLE.contDiff.comp ih)))
    have hq := contDiff_radialConnection hF
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    obtain ⟨χ, u, k, hK, hu, hk, huk⟩ := h (‖z‖ + 1) (by positivity)
    have hχ : ContDiff ℝ n fun w => (χ w : ℂ) * curvature κ α' w :=
      (ofRealCLM.contDiff.comp χ.contDiff).mul hF
    have h1 := MeasurableRiemann.contDiff_cauchyTransform_of_hasCompactSupport (n := n) hχ
      (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
    have h2 := contDiffOn_succ_of_wirtinger isOpen_ball hu
      (((contDiff_const.mul h1).add (contDiff_const.mul
        (conjCLE.contDiff.comp hq))).contDiffOn.congr fun w hw => (huk w hw).2.2)
      ((contDiff_const.mul hq).contDiffOn.congr fun w hw => (huk w hw).2.1)
    have h3 := ((h2.cexp.mul ((hk.contDiffOn isOpen_ball).restrict_scalars ℝ)).congr
      fun w hw => (huk w hw).1)
    exact h3.contDiffAt (isOpen_ball.mem_nhds (by simp))

/-- The mixed Wirtinger derivatives agree. -/
private theorem wirtinger_wirtingerBar {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    wirtinger (wirtingerBar u) z = wirtingerBar (wirtinger u) z := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (v : ℂ) : HasFDerivAt (fun w => fderiv ℝ u w v) ((fderiv ℝ (fderiv ℝ u) z).flip v) z := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h1 : fderiv ℝ (wirtinger u) z = _ :=
    (((h 1).sub ((h I).const_mul I)).mul_const (2⁻¹ : ℂ)).fderiv
  have h2 : fderiv ℝ (wirtingerBar u) z = _ :=
    (((h 1).add ((h I).const_mul I)).mul_const (2⁻¹ : ℂ)).fderiv
  rw [wirtinger, wirtingerBar, h1, h2]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [(hu.isSymmSndFDerivAt (by simp)).eq I 1]
  ring

/-- The limits of almost vortices obey the equations. -/
private theorem IsFactored.equations {α' : ℂ → ℂ} (hα' : ContDiff ℝ ∞ α')
    (h : IsFactored (radialConnection (curvature κ α')) α' (curvature κ α')) :
    ContDiff ℝ ∞ (radialConnection (curvature κ α')) ∧ ∀ z,
      dbar (radialConnection (curvature κ α')) α' z = 0 ∧
        2 * (wirtinger (radialConnection (curvature κ α')) z).im = κ * (1 - ‖α' z‖ ^ 2) := by
  have hF : ContDiff ℝ ∞ (curvature κ α') :=
    contDiff_const.mul (contDiff_const.sub (hα'.mul (conjCLE.contDiff.comp hα')))
  have hq : ContDiff ℝ ∞ (radialConnection (curvature κ α')) :=
    contDiff_infty.2 fun n => contDiff_radialConnection (hF.of_le (by exact_mod_cast le_top))
  refine ⟨hq, fun z => ?_⟩
  obtain ⟨χ, u, k, hK, hu, hk, huk⟩ := h (‖z‖ + 1) (by positivity)
  set q' := radialConnection (curvature κ α')
  have hz : ball (0 : ℂ) (‖z‖ + 1) ∈ 𝓝 z := isOpen_ball.mem_nhds (by simp)
  have hχ : ContDiff ℝ ∞ fun w => (χ w : ℂ) * curvature κ α' w :=
    (ofRealCLM.contDiff.comp χ.contDiff).mul hF
  have hw := MeasurableRiemann.contDiff_cauchyTransform hχ
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have hq1 := hq.differentiable (by simp) z
  have hq2 : DifferentiableAt ℝ (fun w => conj (q' w)) z := conjCLE.differentiableAt.comp z hq1
  constructor
  · have h1 := hu.differentiableAt hz
    have h2 := (hk.differentiableAt hz).restrictScalars ℝ
    have h3 : fderiv ℝ (fun w => exp (u w) * k w) z = _ :=
      (h1.hasFDerivAt.cexp.mul h2.hasFDerivAt).fderiv
    have h4 := (wirtinger_of_differentiableAt (hk.differentiableAt hz)).2
    have h5 : α' =ᶠ[𝓝 z] fun w => exp (u w) * k w := by
      filter_upwards [hz] with w hw using (huk w hw).1
    have h6 : wirtingerBar (fun w => exp (u w) * k w) z =
        exp (u z) * (wirtingerBar k z + k z * wirtingerBar u z) := by
      simp only [wirtingerBar, h3, smul_apply, add_apply, smul_eq_mul]
      ring
    rw [dbar, (wirtinger_congr h5).2, h6, h4, (huk z (mem_of_mem_nhds hz)).2.1, h5.self_of_nhds]
    ring
  · have h1 : ContDiffAt ℝ 2 u z := by
      have h := contDiffOn_succ_of_wirtinger (n := 1) isOpen_ball hu
        (((contDiff_const.mul (hw.1.of_le (by simp))).add (contDiff_const.mul
          (conjCLE.contDiff.comp (hq.of_le (by simp))))).contDiffOn.congr
            fun w hw => (huk w hw).2.2)
        ((contDiff_const.mul (hq.of_le (by simp))).contDiffOn.congr fun w hw => (huk w hw).2.1)
      exact h.contDiffAt hz
    have h2 := wirtinger_wirtingerBar h1
    have h3 := hw.2 z
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by rw [hK]; linarith)),
      ofReal_one, one_mul] at h3
    have h4 : wirtingerBar u =ᶠ[𝓝 z] fun w => I / 2 * q' w := by
      filter_upwards [hz] with w hw using (huk w hw).2.1
    have h5 : wirtinger u =ᶠ[𝓝 z] fun w => -(1 / 2) *
        MeasurableRiemann.cauchyTransform (fun w => χ w * curvature κ α' w) w +
          I / 2 * conj (q' w) := by
      filter_upwards [hz] with w hw using (huk w hw).2.2
    have h6 := hw.1.differentiable (by simp) z
    rw [(wirtinger_congr h4).1, (wirtinger_congr h5).2, (wirtinger_const_mul _ hq1).1,
      (wirtinger_add (h6.const_mul _) (hq2.const_mul _)).2, (wirtinger_const_mul _ h6).2,
      (wirtinger_const_mul _ hq2).2, (wirtinger_conj hq1).2, h3, curvature, mul_conj'] at h2
    have h7 := congrArg re h2
    simp [← ofReal_pow] at h7
    linarith

/-- **Limits of almost vortices** in the radial gauge are vortices. -/
private theorem exists_isVortex_of_tendsto {E : ℝ} (hκ : 0 < κ) (hR : Tendsto R atTop atTop)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball 0 (R n))) (hα : ∀ n, ContDiffOn ℝ ∞ (α n) (ball 0 (R n)))
    (hradial : ∀ n, ∀ z ∈ ball 0 (R n), (conj z * q n z).re = 0)
    (hdbar : ∀ K, TendstoUniformlyOn (fun n => dbar (q n) (α n)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hcurv : ∀ K, TendstoUniformlyOn
      (fun n z => 2 * (wirtinger (q n) z).im - κ * (1 - ‖α n z‖ ^ 2)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hle : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖α n z‖ ≤ 1 + ε)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ z in closedBall 0 K, κ * (1 - ‖α n z‖ ^ 2) ≤ E + ε)
    (hα' : ∀ K, TendstoUniformlyOn α α' atTop (closedBall 0 K)) :
    ∃ q' : ℂ → ℂ, IsVortex κ q' α' ∧ (∀ z, (conj z * q' z).re = 0) ∧
      ∫ z, κ * (1 - ‖α' z‖ ^ 2) ≤ E ∧ ∀ K, TendstoUniformlyOn q q' atTop (closedBall 0 K) := by
  have hin (K : ℝ) : ∀ᶠ n in atTop, closedBall (0 : ℂ) K ⊆ ball 0 (R n) :=
    (hR.eventually_gt_atTop K).mono fun n hn => closedBall_subset_ball hn
  have hαc (K : ℝ) : ∀ᶠ n in atTop, ContinuousOn (α n) (closedBall 0 K) :=
    (hin K).mono fun n hn => (hα n).continuousOn.mono hn
  have hα'c : Continuous α' := continuous_iff_continuousAt.2 fun z =>
    ((hα' (‖z‖ + 1)).continuousOn (hαc _).frequently).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (by simp)) ball_subset_closedBall)
  have hF (K : ℝ) := tendstoUniformlyOn_curvature hκ (hαc K) (hcurv K) (hα' K)
  have hFc : Continuous (curvature κ α') :=
    continuous_const.mul (continuous_const.sub (hα'c.mul (continuous_conj.comp hα'c)))
  have hq' (K : ℝ) : TendstoUniformlyOn q (radialConnection (curvature κ α')) atTop
      (closedBall 0 K) := by
    refine (tendstoUniformlyOn_radialConnection ?_ hFc (hF K)).congr ?_
    · filter_upwards [hin K] with n hn
      exact continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        (continuous_im.comp_continuousOn
          ((contDiffOn_wirtinger isOpen_ball (hq n)).1.continuousOn.mono hn)))
    · filter_upwards [hin K] with n hn z hz
      exact (eq_integral_of_radialGauge ((hq n).of_le (by simp)) (hradial n) (hn hz)).symm
  have hf := isFactored_of_tendsto hR hq hα hdbar hF hq' hα'
  have hα's := hf.contDiff hα'c
  obtain ⟨hq's, he⟩ := hf.equations hα's
  have hmem (z : ℂ) : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.2 le_rfl
  have hle' (z : ℂ) : ‖α' z‖ ≤ 1 := le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto ((hα' _).tendsto_at (hmem z)).norm ((hle _ ε hε).mono fun n hn => hn z (hmem z))
  have hfc : Continuous fun z => κ * (1 - ‖α' z‖ ^ 2) := by fun_prop
  have hK (K : ℝ) : ∫ z in closedBall 0 K, κ * (1 - ‖α' z‖ ^ 2) ≤ E := by
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto
      (tendsto_integral_filter_of_dominated_convergence (fun _ => κ * (1 + 2 ^ 2)) ?_ ?_ ?_
        (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ?_)) (hE K ε hε)
    · filter_upwards [hαc K] with n hn using (continuousOn_const.mul
        (continuousOn_const.sub (hn.norm.pow 2))).aestronglyMeasurable measurableSet_closedBall
    · filter_upwards [hle K 1 one_pos] with n hn
      refine ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hn z hz) 2
      rw [norm_mul, Real.norm_of_nonneg hκ.le]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hκ.le <;>
        linarith [sq_nonneg ‖α n z‖]
    · exact integrableOn_const measure_closedBall_lt_top.ne
    · exact ((((hα' K).tendsto_at hz).norm.pow 2).const_sub 1).const_mul κ
  have hint : Integrable (fun z => κ * (1 - ‖α' z‖ ^ 2)) ∧ ∫ z, κ * (1 - ‖α' z‖ ^ 2) ≤ E := by
    have hc : AECover volume atTop fun n : ℕ => closedBall (0 : ℂ) n :=
      aecover_closedBall tendsto_natCast_atTop_atTop
    have h1 := hc.integrable_of_integral_bounded_of_nonneg_ae E
      (fun n => hfc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (n : ℝ)))
      (.of_forall fun z => ?_) (.of_forall fun n => hK n)
    · exact ⟨h1, le_of_tendsto' (hc.integral_tendsto_of_countably_generated h1) fun n => hK n⟩
    · exact mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hle' z)))
  refine ⟨_, ⟨hq's, hα's, fun z => (he z).1, fun z => (he z).2, hle', ?_⟩, fun z => ?_, hint.2, hq'⟩
  · simpa [hκ.ne'] using hint.1.const_mul κ⁻¹
  · exact tendsto_nhds_unique ((continuous_re.tendsto _).comp
      (((hq' _).tendsto_at (hmem z)).const_mul (conj z))) (tendsto_const_nhds.congr'
        ((hin ‖z‖).mono fun n hn => (hradial n z (hn (hmem z))).symm))

/-- Almost vortices in the radial gauge are Lipschitz on discs. -/
private theorem exists_lipschitzOnWith (hκ : 0 < κ) (hR : Tendsto R atTop atTop)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball 0 (R n))) (hα : ∀ n, ContDiffOn ℝ ∞ (α n) (ball 0 (R n)))
    (hradial : ∀ n, ∀ z ∈ ball 0 (R n), (conj z * q n z).re = 0)
    (hdbar : ∀ K, TendstoUniformlyOn (fun n => dbar (q n) (α n)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hcurv : ∀ K, TendstoUniformlyOn
      (fun n z => 2 * (wirtinger (q n) z).im - κ * (1 - ‖α n z‖ ^ 2)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hle : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖α n z‖ ≤ 1 + ε)
    (hdel : ∀ K, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖del (q n) (α n) z‖ ≤ C) (K : ℝ) :
    ∃ C : NNReal, ∀ᶠ n in atTop, (∀ z ∈ closedBall 0 K, ‖α n z‖ ≤ C) ∧
      LipschitzOnWith C (α n) (closedBall 0 K) := by
  obtain ⟨D, hD⟩ := hdel K
  set B := |K| * (1 + κ * 5)
  have hB : 0 ≤ B := by positivity
  refine ⟨⟨|D| + 2 + 2 * B, by positivity⟩, ?_⟩
  filter_upwards [hR.eventually_gt_atTop K, hD, hle K 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 (hdbar K) 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 (hcurv K) 1 one_pos] with n h1 h2 h3 h4 h5
  have hs := closedBall_subset_ball (x := (0 : ℂ)) h1
  refine ⟨fun z hz => (h3 z hz).trans ?_,
    (convex_closedBall 0 K).lipschitzOnWith_of_nnnorm_fderiv_le (fun z hz =>
      ((hα n).contDiffAt (isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)) fun z hz => ?_⟩
  · change 1 + 1 ≤ |D| + 2 + 2 * B
    linarith [abs_nonneg D]
  have hqz : ‖q n z‖ ≤ B := by
    rw [eq_integral_of_radialGauge ((hq n).of_le (by simp)) (hradial n) (hs hz), norm_mul, norm_mul,
      norm_I, one_mul]
    refine mul_le_mul ((mem_closedBall_zero_iff.1 hz).trans (le_abs_self K)) ?_ (norm_nonneg _)
      (abs_nonneg K)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 + κ * 5)
      fun t ht => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    have hm : t * z ∈ closedBall (0 : ℂ) K := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
    have h6 := abs_lt.1 ((dist_zero_left _).symm.trans_lt (h5 _ hm))
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h3 _ hm) 2) hκ.le
    have h8 := mul_nonneg hκ.le (sq_nonneg ‖α n (t * z)‖)
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.1.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  have h6 : ‖2 * wirtinger (α n) z‖ ≤ |D| + B * 2 := by
    rw [show 2 * wirtinger (α n) z = del (q n) (α n) z + I * conj (q n z) * α n z by rw [del]; ring]
    refine (norm_add_le _ _).trans (add_le_add ((h2 z hz).trans (le_abs_self D)) ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj]
    exact mul_le_mul hqz ((h3 z hz).trans (by norm_num)) (norm_nonneg _) hB
  have h7 : ‖2 * wirtingerBar (α n) z‖ ≤ 1 + B * 2 := by
    rw [show 2 * wirtingerBar (α n) z = dbar (q n) (α n) z + I * q n z * α n z by rw [dbar]; ring]
    refine (norm_add_le _ _).trans (add_le_add ((dist_zero_left _).symm.trans_le (h4 z hz).le) ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul]
    exact mul_le_mul hqz ((h3 z hz).trans (by norm_num)) (norm_nonneg _) hB
  change ‖fderiv ℝ (α n) z‖ ≤ |D| + 2 + 2 * B
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [norm_mul, norm_ofNat] at h6 h7
  rw [fderiv_apply_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) (norm_nonneg v)

/-- **Almost vortices converge to vortices**, in the radial gauge. -/
theorem exists_subseq_isVortex {κ E : ℝ} (hκ : 0 < κ) {q α : ℕ → ℂ → ℂ} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball 0 (R n)))
    (hα : ∀ n, ContDiffOn ℝ ∞ (α n) (ball 0 (R n)))
    (hradial : ∀ n, ∀ z ∈ ball 0 (R n), (conj z * q n z).re = 0)
    (hdbar : ∀ K, TendstoUniformlyOn (fun n => dbar (q n) (α n)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hcurv : ∀ K, TendstoUniformlyOn
      (fun n z => 2 * (wirtinger (q n) z).im - κ * (1 - ‖α n z‖ ^ 2)) (fun _ => 0) atTop
      (closedBall 0 K))
    (hle : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖α n z‖ ≤ 1 + ε)
    (hdel : ∀ K, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 K, ‖del (q n) (α n) z‖ ≤ C)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ z in closedBall 0 K, κ * (1 - ‖α n z‖ ^ 2) ≤ E + ε) :
    ∃ (s : ℕ → ℕ) (q' α' : ℂ → ℂ), StrictMono s ∧ IsVortex κ q' α' ∧
      (∀ z, (conj z * q' z).re = 0) ∧ ∫ z, κ * (1 - ‖α' z‖ ^ 2) ≤ E ∧
      ∀ K, TendstoUniformlyOn (fun n => q (s n)) q' atTop (closedBall 0 K) ∧
        TendstoUniformlyOn (fun n => α (s n)) α' atTop (closedBall 0 K) := by
  obtain ⟨s, α', hs, hα'⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    (exists_lipschitzOnWith hκ hR hq hα hradial hdbar hcurv hle hdel)
  have ht := hs.tendsto_atTop
  obtain ⟨q', h1, h2, h3, h4⟩ := exists_isVortex_of_tendsto (q := fun n => q (s n)) hκ (hR.comp ht)
    (fun n => hq (s n)) (fun n => hα (s n)) (fun n => hradial (s n))
    (fun K v hv => ht.eventually (hdbar K v hv)) (fun K v hv => ht.eventually (hcurv K v hv))
    (fun K ε hε => ht.eventually (hle K ε hε)) (fun K ε hε => ht.eventually (hE K ε hε)) hα'
  exact ⟨s, q', α', hs, h1, h2, h3, fun K => ⟨h4 K, hα' K⟩⟩

end SeibergWitten.PlaneVortex
