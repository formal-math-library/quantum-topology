/-
Near vortices on large discs.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.RadialPrimitive
import Canon.Lemmas.SeibergWitten.PlaneVortex.AlmostVortex
import Canon.Lemmas.SeibergWitten.PlaneVortex.Flux

/-!
# Near vortices

A near vortex is a pair of a connection and a function on a disc which obeys the vortex equations up
to errors of the size `K / ρ`. On large discs near vortices of bounded energy are near vortices on
the plane, up to changes of gauge. So they inherit what holds for all functions near vortices: for
example, a near vortex which is small at the centre has nearly the energy `2π`.

## Main definition

* `SeibergWitten.PlaneVortex.IsNearVortex`

## Main results

* `SeibergWitten.PlaneVortex.exists_radial_gauge`: **the radial gauge.**
* `SeibergWitten.PlaneVortex.exists_forall_isNearVortex`: **compactness.**
* `SeibergWitten.PlaneVortex.exists_forall_le_energy`: **quantisation.**
-/

open Complex Set Filter Metric MeasureTheory Topology StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- On the disc of radius `R` about `c` the pair `(q, α)` is a vortex up to errors of the size
`K / ρ`. -/
structure IsNearVortex (κ K ρ : ℝ) (c : ℂ) (R : ℝ) (q α : ℂ → ℂ) : Prop where
  contDiffOn_connection : ContDiffOn ℝ ∞ q (ball c R)
  contDiffOn_section : ContDiffOn ℝ ∞ α (ball c R)
  norm_dbar_le (z : ℂ) (hz : z ∈ ball c R) : ‖dbar q α z‖ ≤ K / ρ
  abs_curvature_sub_le (z : ℂ) (hz : z ∈ ball c R) :
    |2 * (wirtinger q z).im - κ * (1 - ‖α z‖ ^ 2)| ≤ K / ρ
  norm_sq_le (z : ℂ) (hz : z ∈ ball c R) : ‖α z‖ ^ 2 ≤ 1 + K / ρ
  norm_del_le (z : ℂ) (hz : z ∈ ball c R) : ‖del q α z‖ ≤ K

variable {κ K ρ R : ℝ} {c : ℂ} {q α : ℂ → ℂ}

/-- The Wirtinger derivatives of a translate. -/
theorem wirtinger_comp_add_left (f : ℂ → ℂ) (c z : ℂ) :
    wirtinger (fun w => f (c + w)) z = wirtinger f (c + z) ∧
      wirtingerBar (fun w => f (c + w)) z = wirtingerBar f (c + z) := by
  simp only [wirtinger, wirtingerBar, fderiv_comp_add_left, and_self]

/-- Translates of a near vortex. -/
theorem IsNearVortex.comp_add_left (h : IsNearVortex κ K ρ c R q α) :
    IsNearVortex κ K ρ 0 R (fun z => q (c + z)) fun z => α (c + z) := by
  have hs (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : c + z ∈ ball c R := by simpa using hz
  have h1 : ContDiff ℝ ∞ fun z : ℂ => c + z := contDiff_const.add contDiff_id
  exact {
    contDiffOn_connection := h.contDiffOn_connection.comp h1.contDiffOn hs
    contDiffOn_section := h.contDiffOn_section.comp h1.contDiffOn hs
    norm_dbar_le z hz := by
      rw [dbar, (wirtinger_comp_add_left α c z).2]
      exact h.norm_dbar_le _ (hs z hz)
    abs_curvature_sub_le z hz := by
      rw [(wirtinger_comp_add_left q c z).1]
      exact h.abs_curvature_sub_le _ (hs z hz)
    norm_sq_le z hz := h.norm_sq_le _ (hs z hz)
    norm_del_le z hz := by
      rw [del, (wirtinger_comp_add_left α c z).1]
      exact h.norm_del_le _ (hs z hz) }

private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast

/-- Changes of gauge keep the curvature. -/
theorem im_wirtinger_add {f : ℂ → ℝ} {z : ℂ} (hq : DifferentiableAt ℝ q z)
    (hf : ContDiffAt ℝ 2 f z) :
    (wirtinger (fun w => q w + 2 * wirtingerBar (fun x => (f x : ℂ)) w) z).im =
      (wirtinger q z).im := by
  set F : ℂ → ℂ := fun x => (f x : ℂ) with hF
  have hFs : ContDiffAt ℝ 2 F z := ofRealCLM.contDiff.contDiffAt.comp z hf
  have h1 : wirtingerBar F =ᶠ[𝓝 z] fun w => conj (wirtinger F w) := by
    filter_upwards [hFs.eventually (by simp)] with w hw
    have h2 := (wirtinger_conj (hw.differentiableAt two_ne_zero)).2
    simp only [hF, conj_ofReal] at h2
    exact h2
  have h2 (v : ℂ) : DifferentiableAt ℝ (fun w => fderiv ℝ F w v) z :=
    ((hFs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h3 : DifferentiableAt ℝ (wirtinger F) z :=
    ((h2 1).sub ((h2 I).const_mul I)).mul_const (2⁻¹ : ℂ)
  have h4 : DifferentiableAt ℝ (wirtingerBar F) z :=
    ((h2 1).add ((h2 I).const_mul I)).mul_const (2⁻¹ : ℂ)
  rw [(wirtinger_add hq (h4.const_mul 2)).1, (wirtinger_const_mul 2 h4).1, (wirtinger_congr h1).1,
    (wirtinger_conj h3).1, hF, wirtingerBar_wirtinger_ofReal hf, conj_ofReal, add_im,
    ← ofReal_ofNat, ← ofReal_mul, ofReal_im, add_zero]

/-- **The radial gauge.** -/
theorem exists_radial_gauge (hq : ContDiffOn ℝ ∞ q (ball 0 R)) : ∃ f : ℂ → ℝ,
    ContDiffOn ℝ ∞ f (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R,
      (conj z * (q z + 2 * wirtingerBar (fun x => (f x : ℂ)) z)).re = 0 := by
  obtain hR | hR := le_or_gt R 0
  · exact ⟨0, by simp [ball_eq_empty.2 hR], by simp [ball_eq_empty.2 hR]⟩
  obtain ⟨f, hf, -, hf'⟩ := ConvexPrimitive.exists_radial_primitive (convex_ball (0 : ℂ) R)
    isOpen_ball (mem_ball_self hR) (α := fun z => -innerSL ℝ (q z))
    ((innerSL ℝ (E := ℂ)).contDiff.comp_contDiffOn hq).neg 0
  refine ⟨f, hf, fun z hz => ?_⟩
  have h1 := hf' z hz
  have hd : DifferentiableAt ℝ f z := (hf.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)
  have h2 (v : ℂ) : fderiv ℝ (fun w => (f w : ℂ)) z v = fderiv ℝ f z v :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv v
  have h3 (v : ℂ) : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    conv_lhs => rw [← re_add_im v, ← mul_one (v.re : ℂ), ← real_smul, ← real_smul, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h4 : fderiv ℝ f z z = -(conj z * q z).re := by
    simpa [innerSL_apply_apply, Complex.inner, mul_comm] using h1
  rw [h3 z] at h4
  rw [wirtingerBar, h2, h2, mul_add, add_re, ← neg_eq_iff_eq_neg.2 h4]
  simp
  ring

/-- Near vortices in the radial gauge. -/
theorem IsNearVortex.exists_radial (h : IsNearVortex κ K ρ c R q α) : ∃ q' α' : ℂ → ℂ,
    IsNearVortex κ K ρ 0 R q' α' ∧ (∀ z ∈ ball (0 : ℂ) R, (conj z * q' z).re = 0) ∧
      ∀ z, ‖α' z‖ = ‖α (c + z)‖ := by
  have h0 := h.comp_add_left
  obtain ⟨f, hf, hr⟩ := exists_radial_gauge h0.contDiffOn_connection
  have hn (z : ℂ) : ‖exp (I * f z)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  have hF : ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) (ball 0 R) := ofRealCLM.contDiff.comp_contDiffOn hf
  have hd {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R)) {z : ℂ} (hz : z ∈ ball 0 R) :
      DifferentiableAt ℝ g z :=
    (hg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hf1 {z : ℂ} (hz : z ∈ ball 0 R) : ContDiffAt ℝ ∞ f z :=
    hf.contDiffAt (isOpen_ball.mem_nhds hz)
  refine ⟨fun z => q (c + z) + 2 * wirtingerBar (fun x => (f x : ℂ)) z,
    fun z => exp (I * f z) * α (c + z), ?_, hr, fun z => by rw [norm_mul, hn, one_mul]⟩
  exact {
    contDiffOn_connection := h0.contDiffOn_connection.add
      (contDiffOn_const.mul (contDiffOn_wirtinger isOpen_ball hF).2)
    contDiffOn_section := (contDiffOn_const.mul hF).cexp.mul h0.contDiffOn_section
    norm_dbar_le z hz := by
      rw [dbar_exp_mul (q := fun z => q (c + z)) (η := fun z => α (c + z))
        ((hf1 hz).differentiableAt (by simp)) (hd h0.contDiffOn_section hz), norm_mul, hn, one_mul]
      exact h0.norm_dbar_le z hz
    abs_curvature_sub_le z hz := by
      rw [im_wirtinger_add (q := fun z => q (c + z)) (hd h0.contDiffOn_connection hz)
        ((hf1 hz).of_le two_le_infty), norm_mul, hn, one_mul]
      exact h0.abs_curvature_sub_le z hz
    norm_sq_le z hz := by
      rw [norm_mul, hn, one_mul]
      exact h0.norm_sq_le z hz
    norm_del_le z hz := by
      rw [del_exp_mul (q := fun z => q (c + z)) (η := fun z => α (c + z))
        ((hf1 hz).differentiableAt (by simp)) (hd h0.contDiffOn_section hz), norm_mul, hn, one_mul]
      exact h0.norm_del_le z hz }

/-- **Near vortices converge to vortices**, up to changes of gauge. -/
theorem exists_subseq_tendsto_norm {K E : ℝ} (hκ : 0 < κ) {ρ R : ℕ → ℝ} {c : ℕ → ℂ}
    {q α : ℕ → ℂ → ℂ} (h : ∀ n, IsNearVortex κ K (ρ n) (c n) (R n) (q n) (α n))
    (hρ : Tendsto ρ atTop atTop) (hR : Tendsto R atTop atTop)
    (hE : ∀ r, ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ z in closedBall (c n) r, κ * (1 - ‖α n z‖ ^ 2) ≤ E + ε) :
    ∃ (s : ℕ → ℕ) (q' α' : ℂ → ℂ), StrictMono s ∧ IsVortex κ q' α' ∧
      (∀ z, (conj z * q' z).re = 0) ∧ ∫ z, κ * (1 - ‖α' z‖ ^ 2) ≤ E ∧ ∀ r, TendstoUniformlyOn
        (fun n z => ‖α (s n) (c (s n) + z)‖) (fun z => ‖α' z‖) atTop (closedBall 0 r) := by
  choose q₀ α₀ h0 hr hn using fun n => (h n).exists_radial
  have hin (r : ℝ) : ∀ᶠ n in atTop, closedBall (0 : ℂ) r ⊆ ball 0 (R n) :=
    (hR.eventually_gt_atTop r).mono fun n hn => closedBall_subset_ball hn
  have hK : Tendsto (fun n => K / ρ n) atTop (𝓝 0) := hρ.const_div_atTop K
  have hu {f : ℕ → ℂ → ℝ} (hf : ∀ n, ∀ z ∈ ball (0 : ℂ) (R n), |f n z| ≤ K / ρ n) (r : ℝ) :
      TendstoUniformlyOn f (fun _ => 0) atTop (closedBall 0 r) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hin r, hK.eventually_lt_const hε] with n h4 h5 z hz
    rw [dist_zero_left]
    exact (hf n z (h4 hz)).trans_lt h5
  obtain ⟨s, q', α', hs, h1, h1', h2, h3⟩ := exists_subseq_isVortex (E := E) hκ hR
    (fun n => (h0 n).contDiffOn_connection) (fun n => (h0 n).contDiffOn_section) hr
    (fun r => Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
      filter_upwards [hin r, hK.eventually_lt_const hε] with n h4 h5 z hz
      rw [dist_zero_left]
      exact ((h0 n).norm_dbar_le z (h4 hz)).trans_lt h5)
    (hu fun n => (h0 n).abs_curvature_sub_le)
    (fun r ε hε => by
      filter_upwards [hin r, hK.eventually_lt_const hε] with n h4 h5 z hz
      refine le_of_sq_le_sq ?_ (by positivity)
      have h6 := (h0 n).norm_sq_le z (h4 hz)
      nlinarith)
    (fun r => ⟨K, (hin r).mono fun n hn z hz => (h0 n).norm_del_le z (hn hz)⟩)
    (fun r ε hε => by
      filter_upwards [hE r ε hε] with n h4
      refine le_of_eq_of_le ?_ h4
      simp only [hn]
      have h5 := (measurePreserving_add_left volume (c n)).setIntegral_preimage_emb
        (Homeomorph.addLeft (c n)).measurableEmbedding (fun z => κ * (1 - ‖α n z‖ ^ 2))
        (closedBall (c n) r)
      rw [← h5]
      congr 2
      ext z
      simp)
  refine ⟨s, q', α', hs, h1, h1', h2, fun r => ?_⟩
  have h4 := uniformContinuous_norm.comp_tendstoUniformlyOn (h3 r).2
  simpa only [Function.comp_def, hn] using h4

/-- The energy density of a near vortex is integrable. -/
theorem IsNearVortex.integrableOn (h : IsNearVortex κ K ρ c R q α) :
    IntegrableOn (fun z => κ * (1 - ‖α z‖ ^ 2)) (ball c R) := by
  have hc := h.contDiffOn_section.continuousOn
  refine IntegrableOn.of_bound measure_ball_lt_top
    (ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_ball) (|κ| * (1 + |1 + K / ρ|))
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg κ)
  have h1 := (h.norm_sq_le z hz).trans (le_abs_self _)
  constructor <;> linarith [sq_nonneg ‖α z‖, abs_nonneg (1 + K / ρ)]

/-- The energy nearly increases with the set. -/
theorem setIntegral_energy_le {δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hR : 0 ≤ R) {S T : Set ℂ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) (hTR : T ⊆ ball c R)
    (hα : ∀ z ∈ T, ‖α z‖ ^ 2 ≤ 1 + δ) (hi : IntegrableOn (fun z => κ * (1 - ‖α z‖ ^ 2)) T) :
    ∫ z in S, κ * (1 - ‖α z‖ ^ 2) ≤
      (∫ z in T, κ * (1 - ‖α z‖ ^ 2)) + κ * δ * (Real.pi * R ^ 2) := by
  have h2 := setIntegral_ge_of_const_le_real (c := -(κ * δ)) (hT.diff hS)
    ((measure_mono (sdiff_subset.trans hTR)).trans_lt measure_ball_lt_top).ne
    (fun z hz => by
      have h3 := mul_le_mul_of_nonneg_left (hα z hz.1) hκ
      linarith) (hi.mono_set sdiff_subset)
  have h3 : volume.real (T \ S) ≤ Real.pi * R ^ 2 := by
    refine (measureReal_mono (sdiff_subset.trans hTR) measure_ball_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Complex.volume_ball]
    simp [hR, mul_comm]
  rw [setIntegral_sdiff hS hi hST] at h2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ hδ)
  linarith

/-- **Compactness**: what holds for all functions near the norms of vortices of bounded energy holds
for near vortices on large discs. -/
theorem exists_forall_isNearVortex (hκ : 0 < κ) (K E : ℝ) {P : ℝ → (ℂ → ℝ) → Prop}
    (hP : ∀ (R : ℕ → ℝ) (N : ℕ → ℂ → ℝ) (q' α' : ℂ → ℂ), Tendsto R atTop atTop →
      IsVortex κ q' α' → (∀ z, (conj z * q' z).re = 0) → ∫ z, κ * (1 - ‖α' z‖ ^ 2) ≤ E →
      (∀ r, TendstoUniformlyOn N (fun z => ‖α' z‖) atTop (closedBall 0 r)) → ∃ n, P (R n) (N n)) :
    ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c q α, IsNearVortex κ K ρ c R q α →
      ∫ z in ball c R, κ * (1 - ‖α z‖ ^ 2) ≤ E → P R fun z => ‖α (c + z)‖ := by
  by_contra! H
  choose ρ hρ c q α h hE hn using fun n : ℕ =>
    H (n + 1) ((n + 1) ^ 3) (by positivity) (by positivity)
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hK : 0 ≤ K := (norm_nonneg _).trans ((h 0).norm_del_le (c 0) (mem_ball_self (by simp)))
  obtain ⟨s, q', α', hs, h1, h2, h3, h4⟩ := exists_subseq_tendsto_norm (E := E) hκ h
    (tendsto_atTop_mono (fun n => (le_self_pow₀ (by simp) three_ne_zero).trans (hρ n)) hR) hR
    fun r ε hε => by
      have h5 : Tendsto (fun n : ℕ => κ * K * Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        hR.const_div_atTop _
      filter_upwards [hR.eventually_gt_atTop r, h5.eventually_lt_const hε] with n h6 h7
      have h8 := setIntegral_energy_le (δ := K / ρ n) hκ.le
        ((norm_nonneg _).trans ((h n).norm_dbar_le (c n) (mem_ball_self (by positivity))))
        (by positivity) measurableSet_closedBall measurableSet_ball (closedBall_subset_ball h6)
        subset_rfl (h n).norm_sq_le (h n).integrableOn
      have h9 : κ * (K / ρ n) * (Real.pi * ((n : ℝ) + 1) ^ 2) ≤
          κ * K * Real.pi / ((n : ℝ) + 1) := by
        have h10 : 0 < ρ n := lt_of_lt_of_le (by positivity) (hρ n)
        have h11 : ((n : ℝ) + 1) ^ 2 / ρ n ≤ 1 / ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ h10 (by positivity)]
          linarith [hρ n]
        calc _ = κ * K * Real.pi * (((n : ℝ) + 1) ^ 2 / ρ n) := by ring
          _ ≤ κ * K * Real.pi * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h11 (by positivity)
          _ = _ := by ring
      linarith [hE n]
  obtain ⟨n, h5⟩ := hP _ _ q' α' (hR.comp hs.tendsto_atTop) h1 h2 h3 h4
  exact hn (s n) h5

/-- A vortex of energy less than `2π` is trivial. -/
theorem norm_eq_one_of_energy_lt (hκ : 0 < κ) (h : IsVortex κ q α)
    (hE : ∫ z, κ * (1 - ‖α z‖ ^ 2) < 2 * Real.pi) (z : ℂ) : ‖α z‖ = 1 := by
  obtain ⟨P, u, hP, hu, hα, hI⟩ := h.exists_eq_mul_exp hκ
  have h1 : P.natDegree = 0 := by
    by_contra h2
    have h3 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
    rw [hI] at hE
    nlinarith [Real.pi_pos]
  have h2 : Continuous fun z => κ * (1 - ‖α z‖ ^ 2) := by
    have := h.contDiff_section.continuous
    fun_prop
  have h3 (z : ℂ) : 0 ≤ κ * (1 - ‖α z‖ ^ 2) :=
    mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)))
  have h4 := (integral_eq_zero_iff_of_nonneg h3 (h.integrable.const_mul κ)).1 (by simp [hI, h1])
  have h5 := congrFun (Continuous.ae_eq_iff_eq volume h2 continuous_const |>.1 h4) z
  have h6 : ‖α z‖ ^ 2 = 1 := by
    have := (mul_eq_zero.1 h5).resolve_left hκ.ne'
    linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h6

/-- **Quantisation**: a near vortex which is small at the centre has nearly the energy `2π`. -/
theorem exists_forall_le_energy (hκ : 0 < κ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c q α, IsNearVortex κ K ρ c R q α →
      ‖α c‖ ≤ 1 - ε → 2 * Real.pi - ε ≤ ∫ z in ball c R, κ * (1 - ‖α z‖ ^ 2) := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_isNearVortex hκ K (2 * Real.pi - ε)
    (P := fun _ N => 1 - ε < N 0) fun R N q' α' hR h1 h2 h3 h4 => by
      have h5 := norm_eq_one_of_energy_lt hκ h1 (by linarith) 0
      exact (((h4 0).tendsto_at (mem_closedBall_self le_rfl)).eventually_const_lt
        (by rw [h5]; linarith)).exists
  refine ⟨R, ρ₀, hR, hρ₀, fun ρ hρ c q α h1 h2 => ?_⟩
  by_contra! h3
  exact lt_irrefl _ ((h ρ hρ c q α h1 h3.le).trans_le (by simpa using h2))

end SeibergWitten.PlaneVortex
