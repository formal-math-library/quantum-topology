/-
The Bochner inequality integrated over the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Bochner
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerInversion
import Canon.Lemmas.Riemannian.Surgery.Width.SphereChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Bochner inequality integrated over the sphere

For a smooth map of the sphere the margin against the round density extends continuously to the
sphere, and the flux is `O(1 / |z|²)`, so the Bochner inequality integrates to `∫ margin ≤ 0`.

* `Riemannian.Width.continuousAt_jetEnergy`, `continuousAt_bochnerMargin`: the Bochner terms are
  continuous in the jet.
* `Riemannian.Width.margin_inv`: the margin against the round density in the two charts.
* `Riemannian.Width.integral_bochnerMargin_nonpos`: the integrated inequality.
-/

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {k δ : ℝ}

section Continuity

variable {j₀ : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E)}

omit [FiniteDimensional ℝ E] in
/-- The energy density is continuous in the jet. -/
theorem continuousAt_jetEnergy (hG : IsMetricOn G U) (hy : j₀.2.1 ∈ U) :
    ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetEnergy G j.1 j.2.1 j.2.2.1) j₀ := by
  have hGc : ContinuousAt G j₀.2.1 := (hG.contDiffAt hy).continuousAt
  have hg : ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => G j.2.1) j₀ :=
    hGc.comp (f := fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.2.1) (by fun_prop)
  refine ContinuousAt.div ?_ (continuous_roundDensity.continuousAt.comp continuousAt_fst)
    (roundDensity_pos _).ne'
  exact (((hg.clm_apply (by fun_prop)).clm_apply (by fun_prop)).add
    ((hg.clm_apply (by fun_prop)).clm_apply (by fun_prop))).div_const 2

/-- The curvature term is continuous in the jet. -/
theorem continuousAt_jetCurvature (hG : IsMetricOn G U) (hy : j₀.2.1 ∈ U) :
    ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetCurvature G j.2.1 j.2.2.1) j₀ := by
  set g := fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.2.1 with hgdef
  have hg : ContinuousAt g j₀ := by fun_prop
  have hGc : ContinuousAt (fun j => G (g j)) j₀ := (hG.contDiffAt hy).continuousAt.comp (f := g) hg
  have hC : ContinuousAt (fun j => christoffelCLM G (g j)) j₀ :=
    (hG.contDiffOn_christoffelCLM.continuousOn.continuousAt (hG.isOpen.mem_nhds hy)).comp (f := g) hg
  have hDC : ContinuousAt (fun j => fderiv ℝ (christoffelCLM G) (g j)) j₀ :=
    ((hG.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hG.isOpen (by simp)).continuousAt
      (hG.isOpen.mem_nhds hy)).comp (f := g) hg
  have hP : ∀ a : ℂ, ContinuousAt
      (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.2.2.1 a) j₀ := fun a => by fun_prop
  have hev : ∀ᶠ j in 𝓝 j₀, jetCurvature G j.2.1 j.2.2.1 = G (g j)
      (fderiv ℝ (christoffelCLM G) (g j) (j.2.2.1 1) (j.2.2.1 I) (j.2.2.1 I) -
        fderiv ℝ (christoffelCLM G) (g j) (j.2.2.1 I) (j.2.2.1 1) (j.2.2.1 I) +
        christoffelCLM G (g j) (j.2.2.1 1) (christoffelCLM G (g j) (j.2.2.1 I) (j.2.2.1 I)) -
        christoffelCLM G (g j) (j.2.2.1 I) (christoffelCLM G (g j) (j.2.2.1 1) (j.2.2.1 I)))
      (j.2.2.1 1) := by
    filter_upwards [hg.eventually_mem (hG.isOpen.mem_nhds hy)] with j hj
    rw [jetCurvature, hG.curvature_eq (show j.2.1 ∈ U from hj)]
  refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
  exact (hGc.clm_apply (((((hDC.clm_apply (hP 1)).clm_apply (hP I)).clm_apply (hP I)).sub
    (((hDC.clm_apply (hP I)).clm_apply (hP 1)).clm_apply (hP I))).add
      ((hC.clm_apply (hP 1)).clm_apply ((hC.clm_apply (hP I)).clm_apply (hP I))) |>.sub
      ((hC.clm_apply (hP I)).clm_apply ((hC.clm_apply (hP 1)).clm_apply (hP I))))).clm_apply (hP 1)

/-- The tension and the defects are continuous in the jet. -/
theorem continuousAt_tensionSq_defectSq (hG : IsMetricOn G U) (hy : j₀.2.1 ∈ U) :
    ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        tensionSq G j.2.1 j.2.2.1 j.2.2.2) j₀ ∧
      ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2) j₀ := by
  set g := fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.2.1 with hgdef
  have hg : ContinuousAt g j₀ := by fun_prop
  have hGc : ContinuousAt (fun j => G (g j)) j₀ := (hG.contDiffAt hy).continuousAt.comp (f := g) hg
  have hC : ContinuousAt (fun j => christoffelCLM G (g j)) j₀ :=
    (hG.contDiffOn_christoffelCLM.continuousOn.continuousAt (hG.isOpen.mem_nhds hy)).comp (f := g) hg
  have hP : ∀ a : ℂ, ContinuousAt
      (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => j.2.2.1 a) j₀ := fun a => by fun_prop
  have hH : ∀ a b : ℂ, ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetHessian G j.2.1 j.2.2.1 j.2.2.2 a b) j₀ := fun a b =>
    ContinuousAt.add (by fun_prop) ((hC.clm_apply (hP a)).clm_apply (hP b))
  have hl : ∀ a : ℂ, ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      roundLogDeriv j.1 a) j₀ := fun a => by
    unfold roundLogDeriv
    refine ContinuousAt.div (by fun_prop)
      (continuousAt_const.add (continuous_normSq.continuousAt.comp continuousAt_fst)) ?_
    have := normSq_nonneg j₀.1
    positivity
  have hτ := (hH 1 1).add (hH I I)
  have hα := (((hH 1 1).sub (hH I I)).sub ((hl 1).smul (hP 1))).add ((hl I).smul (hP I))
  have hβ := (((hH 1 I).const_smul (2 : ℝ)).sub ((hl 1).smul (hP I))).sub ((hl I).smul (hP 1))
  exact ⟨(hGc.clm_apply hτ).clm_apply hτ,
    ((hGc.clm_apply hα).clm_apply hα).add ((hGc.clm_apply hβ).clm_apply hβ)⟩

omit [FiniteDimensional ℝ E] in
/-- The weight is continuous in the jet. -/
theorem continuousAt_jetWeight (hG : IsMetricOn G U) (hy : j₀.2.1 ∈ U) (hδ : 0 < δ) (r : ℝ) :
    ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      (jetEnergy G j.1 j.2.1 j.2.2.1 + δ) ^ r) j₀ := by
  refine ((continuousAt_jetEnergy hG hy).add continuousAt_const).rpow_const (Or.inl ?_)
  have : 0 ≤ jetEnergy G j₀.1 j₀.2.1 j₀.2.2.1 := jetEnergy_nonneg fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hG.pos _ hy w hw).le
  simp only [Pi.add_apply]
  positivity

/-- The margin is continuous in the jet. -/
theorem continuousAt_bochnerMargin (hG : IsMetricOn G U) (hy : j₀.2.1 ∈ U) (hδ : 0 < δ) :
    ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      bochnerMargin G k δ j.1 j.2.1 j.2.2.1 j.2.2.2) j₀ := by
  obtain ⟨hT, hD⟩ := continuousAt_tensionSq_defectSq hG hy
  have hr : ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      roundDensity j.1) j₀ := continuous_roundDensity.continuousAt.comp continuousAt_fst
  have hne := (roundDensity_pos j₀.1).ne'
  exact (continuousAt_jetWeight hG hy hδ _).mul
    (((((hD.const_mul k).sub hT).div (hr.const_mul 2) (mul_ne_zero two_ne_zero hne)).add
      ((hr.const_mul 2).mul (continuousAt_jetEnergy hG hy))).sub
        (((continuousAt_jetCurvature hG hy).const_mul 2).div hr hne))

omit [FiniteDimensional ℝ E] in
/-- The two-jet of a smooth map is continuous. -/
theorem continuous_jet {u : ℂ → E} (hu : ContDiff ℝ ∞ u) :
    Continuous fun z => (z, u z, fderiv ℝ u z, fderiv ℝ (fderiv ℝ u) z) :=
  continuous_id.prodMk (hu.continuous.prodMk ((hu.continuous_fderiv (by simp)).prodMk
    ((hu.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))))

end Continuity

/-- A function of the sphere, given in the two charts, is bounded. -/
theorem exists_abs_le_of_sphere {F F' : ℂ → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ z ≠ 0, F z = F' z⁻¹) : ∃ B, 0 ≤ B ∧ ∀ z, |F z| ≤ B := by
  obtain ⟨B₁, h₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨B₂, h₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF'.continuousOn
  refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun z => ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact (h₁ z (mem_closedBall_zero_iff.2 hz)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rw [h z fun h0 => by simp [h0] at hz; linarith]
    refine (h₂ z⁻¹ ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz.le

/-- A continuous function below the divergence of a field that is `O(1 / |z|²)` has integral at
most zero. -/
theorem integral_nonpos_of_le_div {M : ℂ → ℝ} {J : ℂ → ℂ → ℝ} {C : ℝ} (hMc : Continuous M)
    (hMi : Integrable M) (hJ : ∀ a, ContDiff ℝ 1 (J a)) (hC : 0 ≤ C)
    (hflux : ∀ z, ∀ a ∈ ({1, I} : Set ℂ), |J a z| ≤ C * √(roundDensity z))
    (hle : ∀ z, M z ≤ fderiv ℝ (J 1) z 1 + fderiv ℝ (J I) z I) : ∫ z, M z ≤ 0 := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    ((φ.contDiff (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  set ψ : ℕ → ℂ → ℝ := fun n z => φ (((n : ℝ) + 1)⁻¹ • z) with hψ
  have hψd : ∀ n, ContDiff ℝ 1 (ψ n) := fun n => φ.contDiff.comp (contDiff_id.const_smul _)
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    φ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))
  have hint : ∀ (n : ℕ) {g : ℂ → ℝ}, Continuous g → Integrable fun z => ψ n z * g z :=
    fun n g hg => ((hψd n).continuous.mul hg).integrable_of_hasCompactSupport (hψc n).mul_right
  -- test the inequality
  have hstep : ∀ n : ℕ, ∫ z, ψ n z * M z ≤
      2 * (D * C) * (2 * Real.pi * 4) * 2 / ((n : ℝ) + 1) := by
    intro n
    set R : ℝ := (n : ℝ) + 1 with hR
    have hR0 : 0 < R := by positivity
    have hda : ∀ a, Continuous fun z => fderiv ℝ (J a) z a := fun a =>
      ((hJ a).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hψa : ∀ a, Continuous fun z => fderiv ℝ (ψ n) z a := fun a =>
      ((hψd n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp : ∀ a, Integrable fun z => fderiv ℝ (ψ n) z a * J a z := fun a =>
      ((hψa a).mul (hJ a).continuous).integrable_of_hasCompactSupport
        ((hψc n).fderiv_apply ℝ a).mul_right
    have hparts : ∀ a, ∫ z, ψ n z * fderiv ℝ (J a) z a = -∫ z, fderiv ℝ (ψ n) z a * J a z :=
      fun a => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hsupp a)
        (hint n (hda a)) (hint n (hJ a).continuous)
        (fun x _ => (hψd n).differentiable one_ne_zero x)
        (fun x _ => (hJ a).differentiable one_ne_zero x)
    have hle' : ∫ z, ψ n z * M z ≤
        (∫ z, ψ n z * fderiv ℝ (J 1) z 1) + ∫ z, ψ n z * fderiv ℝ (J I) z I := by
      rw [← integral_add (hint n (hda 1)) (hint n (hda I))]
      refine integral_mono (hint n hMc) ((hint n (hda 1)).add (hint n (hda I))) fun z => ?_
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (hle z) φ.nonneg
    refine hle'.trans ?_
    rw [hparts, hparts]
    have hbd : ∀ a ∈ ({1, I} : Set ℂ), -∫ z, fderiv ℝ (ψ n) z a * J a z ≤
        (D * C) * (2 * Real.pi * 4) * 2 / R := by
      intro a ha
      have hpt : ∀ z, ‖fderiv ℝ (ψ n) z a * J a z‖ ≤
          (Metric.closedBall (0 : ℂ) (2 * R)).indicator (fun _ => D * C * 4 / R ^ 3) z := by
        intro z
        have hd : fderiv ℝ (ψ n) z a = R⁻¹ * fderiv ℝ φ (R⁻¹ • z) a := by
          have hd1 : DifferentiableAt ℝ (fun z : ℂ => R⁻¹ • z) z :=
            (differentiable_id.const_smul R⁻¹) z
          rw [show ψ n = φ ∘ fun z => R⁻¹ • z from rfl,
            fderiv_comp z ((φ.contDiff (n := 1)).differentiable one_ne_zero _) hd1,
            fderiv_fun_const_smul (f := fun z : ℂ => z) differentiableAt_id R⁻¹]
          simp
        by_cases hz : R⁻¹ • z ∈ Metric.closedBall (0 : ℂ) 2 \ Metric.ball 0 1
        · have hzn : R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R := by
            simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
              norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0] at hz
            constructor
            · exact (one_le_inv_mul₀ hR0).1 hz.2
            · rw [mul_comm]; exact (inv_mul_le_iff₀ hR0).1 hz.1
          rw [indicator_of_mem (mem_closedBall_zero_iff.2 hzn.2), norm_mul, hd, norm_mul,
            Real.norm_eq_abs R⁻¹, abs_of_pos (inv_pos.2 hR0)]
          have h1 : ‖fderiv ℝ φ (R⁻¹ • z) a‖ ≤ D := by
            refine ((fderiv ℝ φ _).le_opNorm a).trans ?_
            have ha1 : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp
            rw [ha1, mul_one]
            exact hD _ hz.1
          have h2 : ‖J a z‖ ≤ C * (4 / R ^ 2) := by
            refine (hflux z a ha).trans (mul_le_mul_of_nonneg_left ?_ hC)
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            rw [roundDensity, normSq_eq_norm_sq, div_pow, ← pow_mul]
            refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (?_ : R ^ (2 * 2) ≤ (1 + ‖z‖ ^ 2) ^ 2)).trans
                (div_le_div_of_nonneg_right (by norm_num) (by positivity))
            rw [pow_mul]
            gcongr
            nlinarith
          have hD0 : 0 ≤ D := (norm_nonneg _).trans h1
          calc R⁻¹ * ‖fderiv ℝ φ (R⁻¹ • z) a‖ * ‖J a z‖ ≤ R⁻¹ * D * (C * (4 / R ^ 2)) := by
                gcongr
            _ = D * C * 4 / R ^ 3 := by field_simp
        · have h0 : fderiv ℝ φ (R⁻¹ • z) = 0 := by
            rw [Set.mem_sdiff, not_and_or, not_not] at hz
            rcases hz with hz | hz
            · refine fderiv_of_notMem_tsupport ℝ ?_
              rwa [φ.tsupport_eq]
            · have hev : φ =ᶠ[𝓝 (R⁻¹ • z)] fun _ => (1 : ℝ) :=
                eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy =>
                  φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
              rw [hev.fderiv_eq]
              simp
          rw [hd, h0]
          simp only [zero_apply, mul_zero, zero_mul, norm_zero]
          refine indicator_nonneg (fun _ _ => ?_) z
          have : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
          positivity
      have hfin : volume (Metric.closedBall (0 : ℂ) (2 * R)) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      refine (neg_le_abs _).trans (le_trans (norm_integral_le_of_norm_le
        ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin))
        (ae_of_all _ hpt)) ?_)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      refine le_of_eq ?_
      field_simp
    calc _ ≤ (D * C) * (2 * Real.pi * 4) * 2 / R + (D * C) * (2 * Real.pi * 4) * 2 / R :=
          add_le_add (hbd 1 (by simp)) (hbd I (by simp))
      _ = _ := by ring
  have hlim : Tendsto (fun n => ∫ z, ψ n z * M z) atTop (𝓝 (∫ z, M z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖M z‖)
      (fun n => (hint n hMc).aestronglyMeasurable) hMi.norm
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_mul, Real.norm_eq_abs (ψ n z), abs_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
      have : ψ n z = 1 := φ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
          inv_mul_le_iff₀ (by positivity), mul_one]
        exact (Nat.le_ceil ‖z‖).trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
      rw [this, one_mul]
  refine le_of_tendsto_of_tendsto' hlim ?_ hstep
  refine tendsto_const_nhds.div_atTop ?_
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

variable (hG : IsMetricOn G univ) {u v : ℂ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
  (huv : ∀ z ≠ 0, u z = v z⁻¹)

include hG hv huv in
/-- The margin against the round density in the two charts. -/
theorem margin_inv {z : ℂ} (hz : z ≠ 0) :
    bochnerMargin G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) / roundDensity z =
      bochnerMargin G k δ z⁻¹ (v z⁻¹) (fderiv ℝ v z⁻¹) (fderiv ℝ (fderiv ℝ v) z⁻¹) /
        roundDensity z⁻¹ := by
  have hw : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hv2 : ContDiff ℝ 2 v := hv.of_le (WithTop.coe_le_coe.2 le_top)
  have h := bochnerMargin_inv (k := k) (δ := δ) hG (mem_univ (v z⁻¹)) hG.symm
    (fun a b => (hv2.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b) hw
    (isJetInverse_of_eq hv2 huv hw)
  have hr := roundDensity_inv_sq hw
  rw [inv_inv] at h hr
  have hn : 0 < normSq (-z⁻¹ ^ 2) := normSq_pos.2 (by simpa using hz)
  rw [huv z hz, h, hr, mul_div_mul_left _ _ hn.ne']

include hG hu hv huv in
/-- The flux is at most a multiple of the square root of the round density. -/
theorem exists_bochnerFlux_le (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ z, ∀ a ∈ ({1, I} : Set ℂ),
      |bochnerFlux G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) a| ≤
        C * √(roundDensity z) := by
  have hp : ∀ y w, 0 ≤ G y w w := fun y w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hG.pos _ (mem_univ y) w hw).le
  set Φ : (ℂ → E) → ℂ → ℝ := fun f z =>
    ((jetEnergy G z (f z) (fderiv ℝ f z) + δ) ^ (k - 1)) ^ 2 *
      jetEnergy G z (f z) (fderiv ℝ f z) *
      ((tensionSq G (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) +
        defectSq G z (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)) / roundDensity z) /
      roundDensity z with hΦ
  have hc : ∀ f : ℂ → E, ContDiff ℝ ∞ f → Continuous (Φ f) := fun f hf => by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hj : ContinuousAt (fun x => (x, f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)) z :=
      (continuous_jet hf).continuousAt
    obtain ⟨hT, hD⟩ := continuousAt_tensionSq_defectSq hG
      (j₀ := (z, f z, fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z)) (mem_univ _)
    have h1 := (continuousAt_jetEnergy hG (mem_univ _)).comp hj
    have h2 := (continuousAt_jetWeight hG (mem_univ _) hδ (k - 1)).comp hj
    have h3 := (hT.add hD).comp (f := fun x => (x, f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)) hj
    have hr := continuous_roundDensity.continuousAt (x := z)
    exact (((h2.pow 2).mul h1).mul (h3.div hr (roundDensity_pos z).ne')).div hr
      (roundDensity_pos z).ne'
  have hv2 : ContDiff ℝ 2 v := hv.of_le (WithTop.coe_le_coe.2 le_top)
  have hinv : ∀ z ≠ 0, Φ u z = Φ v z⁻¹ := fun z hz => by
    have hw : z⁻¹ ≠ 0 := inv_ne_zero hz
    have hH : ∀ a b, fderiv ℝ (fderiv ℝ v) z⁻¹ a b = fderiv ℝ (fderiv ℝ v) z⁻¹ b a := fun a b =>
      (hv2.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
    have hJ := isJetInverse_of_eq hv2 huv hw
    have e1 := jetEnergy_inv (G := G) (x := v z⁻¹) (hG.symm _) hw hJ.first
    have e2 := tensionSq_inv (x := v z⁻¹) hG.symm hH hJ
    have e3 := defectSq_inv (x := v z⁻¹) hG.symm hH hw hJ
    have hr := roundDensity_inv_sq hw
    rw [inv_inv] at e1 e2 e3 hr
    have hn : normSq (-z⁻¹ ^ 2) ≠ 0 := (normSq_pos.2 (by simpa using hz)).ne'
    have hr0 := (roundDensity_pos z⁻¹).ne'
    simp only [hΦ, huv z hz, e1, e2, e3, hr]
    generalize normSq (-z⁻¹ ^ 2) = N at hn ⊢
    generalize roundDensity z⁻¹ = R at hr0 ⊢
    field_simp
  obtain ⟨B, hB, hΦB⟩ := exists_abs_le_of_sphere (hc u hu) (hc v hv) hinv
  refine ⟨√(6 * B), by positivity, fun z a ha => ?_⟩
  have hΦz := (abs_le.1 (hΦB z)).2
  simp only [hΦ] at hΦz
  have hH : ∀ a b, fderiv ℝ (fderiv ℝ u) z a b = fderiv ℝ (fderiv ℝ u) z b a := fun a b =>
    ((hu.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt (by simp)).eq
      a b
  set x := u z
  set P := fderiv ℝ u z with hPdef
  set H := fderiv ℝ (fderiv ℝ u) z
  have hg := gradSq_jetEnergy_le (z := z) (P := P) hG.symm (hp x) hH
  have hd : jetEnergyDeriv G z x P H a ^ 2 ≤ jetGradSq G z x P H := by
    rw [jetGradSq]
    rcases ha with rfl | rfl
    · linarith [sq_nonneg (jetEnergyDeriv G z x P H I)]
    · linarith [sq_nonneg (jetEnergyDeriv G z x P H 1)]
  have hr := roundDensity_pos z
  have hj : jetCurrent G z x P H a ^ 2 ≤
      2 * jetEnergy G z x P * tensionSq G x P H / roundDensity z := by
    have hc := apply_sq_le (hG.symm x) (hp x) (jetTension G x P H) (P a)
    have hPa : G x (P a) (P a) ≤ 2 * roundDensity z * jetEnergy G z x P := by
      rw [show 2 * roundDensity z * jetEnergy G z x P = G x (P 1) (P 1) + G x (P I) (P I) by
        rw [jetEnergy]; field_simp]
      rcases ha with rfl | rfl
      · linarith [hp x (P I)]
      · linarith [hp x (P 1)]
    rw [jetCurrent, div_pow, div_le_iff₀ (by positivity)]
    refine hc.trans ((mul_le_mul_of_nonneg_left hPa (hp x _)).trans_eq ?_)
    rw [tensionSq]
    field_simp
  have he : 0 ≤ jetEnergy G z x P := jetEnergy_nonneg (hp x)
  set e := jetEnergy G z x P
  set T := tensionSq G x P H
  set D := defectSq G z x P H
  set q := (e + δ) ^ (k - 1)
  set b := jetEnergyDeriv G z x P H a
  set c := jetCurrent G z x P H a
  have hD : 0 ≤ D := add_nonneg (hp x _) (hp x _)
  have hbc : (b - c) ^ 2 ≤ 6 * (e * ((T + D) / roundDensity z)) := by
    have h1 : 2 * e * T / roundDensity z ≤ 2 * (e * ((T + D) / roundDensity z)) := by
      rw [show 2 * (e * ((T + D) / roundDensity z)) = (2 * e * T + 2 * e * D) / roundDensity z by
        ring]
      gcongr
      nlinarith
    have h2 : e * (T + D) / roundDensity z = e * ((T + D) / roundDensity z) := by ring
    nlinarith [sq_nonneg (b + c), hd.trans hg]
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  show (q * (b - c)) ^ 2 ≤ _
  rw [mul_pow]
  calc q ^ 2 * (b - c) ^ 2 ≤ q ^ 2 * (6 * (e * ((T + D) / roundDensity z))) :=
        mul_le_mul_of_nonneg_left hbc (sq_nonneg _)
    _ = 6 * (q ^ 2 * e * ((T + D) / roundDensity z) / roundDensity z) * roundDensity z := by
        field_simp
    _ ≤ 6 * B * roundDensity z := by gcongr

include hG hu hv huv in
/-- **The integrated Bochner inequality.** -/
theorem integral_bochnerMargin_nonpos (hk : k ≤ 1) (hδ : 0 < δ) :
    Integrable (fun z => bochnerMargin G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) ∧
      ∫ z, bochnerMargin G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) ≤ 0 := by
  set M := fun z => bochnerMargin G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) with hM
  have hMc : ∀ f : ℂ → E, ContDiff ℝ ∞ f → Continuous fun z =>
      bochnerMargin G k δ z (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) := fun f hf =>
    continuous_iff_continuousAt.2 fun z =>
      (continuousAt_bochnerMargin hG (j₀ := (z, f z, fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z))
          (mem_univ _) hδ).comp
        (f := fun x => (x, f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x))
        (continuous_jet hf).continuousAt
  obtain ⟨B, -, hMB⟩ := exists_abs_le_of_sphere
    ((hMc u hu).div continuous_roundDensity fun z => (roundDensity_pos z).ne')
    ((hMc v hv).div continuous_roundDensity fun z => (roundDensity_pos z).ne')
    fun z hz => margin_inv hG hv huv hz
  have hMi : Integrable M := by
    refine (integrable_roundDensity.const_mul B).mono' (hMc u hu).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have h : |M z / roundDensity z| ≤ B := hMB z
    rw [abs_div, abs_of_pos (roundDensity_pos z), div_le_iff₀ (roundDensity_pos z)] at h
    exact h
  refine ⟨hMi, ?_⟩
  obtain ⟨C, hC, hflux⟩ := exists_bochnerFlux_le hG hu hv huv (k := k) hδ
  set J := fun (a : ℂ) z => bochnerFlux G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) a
  have hJ : ∀ a, ContDiff ℝ 1 (J a) := fun a =>
    contDiffOn_univ.1 (contDiffOn_bochnerFlux hG isOpen_univ hu.contDiffOn (mapsTo_univ _ _) hδ a)
  exact integral_nonpos_of_le_div (hMc u hu) hMi hJ hC hflux fun z =>
    bochnerMargin_le_div_flux hG (mem_univ _) hu.contDiffAt hk hδ

end Riemannian.Width

end
