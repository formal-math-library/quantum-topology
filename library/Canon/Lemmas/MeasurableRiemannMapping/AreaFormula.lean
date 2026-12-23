/-
The area formula for normalised quasiconformal homeomorphisms of the plane.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The area formula for quasiconformal maps

By weak continuity of the Jacobian the area formula passes from smooth normalised maps to their
limits: the image of a set under a normalised quasiconformal map `F` with weak derivatives
`(p, μ p)` has the area `∫ |p|² - |μ p|²`.  So `F` and its inverse preserve null sets, `p` is not
zero almost everywhere, and `F` determines its coefficient almost everywhere.

## Main results

* `MeasurableRiemann.IsNormalisedQC.map_symm_eq_withDensity`: the area formula.
* `MeasurableRiemann.IsNormalisedQC.quasiMeasurePreserving`: null sets are preserved.
* `MeasurableRiemann.IsNormalisedQC.ae_ne_zero`: `∂F` is not zero almost everywhere.
* `MeasurableRiemann.coefficient_ae_eq`: the coefficient is determined by the map.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F : ℂ ≃ₜ ℂ} {μ ν p r : ℂ → ℂ}

/-- A function square integrable on compact sets is locally integrable. -/
theorem locallyIntegrable_of_memLp_compacts {f : ℂ → ℂ}
    (hf : ∀ K : Set ℂ, IsCompact K → MemLp f 2 (volume.restrict K)) :
    LocallyIntegrable f volume :=
  locallyIntegrable_iff.2 fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hf K hK).integrable one_le_two

/-- Weak derivatives are determined almost everywhere. -/
theorem HasWeakWirtinger.ae_eq {f p q p' q' : ℂ → ℂ} (h : HasWeakWirtinger f p q)
    (h' : HasWeakWirtinger f p' q') : p =ᵐ[volume] p' ∧ q =ᵐ[volume] q' := by
  have key : ∀ {a b : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp a 2 (volume.restrict K)) →
      (∀ K : Set ℂ, IsCompact K → MemLp b 2 (volume.restrict K)) →
      (∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ z, a z * φ z = ∫ z, b z * φ z) →
      a =ᵐ[volume] b := fun ha hb hab =>
    ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_of_memLp_compacts ha)
      (locallyIntegrable_of_memLp_compacts hb) fun g hg hgc => by
        simpa [Complex.real_smul, mul_comm] using
          hab (fun z => (g z : ℂ)) (ofRealCLM.contDiff.comp hg) (hgc.comp_left ofReal_zero)
  exact ⟨key h.memLp_left h'.memLp_left fun φ hφ hc =>
      neg_injective ((h.integral_left φ hφ hc).symm.trans (h'.integral_left φ hφ hc)),
    key h.memLp_right h'.memLp_right fun φ hφ hc =>
      neg_injective ((h.integral_right φ hφ hc).symm.trans (h'.integral_right φ hφ hc))⟩

/-- Against a real test function the Jacobian of a solution is the area of the image. -/
theorem integral_mul_jacobian_eq_comp_symm (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    ∫ z, w z * (‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2) = ∫ z, w (F.symm z) := by
  have hloc := locallyIntegrable_of_ae_bound hμm hμb
  choose e he hs hbel using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hloc n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hμb n)
  have hmc := fun n => (contDiff_mollifyCutoff hloc n).continuous
  have hlimF := tendsto_of_coefficients h₀ h₁ hmc (norm_mollifyCutoff_le hμb) hμm hμb
    (ae_tendsto_mollifyCutoff hloc) he hs hbel h0 h1 hp (ae_of_all _ fun z => rfl)
  obtain ⟨p₁, q₁, σ', hσ', hid, hplim, hqlim⟩ :=
    exists_weak_derivatives_of_tendsto h₀ h₁ he fun z => (hlimF z).1
  set a := fun n => e (σ' n)
  have hlim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (F z)) := fun z =>
    (hlimF z).1.comp hσ'.tendsto_atTop
  have hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖a n z‖ ≤ M := fun R => by
    obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
    exact ⟨M, fun n => hM _ (he _)⟩
  obtain ⟨hpe, hqe⟩ := hid.ae_eq hp
  set W : ℂ → ℂ := fun z => (w z : ℂ) with hW
  have hWs : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp hw
  have hWc : HasCompactSupport W := hc.comp_left ofReal_zero
  have hJ := (continuous_re.tendsto _).comp (tendsto_integral_mul_jacobian (a := fun n => ⇑(a n))
    (fun n => (he _).contDiff) hbd hlim F.continuous
    (fun K hK => (exists_forall_setLIntegral_both_le h₀ h₁ hK).imp fun C hC =>
      ⟨hC.1, fun n => hC.2 _ (he _)⟩) hid.memLp_left hid.memLp_right hplim hqlim hWs hWc)
  have e1 : (∫ z, W z * (p₁ z * conj (p₁ z) - q₁ z * conj (q₁ z))).re =
      ∫ z, w z * (‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2) := by
    rw [← ofReal_re (∫ z, w z * _), ← integral_complex_ofReal]
    refine congrArg Complex.re (integral_congr_ae ?_)
    filter_upwards [hpe, hqe] with z hz hz'
    simp only [hW, hz, hz', Complex.mul_conj', ofReal_mul, ofReal_sub, ofReal_pow]
  have e2 : ∀ n, (∫ z, W z * (wirtinger (a n) z * conj (wirtinger (a n) z) -
      wirtingerBar (a n) z * conj (wirtingerBar (a n) z))).re = ∫ z, w ((a n).symm z) := fun n => by
    rw [← ofReal_re (∫ z, w _), ← integral_complex_ofReal]
    refine congrArg Complex.re ?_
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun z _ =>
        ((he (σ' n)).contDiff.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
      (a n).injective.injOn (fun z => ((w ((a n).symm z) : ℝ) : ℂ))
    rw [image_univ, (a n).surjective.range_eq, setIntegral_univ, setIntegral_univ] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = |(fderiv ℝ (a n) z).det| • ((w ((a n).symm (a n z)) : ℝ) : ℂ)
    rw [(a n).symm_apply_apply, abs_of_pos ((he (σ' n)).det_pos h₁ z), det_fderiv,
      Complex.real_smul]
    simp only [normSq_eq_norm_sq, Complex.mul_conj', hW, ofReal_sub, ofReal_pow]
    ring
  rw [e1] at hJ
  refine tendsto_nhds_unique (hJ.congr e2) ?_
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hc
  refine tendsto_integral_of_dominated_convergence
    ((closedBall (0 : ℂ) M).indicator fun _ => B)
    (fun n => (hw.continuous.comp (a n).symm.continuous).aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne))
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z =>
      (hw.continuous.tendsto _).comp ((hlimF z).2.comp hσ'.tendsto_atTop))
  by_cases hz : z ∈ closedBall (0 : ℂ) M
  · rw [indicator_of_mem hz]
    exact hB _
  · rw [indicator_of_notMem hz, norm_le_zero_iff]
    refine image_eq_zero_of_notMem_tsupport fun hmem => hz ?_
    rw [mem_closedBall_zero_iff, ← (a n).apply_symm_apply z]
    exact hM _ (he _) _ (hR _ hmem)

namespace IsNormalisedQC

/-- The Jacobian is nonnegative. -/
theorem jacobian_nonneg (h₁ : k < 1) {z : ℂ} (hz : ‖μ z‖ ≤ k) :
    0 ≤ ‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2 := by
  rw [sub_nonneg, norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hz.trans h₁.le)) 2

/-- **The area formula.** -/
theorem map_symm_eq_withDensity (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) :
    (volume : Measure ℂ).map F.symm =
      volume.withDensity fun z => ENNReal.ofReal (‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2) := by
  set J := fun z => ‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2 with hJdef
  have hJloc : LocallyIntegrable J volume := locallyIntegrable_iff.2 fun K hK =>
    ((hp.memLp_left K hK).integrable_norm_pow two_ne_zero).sub
      ((hp.memLp_right K hK).integrable_norm_pow two_ne_zero)
  have hJ0 : ∀ᵐ z, 0 ≤ J z := hμb.mono fun z hz => jacobian_nonneg h₁ hz
  have hopen : ∀ U : Set ℂ, IsOpen U → Bornology.IsBounded U →
      (volume : Measure ℂ).map F.symm U =
        (volume.withDensity fun z => ENNReal.ofReal (J z)) U := by
    intro U hU hUb
    have hcl : IsCompact (closure U) := hUb.isCompact_closure
    obtain ⟨f, hfU, hf, hfr⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    set g : ℕ → ℂ → ℝ := fun m z => Real.smoothTransition ((m : ℝ) * f z) with hg
    have hg01 : ∀ m z, ‖g m z‖ ≤ 1 := fun m z => by
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hg0 : ∀ m, ∀ z ∉ U, g m z = 0 := fun m z hz => by
      rw [← hfU, notMem_support] at hz
      simp [hg, hz]
    have hgc : ∀ m, HasCompactSupport (g m) := fun m =>
      HasCompactSupport.intro hcl fun z hz => hg0 m z fun h => hz (subset_closure h)
    have hgs : ∀ m, ContDiff ℝ ∞ (g m) := fun m =>
      Real.smoothTransition.contDiff.comp (contDiff_const.mul hf)
    have hlim : ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (U.indicator 1 z)) := fun z => by
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz, Pi.one_apply]
        have hpos : 0 < f z := lt_of_le_of_ne (hfr ⟨z, rfl⟩).1
          (Ne.symm (mem_support.1 (hfU ▸ hz)))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈(f z)⁻¹⌉₊] with m hm
        refine (Real.smoothTransition.one_of_one_le ?_).symm
        rw [← div_le_iff₀ hpos, one_div]
        exact (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
      · simp only [indicator_of_notMem hz, hg0 _ z hz]
        exact tendsto_const_nhds
    have hUi : IntegrableOn J U := (hJloc.integrableOn_isCompact hcl).mono_set subset_closure
    have hA : Tendsto (fun m => ∫ z, g m z * J z) atTop (𝓝 (∫ z in U, J z)) := by
      rw [← integral_indicator hU.measurableSet]
      refine tendsto_integral_of_dominated_convergence (U.indicator fun z => ‖J z‖)
        (fun m => (hgs m).continuous.aestronglyMeasurable.mul hJloc.aestronglyMeasurable)
        ((integrable_indicator_iff hU.measurableSet).2 hUi.norm)
        (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · by_cases hz : z ∈ U
        · rw [indicator_of_mem hz, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg01 m z)
        · simp [indicator_of_notMem hz, hg0 m z hz]
      · convert (hlim z).mul_const (J z) using 2
        by_cases hz : z ∈ U <;> simp [indicator_of_mem, indicator_of_notMem, hz]
    have hVf : volume (F.symm ⁻¹' U) ≠ ⊤ := by
      refine ((measure_mono ?_).trans_lt (hcl.image F.continuous).measure_lt_top).ne
      exact fun z hz => ⟨F.symm z, subset_closure hz, F.apply_symm_apply z⟩
    have hVm : MeasurableSet (F.symm ⁻¹' U) := (hU.preimage F.symm.continuous).measurableSet
    have hB : Tendsto (fun m => ∫ z, g m (F.symm z)) atTop
        (𝓝 (volume.real (F.symm ⁻¹' U))) := by
      rw [← integral_indicator_one hVm]
      refine tendsto_integral_of_dominated_convergence ((F.symm ⁻¹' U).indicator 1)
        (fun m => ((hgs m).continuous.comp F.symm.continuous).aestronglyMeasurable)
        ((integrable_indicator_iff hVm).2 (integrableOn_const hVf))
        (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · by_cases hz : z ∈ F.symm ⁻¹' U
        · rw [indicator_of_mem hz]; exact hg01 m _
        · rw [indicator_of_notMem hz, hg0 m _ hz, norm_zero]
      · by_cases hz : z ∈ F.symm ⁻¹' U
        · simpa [indicator_of_mem hz, indicator_of_mem (show F.symm z ∈ U from hz)] using
            hlim (F.symm z)
        · simpa [indicator_of_notMem hz, indicator_of_notMem (show F.symm z ∉ U from hz)] using
            hlim (F.symm z)
    have he : ∫ z in U, J z = volume.real (F.symm ⁻¹' U) :=
      tendsto_nhds_unique hA (hB.congr fun m =>
        (integral_mul_jacobian_eq_comp_symm h₀ h₁ hμm hμb h0 h1 hp (hgs m) (hgc m)).symm)
    rw [Measure.map_apply F.symm.continuous.measurable hU.measurableSet,
      withDensity_apply _ hU.measurableSet, ← ofReal_integral_eq_lintegral_ofReal hUi
        (ae_restrict_of_ae hJ0), he, measureReal_def, ENNReal.ofReal_toReal hVf]
  refine Measure.ext_of_generateFrom_of_iUnion {U | IsOpen U ∧ Bornology.IsBounded U}
    (fun n : ℕ => ball (0 : ℂ) n) ?_ (fun U hU V hV _ => ⟨hU.1.inter hV.1, hU.2.subset
      inter_subset_left⟩) ?_ (fun n => ⟨isOpen_ball, isBounded_ball⟩) (fun n => ?_)
    fun U hU => hopen U hU.1 hU.2
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun U hU => hU.1.measurableSet)
    rw [BorelSpace.measurable_eq (α := ℂ)]
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    rw [show U = ⋃ n : ℕ, U ∩ ball 0 n by rw [← inter_iUnion, iUnion_ball_nat, inter_univ]]
    exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom _) _ _ fun n =>
      MeasurableSpace.measurableSet_generateFrom
        ⟨IsOpen.inter hU isOpen_ball, isBounded_ball.subset inter_subset_right⟩
  · exact iUnion_ball_nat 0
  · rw [Measure.map_apply F.symm.continuous.measurable measurableSet_ball]
    refine ((measure_mono ?_).trans_lt
      ((isCompact_closedBall (0 : ℂ) n).image F.continuous).measure_lt_top).ne
    exact fun z hz => ⟨F.symm z, ball_subset_closedBall hz, F.apply_symm_apply z⟩

/-- Null sets have null images. -/
theorem quasiMeasurePreserving_symm (h : IsNormalisedQC k F) (h₀ : 0 ≤ k) (h₁ : k < 1) :
    Measure.QuasiMeasurePreserving F.symm volume volume := by
  obtain ⟨μ, p, hμm, hμb, hp⟩ := h.exists_coefficient
  refine ⟨F.symm.continuous.measurable, ?_⟩
  rw [map_symm_eq_withDensity h₀ h₁ hμm hμb h.map_zero h.map_one hp]
  exact withDensity_absolutelyContinuous _ _

/-- Null sets are preserved. -/
theorem quasiMeasurePreserving (h : IsNormalisedQC k F) (h₀ : 0 ≤ k) (h₁ : k < 1) :
    Measure.QuasiMeasurePreserving F volume volume := by
  simpa using (h.symm h₀ h₁).quasiMeasurePreserving_symm h₀ h₁

/-- **`∂F` is not zero almost everywhere.** -/
theorem ae_ne_zero (h₀ : 0 ≤ k) (h₁ : k < 1) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) : ∀ᵐ z, p z ≠ 0 := by
  have hF : IsNormalisedQC k F := ⟨h0, h1, μ, p, hμm, hμb, hp⟩
  set J := fun z => ENNReal.ofReal (‖p z‖ ^ 2 - ‖μ z * p z‖ ^ 2)
  set p' := (locallyIntegrable_of_memLp_compacts hp.memLp_left).aestronglyMeasurable.mk p
  have hpe : p =ᵐ[volume] p' :=
    (locallyIntegrable_of_memLp_compacts hp.memLp_left).aestronglyMeasurable.ae_eq_mk
  have hA : MeasurableSet {z | p' z = 0} :=
    ((locallyIntegrable_of_memLp_compacts hp.memLp_left).aestronglyMeasurable
      |>.stronglyMeasurable_mk.measurable) (measurableSet_singleton 0)
  have h0A : volume (F.symm ⁻¹' {z | p' z = 0}) = 0 := by
    rw [← Measure.map_apply F.symm.continuous.measurable hA,
      map_symm_eq_withDensity h₀ h₁ hμm hμb h0 h1 hp, withDensity_apply _ hA]
    refine (setLIntegral_congr_fun_ae hA (hpe.mono fun z hz hzA => ?_)).trans lintegral_zero
    simp only [mem_ofPred_eq] at hzA
    simp [hz, hzA]
  have hzero : volume {z | p' z = 0} = 0 := by
    have h := (hF.quasiMeasurePreserving h₀ h₁).preimage_null h0A
    rwa [← preimage_comp, F.symm_comp_self, preimage_id] at h
  filter_upwards [hpe, (ae_iff.2 (by simpa using hzero) : ∀ᵐ z, p' z ≠ 0)] with z hz hne
  rwa [hz]

end IsNormalisedQC

/-- **The coefficient is determined by the map.** -/
theorem coefficient_ae_eq (h₀ : 0 ≤ k) (h₁ : k < 1) (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) (hr : HasWeakWirtinger F r fun z => ν z * r z) :
    μ =ᵐ[volume] ν := by
  obtain ⟨hpe, hqe⟩ := hp.ae_eq hr
  filter_upwards [hpe, hqe, IsNormalisedQC.ae_ne_zero h₀ h₁ hμm hμb h0 h1 hp] with z hz hz' hne
  rw [← hz] at hz'
  exact mul_right_cancel₀ hne hz'

end MeasurableRiemann
