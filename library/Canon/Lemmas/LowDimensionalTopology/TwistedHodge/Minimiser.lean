/-
The equivariant map of least energy is harmonic.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Equivariant
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Harmonic representatives of cocycles

For a cocycle of a unitary representation of a cocompact group of Moebius transformations there is
an equivariant map whose differential is the sum of a form of type `(1, 0)` with holomorphic and one
of type `(0, 1)` with antiholomorphic coefficient.  It is the limit of a sequence of equivariant
maps of energies tending to the least: the differentials converge in square mean, their limit is
orthogonal to the differentials of test functions and closed, so that Weyl's lemma applies, and the
constants are recovered by the mean value inequality, the range of the coboundary being closed.

## Main results

* `LowDimensionalTopology.TwistedHodge.exists_harmonic_equivariant`: the harmonic equivariant map.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {c : Γ → V}

variable (R) in
/-- A competitor: a map of class `C¹` that is equivariant for the cocycle. -/
def IsCompetitor (ι : Γ →* SL(2, ℝ)) (c : Γ → V) (P : ℂ → V) : Prop :=
  IsAffineEquivariant ι R c P ∧ ContDiffOn ℝ 1 P upperHalfPlaneSet

/-- The energy of a map over the cut-off. -/
def energy (χ : ℂ → ℝ) (P : ℂ → V) : ℝ :=
  ∫ z, χ z * (‖dz P z‖ ^ 2 + ‖dzbar P z‖ ^ 2)

/-- The energy is not negative. -/
theorem energy_nonneg {χ : ℂ → ℝ} (hχ0 : ∀ z, 0 ≤ χ z) (P : ℂ → V) : 0 ≤ energy χ P :=
  integral_nonneg fun z => mul_nonneg (hχ0 z) (by positivity)

/-- Equivariant maps form an affine space. -/
theorem IsCompetitor.add_smul {P u : ℂ → V} (hP : IsCompetitor R ι c P) {c' : Γ → V}
    (hu : IsCompetitor R ι c' u) (s : ℂ) :
    IsCompetitor R ι (c + s • c') (fun z => P z + s • u z) :=
  ⟨fun γ z hz => by
    simp only [hP.1 γ z hz, hu.1 γ z hz, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add]
    abel,
    hP.2.add (hu.2.const_smul s)⟩

/-- The differential of a combination. -/
theorem dz_add_smul {P u : ℂ → V} (hP : ContDiffOn ℝ 1 P upperHalfPlaneSet)
    (hu : ContDiffOn ℝ 1 u upperHalfPlaneSet) (s : ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (fun w => P w + s • u w) z = dz P z + s • dz u z ∧
      dzbar (fun w => P w + s • u w) z = dzbar P z + s • dzbar u z := by
  have hd : ∀ {G : ℂ → V}, ContDiffOn ℝ 1 G upperHalfPlaneSet → DifferentiableAt ℝ G z := fun hG =>
    (hG.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h := dz_add (g := fun w => s • u w) (hd hP) ((hd hu).const_smul s)
  have h' := dz_const_smul s (hd hu)
  exact ⟨h.1.trans (by rw [h'.1]), h.2.trans (by rw [h'.2])⟩

/-- **The energy of a combination.** -/
theorem energy_add_smul {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ upperHalfPlaneSet) {P u : ℂ → V} (hP : ContDiffOn ℝ 1 P upperHalfPlaneSet)
    (hu : ContDiffOn ℝ 1 u upperHalfPlaneSet) (s : ℂ) :
    energy χ (fun w => P w + s • u w) =
      energy χ P + 2 * (s * ∫ z, χ z • formPairing P u z).re + ‖s‖ ^ 2 * energy χ u := by
  have hint : ∀ {G G' : ℂ → V}, ContDiffOn ℝ 1 G upperHalfPlaneSet →
      ContDiffOn ℝ 1 G' upperHalfPlaneSet →
      Integrable fun z => χ z • formPairing G G' z := fun hG hG' =>
    integrable_formPairing hχ hχc hχU hG hG'
  have hnorm : ∀ G : ℂ → V, (fun z => ((χ z * (‖dz G z‖ ^ 2 + ‖dzbar G z‖ ^ 2) : ℝ) : ℂ)) =
      fun z => χ z • formPairing G G z := fun G => funext fun z => by
    rw [formPairing_self, Complex.real_smul, Complex.ofReal_mul]
  have hE : ∀ {G : ℂ → V}, ContDiffOn ℝ 1 G upperHalfPlaneSet →
      Integrable fun z => χ z * (‖dz G z‖ ^ 2 + ‖dzbar G z‖ ^ 2) := fun {G} hG => by
    have h := (hint hG hG).re
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [← congrFun (hnorm G) z, RCLike.re_to_complex, Complex.ofReal_re]
  have hre : (s * ∫ z, χ z • formPairing P u z).re =
      ∫ z, (s * χ z • formPairing P u z).re := by
    rw [← integral_const_mul]
    exact (integral_re ((hint hP hu).const_mul s)).symm
  rw [hre, energy, energy, energy, ← integral_const_mul, ← integral_const_mul (‖s‖ ^ 2),
    ← integral_add (hE hP) (by
      simpa only [RCLike.re_to_complex] using ((hint hP hu).const_mul s).re.const_mul 2),
    ← integral_add ?_ ((hE hu).const_mul _)]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · obtain ⟨e1, e2⟩ := dz_add_smul hP hu s hz
      simp only [e1, e2, formPairing, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
        RCLike.re_to_complex, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)]
  · exact (hE hP).add (by
      simpa only [RCLike.re_to_complex] using ((hint hP hu).const_mul s).re.const_mul 2)

/-- A competitor exists. -/
theorem IsProperCocompact.exists_competitor (h : IsProperCocompact ι)
    (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) : ∃ P, IsCompetitor R ι c P := by
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := h.exists_cutoff
  set Φ : Γ → ℂ → V := fun γ w => (χ w : ℂ) • c γ⁻¹ with hΦ
  have hs : ∀ γ, tsupport (Φ γ) ⊆ tsupport χ := fun γ =>
    closure_mono fun w (hw : (χ w : ℂ) • c γ⁻¹ ≠ 0) (hn : χ w = 0) => hw (by
      rw [hn, Complex.ofReal_zero, zero_smul])
  refine ⟨periodize ι Φ, fun δ z hz => ?_, h.contDiffOn_periodize hχc.isCompact hχU (by norm_num)
    (fun γ => ((Complex.ofRealCLM.contDiff.comp (hχ.of_le (by norm_num))).smul contDiff_const))
    hs⟩
  obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := V) hχc.isCompact hχU hz
  have hsupp : ∀ f : Γ → V,
      Function.support (fun γ => (χ (moebius (ι γ) z) : ℂ) • f γ) ⊆ S := fun f γ hγ =>
    hS γ (subset_tsupport _ fun hn => hγ (by simp [hn]))
  have h1 := hχ1 z hz
  rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
    hS γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at h1
  rw [periodize_moebius _ _ hz]
  simp only [periodize, hΦ]
  rw [finsum_eq_sum_of_support_subset _ (hsupp fun γ => c (γ * δ⁻¹)⁻¹),
    finsum_eq_sum_of_support_subset _ (hsupp fun γ => c γ⁻¹), map_sum]
  simp only [mul_inv_rev, inv_inv, hc δ, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h1,
    one_smul, map_smul]

/-- **Almost least energy**: the differential is almost orthogonal to those of test functions. -/
theorem norm_pairing_le {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ upperHalfPlaneSet) (hχ0 : ∀ z, 0 ≤ χ z) {P u : ℂ → V}
    (hP : IsCompetitor R ι c P) (hu : IsCompetitor R ι 0 u) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ P', IsCompetitor R ι c P' → energy χ P ≤ energy χ P' + δ) :
    ‖∫ z, χ z • formPairing P u z‖ ≤ Real.sqrt δ * (1 + energy χ u) := by
  set B := ∫ z, χ z • formPairing P u z with hB
  set e : ℂ := if B = 0 then 0 else -(conj B / ‖B‖) with he
  set s : ℂ := (Real.sqrt δ : ℂ) * e with hs
  have hu' : IsCompetitor R ι c (fun w => P w + s • u w) := by
    simpa using hP.add_smul hu s
  have h := hmin _ hu'
  rw [energy_add_smul hχ hχc hχU hP.2 hu.2] at h
  have hse : (s * B).re = -(Real.sqrt δ * ‖B‖) ∧ ‖s‖ ≤ Real.sqrt δ := by
    by_cases hB0 : B = 0
    · simp [hs, he, hB0, Real.sqrt_nonneg]
    · have hn : ‖B‖ ≠ 0 := norm_ne_zero_iff.2 hB0
      have e1 : s * B = ((-(Real.sqrt δ * ‖B‖) : ℝ) : ℂ) := by
        rw [hs, he, if_neg hB0]
        push_cast
        have hn' : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
        field_simp
        rw [mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
        push_cast
        field_simp
      refine ⟨by rw [e1, Complex.ofReal_re], ?_⟩
      rw [hs, he, if_neg hB0, norm_mul, norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ), norm_norm, div_self hn,
        mul_one]
  rw [hse.1] at h
  have h2 : ‖s‖ ^ 2 * energy χ u ≤ δ * energy χ u := by
    refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg hχ0 u)
    calc ‖s‖ ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hse.2 2
      _ = δ := Real.sq_sqrt hδ.le
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  refine le_of_mul_le_mul_left ?_ hsq
  nlinarith [Real.sq_sqrt hδ.le, energy_nonneg hχ0 u, norm_nonneg B, hsq]

/-- **Almost least energies are close.** -/
theorem energy_sub_le {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ upperHalfPlaneSet) {P P' : ℂ → V}
    (hP : IsCompetitor R ι c P) (hP' : IsCompetitor R ι c P') {δ δ' : ℝ}
    (hmin : ∀ Q, IsCompetitor R ι c Q → energy χ P ≤ energy χ Q + δ)
    (hmin' : ∀ Q, IsCompetitor R ι c Q → energy χ P' ≤ energy χ Q + δ') :
    energy χ (fun w => P' w + (-1 : ℂ) • P w) ≤ 2 * δ + 2 * δ' := by
  set u : ℂ → V := fun w => P' w + (-1 : ℂ) • P w with hu
  have hu' : IsCompetitor R ι 0 u := by
    have h := hP'.add_smul hP (-1)
    rw [show c + (-1 : ℂ) • c = 0 by simp] at h
    exact h
  have hmid : IsCompetitor R ι c (fun w => P w + (2⁻¹ : ℂ) • u w) := by
    simpa using hP.add_smul hu' 2⁻¹
  have e2 : P' = fun w => P w + (1 : ℂ) • u w := funext fun w => by simp [hu]
  have h1 := hmin _ hmid
  have h2 := hmin' _ hmid
  rw [e2, energy_add_smul hχ hχc hχU hP.2 hu'.2] at h2
  rw [energy_add_smul hχ hχc hχU hP.2 hu'.2] at h1 h2
  simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.normSq_ofNat, norm_inv, Complex.norm_ofNat, one_mul, norm_one] at h1 h2
  nlinarith

section Limit

/-- Sequences converging in square mean for the weight converge against functions with compact
support. -/
theorem tendsto_integral_smul_of_eLpNorm {ν : Measure ℂ}
    (hν : ∀ L, IsCompact L → L ⊆ upperHalfPlaneSet →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ volume.restrict L ≤ C • ν)
    {F : ℕ → ℂ → V} {G : ℂ → V} (hF : ∀ m, ContinuousOn (F m) upperHalfPlaneSet)
    (hG : AEStronglyMeasurable G ν) (hlim : Tendsto (fun m => eLpNorm (F m - G) 2 ν) atTop (𝓝 0))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    IntegrableOn G L ∧ Tendsto (fun m => ∫⁻ z in L, ‖F m z - G z‖ₑ) atTop (𝓝 0) ∧
      ∀ f : ℂ → ℂ, Continuous f → tsupport f ⊆ L →
        Tendsto (fun m => ∫ z, f z • F m z) atTop (𝓝 (∫ z, f z • G z)) := by
  obtain ⟨C, hC, hle⟩ := hν L hL hLU
  have : IsFiniteMeasure (volume.restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hL.measure_lt_top⟩
  have hGL : AEStronglyMeasurable G (volume.restrict L) :=
    (hG.smul_measure C).mono_measure hle
  have hFL : ∀ m, AEStronglyMeasurable (F m) (volume.restrict L) := fun m =>
    ((hF m).mono hLU).aestronglyMeasurable hL.measurableSet
  have hb : ∀ m, ∫⁻ z in L, ‖F m z - G z‖ₑ ≤
      C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (F m - G) 2 ν *
        (volume.restrict L) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := fun m => by
    calc ∫⁻ z in L, ‖F m z - G z‖ₑ = eLpNorm (F m - G) 1 (volume.restrict L) :=
          eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ _ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two ((hFL m).sub hGL)
      _ ≤ _ := by
          gcongr
          exact (eLpNorm_mono_measure _ hle).trans (eLpNorm_smul_measure_le C _ 2 ν)
  have hK : C ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ ∧ (volume.restrict L) univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ⟨ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)⟩
  have htend : Tendsto (fun m => ∫⁻ z in L, ‖F m z - G z‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun m => zero_le) hb
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hlim (Or.inr hK.1))
      (Or.inr hK.2)
  have hGint : IntegrableOn G L := by
    obtain ⟨m, hm⟩ := (htend.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 from
      zero_lt_one))).exists
    have hd : IntegrableOn (fun z => F m z - G z) L :=
      ⟨(hFL m).sub hGL, hm.trans ENNReal.one_lt_top⟩
    have := (((hF m).mono hLU).integrableOn_compact hL).sub hd
    exact this.congr (Eventually.of_forall fun z => by simp)
  refine ⟨hGint, htend, fun f hf hfL => ?_⟩
  obtain ⟨b, hb'⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
  have e : ∀ H : ℂ → V, ∫ z in L, f z • H z = ∫ z, f z • H z := fun H =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hfL hm), zero_smul]
  simp only [← e]
  refine tendsto_integral_of_L1 _ (hf.aestronglyMeasurable.smul hGL)
    (Eventually.of_forall fun m =>
      (hf.continuousOn.smul ((hF m).mono hLU)).integrableOn_compact hL) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun m => ENNReal.ofReal b * ∫⁻ z in L, ‖F m z - G z‖ₑ) ?_ (fun m => zero_le) fun m => ?_
  · simpa using ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)
  · simp only [Pi.smul_apply']
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hL.measurableSet (Eventually.of_forall fun z hz => ?_)
    rw [← smul_sub, enorm_smul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb' z hz)

variable [FiniteDimensional ℂ V]

/-- **Weyl's lemma for the limit form.**  A pair orthogonal to the differentials of test
functions and closed agrees almost everywhere with a harmonic differential. -/
theorem exists_harmonic_primitive {A B : ℂ → V}
    (hA : LocallyIntegrableOn A upperHalfPlaneSet) (hB : LocallyIntegrableOn B upperHalfPlaneSet)
    (h : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ upperHalfPlaneSet →
      ∀ v : V,
      (∫ z, inner ℂ v (A z) * wirtingerBar ψ z) = 0 ∧
        (∫ z, inner ℂ (B z) v * wirtingerBar ψ z) = 0) :
    ∃ P : ℂ → V, ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧ DifferentiableOn ℂ (dz P) upperHalfPlaneSet ∧
      (∀ v, DifferentiableOn ℂ (fun z => inner ℂ (dzbar P z) v) upperHalfPlaneSet) ∧
      A =ᵐ[volume.restrict upperHalfPlaneSet] dz P ∧
        B =ᵐ[volume.restrict upperHalfPlaneSet] dzbar P := by
  set b := stdOrthonormalBasis ℂ V
  have hli : ∀ {H : ℂ → V} (T : V →L[ℝ] ℂ), LocallyIntegrableOn H upperHalfPlaneSet →
      LocallyIntegrableOn (fun z => T (H z)) upperHalfPlaneSet := fun T hH x hx =>
    let ⟨W, hW, hi⟩ := hH x hx
    ⟨W, hW, T.integrable_comp hi⟩
  have hkA : ∀ i, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k upperHalfPlaneSet ∧
      (fun z => inner ℂ (b i) (A z)) =ᵐ[volume.restrict upperHalfPlaneSet] k := fun i =>
    exists_differentiableOn_ae_eq isOpen_upperHalfPlaneSet
      (hli ((innerSL ℂ (b i)).restrictScalars ℝ) hA) fun ψ h1 h2 h3 => (h ψ h1 h2 h3 (b i)).1
  have hkB : ∀ i, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k upperHalfPlaneSet ∧
      (fun z => inner ℂ (B z) (b i)) =ᵐ[volume.restrict upperHalfPlaneSet] k := fun i =>
    exists_differentiableOn_ae_eq isOpen_upperHalfPlaneSet
      (by
        simpa [Function.comp_def, inner_conj_symm] using
          hli ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((innerSL ℂ (b i)).restrictScalars ℝ)) hB)
      fun ψ h1 h2 h3 => (h ψ h1 h2 h3 (b i)).2
  choose k hk hkae using hkA
  choose l hl hlae using hkB
  have hprim : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet →
      ∃ F : ℂ → ℂ, ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z := fun f hf => by
    obtain ⟨F, hF⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hf
    exact ⟨F, fun z hz => (hF z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)⟩
  choose K hK using fun i => hprim (k i) (hk i)
  choose M hM using fun i => hprim (l i) (hl i)
  set P : ℂ → V := fun z => ∑ i, (K i z + conj (M i z)) • b i with hP
  have hsm : ∀ {F f : ℂ → ℂ}, (∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z) →
      ContDiffOn ℝ ∞ F upperHalfPlaneSet := fun hF =>
    ((DifferentiableOn.analyticOnNhd (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet).contDiffOn isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ
  have hPd : ContDiffOn ℝ ∞ P upperHalfPlaneSet := ContDiffOn.sum fun i _ =>
    ((hsm (hK i)).add (Complex.conjCLE.contDiff.comp_contDiffOn (hsm (hM i)))).smul contDiffOn_const
  have hval : ∀ z ∈ upperHalfPlaneSet,
      dz P z = ∑ i, k i z • b i ∧ dzbar P z = ∑ i, conj (l i z) • b i := by
    intro z hz
    have hd : ∀ i, HasFDerivAt (fun w => (K i w + conj (M i w)) • b i)
        (((ContinuousLinearMap.toSpanSingleton ℂ (k i z)).restrictScalars ℝ +
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ (l i z)).restrictScalars ℝ)).smulRight (b i))
        z := fun i =>
      (((hK i z hz).hasFDerivAt.restrictScalars ℝ).add
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
          ((hM i z hz).hasFDerivAt.restrictScalars ℝ))).smul_const (b i)
    refine dz_eq_of_hasFDerivAt (HasFDerivAt.fun_sum fun i _ => hd i) fun v => ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      _root_.add_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul, add_smul,
      mul_smul, Finset.smul_sum, Finset.sum_add_distrib]
  refine ⟨P, hPd, ?_, fun v => ?_, ?_, ?_⟩
  · refine DifferentiableOn.congr (DifferentiableOn.fun_sum fun i _ =>
      (hk i).smul_const (b i)) fun z hz => (hval z hz).1
  · refine DifferentiableOn.congr (f := fun z => ∑ i, l i z * inner ℂ (b i) v)
      (DifferentiableOn.fun_sum fun i _ => (hl i).mul_const (inner ℂ (b i) v)) fun z hz => ?_
    rw [(hval z hz).2, sum_inner]
    simp [inner_smul_left]
  · filter_upwards [ae_all_iff.2 hkae, ae_restrict_mem isOpen_upperHalfPlaneSet.measurableSet]
      with z hz hzU
    rw [(hval z hzU).1]
    simp only [← hz]
    exact (b.sum_repr' (A z)).symm
  · filter_upwards [ae_all_iff.2 hlae, ae_restrict_mem isOpen_upperHalfPlaneSet.measurableSet]
      with z hz hzU
    rw [(hval z hzU).2]
    simp only [← hz, inner_conj_symm]
    exact (b.sum_repr' (B z)).symm

end Limit

end LowDimensionalTopology.TwistedHodge
