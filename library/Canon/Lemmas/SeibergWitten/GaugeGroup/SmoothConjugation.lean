/-
Conjugations of one field and gauge transformations of smooth configurations.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity
import Canon.Lemmas.SeibergWitten.Generic.Regularity

/-!
# Smooth monopoles and their conjugations

On a closed framed three-manifold every monopole of class `L²_1` of a smooth perturbation is
gauge equivalent to a smooth solution of the equations.  Two smooth configurations of one field
are conjugate by a map to the unit quaternions exactly when they are gauge equivalent: such a
map commutes with the direction of the field, so it is a circle valued map in the complex
numbers of the direction.

## Main results

* `SeibergWitten.exists_configuration_of_contMDiff`: smooth configurations are of class `L²_1`.
* `SeibergWitten.exists_smooth_gaugeEquivalent`: monopoles are smooth up to gauge.
* `SeibergWitten.isConjugate_iff_gaugeEquivalent`: conjugation and gauge equivalence.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Quaternion Manifold MeasureTheory Matrix Filter Module

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **Smooth configurations are of class `L²_1`.** -/
theorem exists_configuration_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ) {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) :
    ∃ c : Configuration he,
      ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => ((f x, fun i => frameDeriv e i f x) : C₇ × (Fin 3 → C₇)) :=
    hf.continuous.prodMk (continuous_pi fun i =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous)
  have hF := hc.memLp_of_hasCompactSupport (p := 2) (μ := frameVolume e)
    (HasCompactSupport.of_compactSpace _)
  exact ⟨sobolevJetOf he _ hF fun i => isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp)),
    sobolevJetOf_ae he _ hF _⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [BoundarylessManifold I M] [T2Space M] in
/-- The equations at the jet of a smooth configuration are continuous. -/
theorem continuous_seibergWittenAt_jet
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) :
    Continuous fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) :=
    contMDiff_direction he u hu.1 hu.2
  have hnc := hn.continuous
  have hN : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hnc
  have hdn : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    (contMDiff_frameDeriv (hei i) hn).continuous
  have hdN : ∀ i, Continuous (frameDeriv e i fun y => imQ (direction he u y)) := fun i =>
    (contMDiff_frameDeriv (hei i) (imQCLM.contMDiff.comp hn)).continuous
  have hspin : ∀ i, Continuous (spinCoeff he i) := fun i =>
    (contMDiff_spinCoeff (he := he) i).continuous
  have hsf : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have hfc := hf.continuous
  have hdf : ∀ i, Continuous (frameDeriv e i f) := fun i =>
    (contMDiff_frameDeriv (hei i) hf).continuous
  have hη' : ∀ i j, Continuous fun x => η x ![e i x, e j x] := fun i j => (hη i j).continuous
  have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
  simp only [seibergWittenAt, dirac, spinorDeriv, curvature, quadratic, spinorInner, spinorSMul,
    clifford, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

/-- The weak derivatives of a gauge transformation between smooth configurations. -/
theorem exists_smooth_of_gaugeEquivalent (hE : finrank ℝ E = 3) {f f' : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hf' : ContMDiff I 𝓘(ℝ, C₇) ∞ f') {c c' : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x))
    (hc' : ∀ᵐ x ∂frameVolume e, c'.1 x = (f' x, fun i => frameDeriv e i f' x))
    (h : GaugeEquivalent he u c c') :
    ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
      ∀ x, (f' x).1 = spinorSMul (direction he u x) (conj (γ x)) (f x).1 ∧
        ∀ i, (f' x).2 i = (f x).2 i + 2 * (conj (γ x) * frameDeriv e i γ x).im := by
  obtain ⟨γ, hγ, hu, dγ, hd, hae⟩ := h
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set a : Fin 3 → M → ℝ := fun i x => (1 / 2 : ℝ) * ((f' x).2 i - (f x).2 i) with ha
  have hsnd : ∀ {p : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ p → ∀ i : Fin 3,
      ContMDiff I 𝓘(ℝ) ∞ fun x => (p x).2 i := fun hp i =>
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).contMDiff.comp hp
  have has : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i) := fun i =>
    contMDiff_const.mul ((hsnd hf' i).sub (hsnd hf i))
  obtain ⟨dγ', ddγ', hd', -, hid⟩ := hγ.exists_derivs hE
  have heq : ∀ᵐ x ∂frameVolume e, ∀ i, dγ' i x = Complex.I * (a i x : ℂ) * γ x := by
    filter_upwards [ae_all_iff.2 fun i => (hd' i).1.ae_eq (hd i), hid, hγ.2, hae, hc, hc']
      with x h1 h2 h3 h4 h5 h6 i
    rw [eq_I_mul_im_mul h3 (h2.1 i)]
    have h7 := h4.2 i
    rw [h5, h6, Complex.inv_eq_conj h3, ← h1 i] at h7
    congr 3
    simp only [ha]
    linarith
  obtain ⟨γ₀, hγ₀, hγ₁, hγγ, hdγ₀⟩ := exists_smooth_gauge_representative hγ has fun i =>
    (hd' i).1.congr (ae_eq_refl _) (heq.mono fun x hx => hx i)
  refine ⟨γ₀, hγ₀, hγ₁, fun x => ⟨congrFun
    (g := fun x => spinorSMul (direction he u x) (conj (γ₀ x)) (f x).1)
    ((Continuous.ae_eq_iff_eq (frameVolume e) hf'.continuous.fst ?_).1 ?_) x, fun i => ?_⟩⟩
  · have hn : Continuous fun x => imQ (direction he u x) :=
      continuous_imQ.comp (contMDiff_direction he u hu.1 hu.2).continuous
    have hγc := hγ₀.continuous
    have hfc := hf.continuous
    have hr : Continuous fun x => ((γ₀ x).re : ℍ[ℝ]) :=
      Quaternion.continuous_coe.comp (Complex.continuous_re.comp hγc)
    simp only [spinorSMul_conj_eq_mul_phaseQ, phaseQ]
    fun_prop
  · filter_upwards [hae, hc, hc', hγ.2, hγγ] with x h4 h5 h6 h3 h7
    have h8 := h4.1
    rw [h5, h6, Complex.inv_eq_conj h3, h7] at h8
    exact h8
  · rw [hdγ₀ i x]
    have h9 : conj (γ₀ x) * (Complex.I * (a i x : ℂ) * γ₀ x) = Complex.I * (a i x : ℂ) := by
      rw [mul_left_comm, Complex.conj_mul', hγ₁ x]
      simp
    rw [h9]
    simp [ha]

/-- **Two smooth configurations of one field are conjugate exactly when they are gauge
equivalent.** -/
theorem isConjugate_iff_gaugeEquivalent (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f f' : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hf' : ContMDiff I 𝓘(ℝ, C₇) ∞ f')
    {c c' : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x))
    (hc' : ∀ᵐ x ∂frameVolume e, c'.1 x = (f' x, fun i => frameDeriv e i f' x)) :
    Cylinder.IsConjugate he (u, f) (u, f') ↔ GaugeEquivalent he u c c' := by
  have hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) :=
    contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  refine (Cylinder.isConjugate_self_iff hdir hn).trans ⟨?_, exists_smooth_of_gaugeEquivalent hE
    hf hf' hc hc'⟩
  rintro ⟨γ, hγ, hγ1, hff⟩
  refine ⟨γ, isGaugeTransformation_of_smooth he hγ hγ1, hu, fun i => frameDeriv e i γ,
    fun i => isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)), ?_⟩
  filter_upwards [hc, hc'] with x hx hx'
  rw [hx, hx', Complex.inv_eq_conj (hγ1 x)]
  exact hff x

/-- **Monopoles are smooth up to gauge.**  For a smooth perturbation every monopole is gauge
equivalent to the configuration of a smooth solution of the equations. -/
theorem exists_smooth_gaugeEquivalent (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c) :
    ∃ (f : M → C₇) (c' : Configuration he), ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧
      (∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, c'.1 x = (f x, fun i => frameDeriv e i f x)) ∧
      GaugeEquivalent he u c c' := by
  obtain ⟨P, hP⟩ := SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨c', hcc', hco⟩ := exists_gaugeEquivalent_coclosed hP hE hu c
  have hm := (hcc'.isMonopole_iff hE).1 hc
  obtain ⟨f, hf, hc'f⟩ := exists_contMDiff_ae_eq_of_isMonopole he hu hE hη hm hco
  have := isOpenPosMeasure_frameVolume he
  refine ⟨f, c', hf, fun x => congrFun (((continuous_seibergWittenAt_jet hu hη hf).ae_eq_iff_eq
    (frameVolume e) continuous_const).1 ?_) x, hc'f, hcc'⟩
  filter_upwards [hm, hc'f] with x h1 h2
  rw [← h2, h1]

end SeibergWitten

end
