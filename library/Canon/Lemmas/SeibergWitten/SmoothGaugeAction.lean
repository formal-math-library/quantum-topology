/-
The gauge action of smooth functions of modulus one, on every manifold with a frame.
-/
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Lemmas.Manifold.FrameComparison.Sobolev

/-!
# The gauge action of smooth gauge transformations

On a Hausdorff, σ-compact three-manifold without boundary with a smooth frame and the spin-c
structure of a nowhere vanishing vector field `u`, the formula of the gauge action,
`SeibergWitten.IsGaugeImage`, is the graph of a group action as far as smooth functions of
modulus one are concerned.  The relation of the action, `SeibergWitten.GaugeCarries`, adds to the
formula that the function is a gauge transformation and that `u` is nowhere zero.

* `SeibergWitten.IsGaugeImage.conj_of_ae_norm_eq_one`: the conjugate of a function of modulus
  one almost everywhere carries the image back.
* `SeibergWitten.IsGaugeTransformation.norm_eq_one_of_continuous`: a continuous gauge
  transformation has modulus one everywhere.

* `SeibergWitten.IsGaugeImage.one`: the constant `1` carries every configuration to itself.
* `SeibergWitten.IsGaugeImage.mul_of_contMDiff`, `SeibergWitten.IsGaugeImage.mul_of_contMDiff'`:
  if a smooth `γ` of modulus one carries `c` to `c'` and any locally integrable `δ` of modulus
  one carries `c'` to `c''`, or the other way round, the product carries `c` to `c''`.
* `SeibergWitten.IsGaugeImage.congr_ae`: the formula only depends on the class of the function.
* `SeibergWitten.IsGaugeImage.stabilizer_of_contMDiff`: the functions of modulus one fixing a
  configuration also fix the configurations from which smooth functions carry to it.
* `SeibergWitten.IsGaugeImage.unique`: a function carries a configuration to at most one
  configuration.
* `SeibergWitten.exists_isGaugeImage_of_contMDiff`: on a compact manifold, a smooth function of
  modulus one carries every configuration of class `L²_1` to a configuration of class `L²_1`.
* `SeibergWitten.IsGaugeTransformation.mul_of_contMDiff`: on a compact manifold the product of a
  smooth function of modulus one and a gauge transformation of class `L²_2` is a gauge
  transformation of class `L²_2`.
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The identity of the gauge action.**  The constant `1` carries every configuration to
itself. -/
theorem IsGaugeImage.one [T2Space M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    IsGaugeImage he u (fun _ => 1) c c := by
  refine ⟨fun _ _ => 0, fun i => ?_, ae_of_all _ fun x => ⟨?_, fun i => ?_⟩⟩
  · refine (isWeakFrameDeriv_frameDeriv he i (contMDiff_const (c := (1 : ℂ)))).congr
      (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    exact frameDeriv_fun_const e i (1 : ℂ) x
  · simp [spinorSMul]
  · simp

/-- The formula of the gauge action only depends on the class of the function modulo equality
almost everywhere. -/
theorem IsGaugeImage.congr_ae {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {γ γ' : M → ℂ} {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') (hγ : γ =ᵐ[frameVolume e] γ') :
    IsGaugeImage he u γ' c c' := by
  obtain ⟨dγ, hd, hae⟩ := h
  refine ⟨dγ, fun i => (hd i).congr hγ (ae_eq_refl _), ?_⟩
  filter_upwards [hae, hγ] with x hx h1
  rw [← h1]
  exact hx

/-- **Inverses in the gauge action.**  For a nowhere vanishing vector field `u`, if the
function `γ`, of modulus one almost everywhere, carries the configuration `c` to `c'`, then its
conjugate, which is `γ⁻¹` almost everywhere, carries `c'` back to `c`. -/
theorem IsGaugeImage.conj_of_ae_norm_eq_one {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0) {γ : M → ℂ}
    (hγ1 : ∀ᵐ x ∂frameVolume e, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') : IsGaugeImage he u (fun x => conj (γ x)) c' c := by
  obtain ⟨dγ, hd, hae⟩ := h
  refine ⟨fun i x => conj (dγ i x), fun i => (hd i).clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ?_⟩
  filter_upwards [hae, hγ1] with x hx hn
  obtain ⟨h1, h2⟩ := hx
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj hn
  have hinv' : (conj (γ x))⁻¹ = γ x := by rw [← hinv, inv_inv]
  have hq1 : ‖(γ x)⁻¹‖ = 1 := by rw [norm_inv, hn, inv_one]
  refine ⟨?_, fun i => ?_⟩
  · have h3 := spinorSMul_inv_cancel (direction_sq_add_sq_add_sq he u (hu x)) hq1 (c.1 x).1.1
    rw [inv_inv] at h3
    rw [h1, hinv', h3]
  · rw [h2 i, hinv, hinv']
    have e1 : (γ x * conj (dγ i x)).im = -(conj (γ x) * dγ i x).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [e1]
    ring

/-- **A continuous gauge transformation has modulus one everywhere**: the volume of a frame is
positive on nonempty open sets, so a continuous function of modulus one almost everywhere is of
modulus one. -/
theorem IsGaugeTransformation.norm_eq_one_of_continuous {he : IsLocalFrameOn I E ∞ e univ}
    {γ : M → ℂ} (h : IsGaugeTransformation he γ) (hγ : Continuous γ) (x : M) : ‖γ x‖ = 1 := by
  have := isOpenPosMeasure_frameVolume he
  have h1 : (fun x => ‖γ x‖) = fun _ => (1 : ℝ) :=
    (hγ.norm.ae_eq_iff_eq (frameVolume e) continuous_const).mp h.2
  exact congrFun h1 x

/-- **Composition in the gauge action: a smooth function first.**  For a nowhere vanishing
vector field `u`, if the smooth function `γ` of modulus one carries the configuration `c` to
`c'` and the locally integrable function `δ`, of modulus one almost everywhere, carries `c'` to
`c''`, then the product `γ δ` carries `c` to `c''`: its weak derivatives are given by the
product rule. -/
theorem IsGaugeImage.mul_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    {γ δ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1)
    (hδ : LocallyIntegrable δ (frameVolume e)) (hδ1 : ∀ᵐ x ∂frameVolume e, ‖δ x‖ = 1)
    {c c' c'' : Configuration he} (h : IsGaugeImage he u γ c c')
    (h' : IsGaugeImage he u δ c' c'') :
    IsGaugeImage he u (fun x => γ x * δ x) c c'' := by
  obtain ⟨dγ, hdγ, haeγ⟩ := h
  obtain ⟨dδ, hdδ, haeδ⟩ := h'
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x := by
    rw [ae_all_iff]
    exact fun i => (hdγ i).ae_eq (isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)))
  refine ⟨fun i x => γ x * dδ i x + frameDeriv e i γ x * δ x,
    fun i => (hdδ i).bilin_left (ContinuousLinearMap.mul ℝ ℂ) hγ hδ, ?_⟩
  filter_upwards [hδ1, haeγ, haeδ, hW] with x hq' ha hb hw
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have hγ0 : γ x ≠ 0 := fun h0 => by
    have h3 := hγ1 x
    rw [h0, norm_zero] at h3
    exact zero_ne_one h3
  have hδ0 : δ x ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hq'
    exact zero_ne_one hq'
  refine ⟨?_, fun i => ?_⟩
  · rw [b1, a1, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu x)), mul_inv]
  · rw [b2 i, a2 i, hw i]
    have e1 : (γ x * δ x)⁻¹ * (γ x * dδ i x + frameDeriv e i γ x * δ x) =
        (γ x)⁻¹ * frameDeriv e i γ x + (δ x)⁻¹ * dδ i x := by
      field_simp
      ring
    rw [e1, Complex.add_im]
    ring

/-- **Composition in the gauge action: a smooth function last.**  For a nowhere vanishing
vector field `u`, if the locally integrable function `δ`, of modulus one almost everywhere,
carries the configuration `c` to `c'` and the smooth function `γ` of modulus one carries `c'`
to `c''`, then the product `γ δ` carries `c` to `c''`. -/
theorem IsGaugeImage.mul_of_contMDiff' [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    {γ δ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1)
    (hδ : LocallyIntegrable δ (frameVolume e)) (hδ1 : ∀ᵐ x ∂frameVolume e, ‖δ x‖ = 1)
    {c c' c'' : Configuration he} (h : IsGaugeImage he u δ c c')
    (h' : IsGaugeImage he u γ c' c'') :
    IsGaugeImage he u (fun x => γ x * δ x) c c'' := by
  obtain ⟨dδ, hdδ, haeδ⟩ := h
  obtain ⟨dγ, hdγ, haeγ⟩ := h'
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = frameDeriv e i γ x := by
    rw [ae_all_iff]
    exact fun i => (hdγ i).ae_eq (isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)))
  refine ⟨fun i x => γ x * dδ i x + frameDeriv e i γ x * δ x,
    fun i => (hdδ i).bilin_left (ContinuousLinearMap.mul ℝ ℂ) hγ hδ, ?_⟩
  filter_upwards [hδ1, haeγ, haeδ, hW] with x hq' ha hb hw
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have hγ0 : γ x ≠ 0 := fun h0 => by
    have h3 := hγ1 x
    rw [h0, norm_zero] at h3
    exact zero_ne_one h3
  have hδ0 : δ x ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hq'
    exact zero_ne_one hq'
  refine ⟨?_, fun i => ?_⟩
  · rw [a1, b1, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu x)), mul_inv,
      mul_comm]
  · rw [a2 i, b2 i, hw i]
    have e1 : (γ x * δ x)⁻¹ * (γ x * dδ i x + frameDeriv e i γ x * δ x) =
        (γ x)⁻¹ * frameDeriv e i γ x + (δ x)⁻¹ * dδ i x := by
      field_simp
      ring
    rw [e1, Complex.add_im]
    ring

/-- **The image of a configuration under a function is unique.**  On a Hausdorff, σ-compact
three-manifold without boundary with a smooth frame, two configurations of class `L²_1` carried
from `c` by the same function `γ` are equal, as elements of `L²_1` with their weak derivatives:
the two weak derivatives of `γ` agree almost everywhere, hence so do the spinors and the
one-forms, and then their weak derivatives. -/
theorem IsGaugeImage.unique [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {γ : M → ℂ}
    {c c' c'' : Configuration he} (h : IsGaugeImage he u γ c c')
    (h' : IsGaugeImage he u γ c c'') : c' = c'' := by
  obtain ⟨dγ, hd, hcar⟩ := h
  obtain ⟨dγ', hd', hcar'⟩ := h'
  have hdd : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = dγ' i x := by
    rw [ae_all_iff]
    exact fun i => (hd i).ae_eq (hd' i)
  have h1 : (fun x => (c'.1 x).1) =ᵐ[frameVolume e] fun x => (c''.1 x).1 := by
    filter_upwards [hcar, hcar', hdd] with x hx hx' hdx
    refine Prod.ext (hx.1.trans hx'.1.symm) (funext fun i => ?_)
    rw [hx.2 i, hx'.2 i, hdx i]
  have h2 : ∀ᵐ x ∂frameVolume e, ∀ j, (c'.1 x).2 j = (c''.1 x).2 j := by
    rw [ae_all_iff]
    exact fun j => (c'.2 j).ae_eq ((c''.2 j).congr h1.symm (ae_eq_refl _))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h1, h2] with x hx1 hx2
  exact Prod.ext hx1 (funext hx2)

/-- **The image of a configuration under a smooth gauge transformation.**  On a compact
Hausdorff three-manifold without boundary with a smooth frame, for a vector field `u` whose
direction is smooth, every smooth function `γ` of modulus one carries every configuration
`c = (ψ, a)` of class `L²_1` to a configuration of class `L²_1`: the class of
`(γ⁻¹ ψ, a + 2 Im (γ⁻¹ dγ))`, with the weak derivatives given by the product rule. -/
theorem exists_isGaugeImage_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) (c : Configuration he) :
    ∃ c' : Configuration he, IsGaugeImage he u γ c c' := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => conj (γ x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  set q : M → ℍ[ℝ] := fun y => ((conj (γ y)).re : ℍ[ℝ]) - (conj (γ y)).im •
    imQ (direction he u y) with hq_def
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := contMDiff_re_sub_im_smul_imQ hdir hz
  have hdq : ∀ i, Continuous (frameDeriv e i q) := fun i =>
    (contMDiff_frameDeriv (hei i) hq).continuous
  -- the one-form `2 Im (γ⁻¹ dγ)`
  set Θ : M → Fin 3 → ℝ := fun x i => 2 * (conj (γ x) * frameDeriv e i γ x).im with hΘ_def
  have hΘ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ Θ := by
    refine contMDiff_pi_space.mpr fun i => ?_
    have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => conj (γ x) * frameDeriv e i γ x :=
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hz (contMDiff_frameDeriv (hei i) hγ)
    exact (((2 : ℝ) • Complex.imCLM : ℂ →L[ℝ] ℝ).contMDiff.comp h1).congr fun x => by
      simp [hΘ_def]
  have hdΘ : ∀ i, Continuous (frameDeriv e i Θ) := fun i =>
    (contMDiff_frameDeriv (hei i) hΘ).continuous
  have hFL : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have hv : MemLp (fun x => (c.1 x).1) 2 (frameVolume e) := hFL.fst
  have hdv : ∀ i, MemLp (fun x => (c.1 x).2 i) 2 (frameVolume e) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ))
      i).comp_memLp' hFL.snd
  have hJ : ∀ i, IsWeakFrameDeriv he i (fun x => (c.1 x).1) (fun x => (c.1 x).2 i) := c.2
  have hloc : LocallyIntegrable (fun x => (c.1 x).1.1) (frameVolume e) :=
    hv.fst.locallyIntegrable one_le_two
  have hcont : ∀ {W : Type} [NormedAddCommGroup W] (f : M → W), Continuous f →
      MemLp f 2 (frameVolume e) := fun f hf =>
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- the product of a square integrable spinor with a continuous field of quaternions
  have hprod : ∀ (f p : M → ℍ[ℝ]), MemLp f 2 (frameVolume e) → Continuous p →
      MemLp (fun x => f x * p x) 2 (frameVolume e) := by
    intro f p hf hp
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
    refine MemLp.of_le_mul (c := C) hf (hf.1.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    calc ‖f x * p x‖ = ‖f x‖ * ‖p x‖ := norm_mul _ _
      _ ≤ ‖f x‖ * C := by
        gcongr
        exact hC x (mem_univ x)
      _ = C * ‖f x‖ := mul_comm _ _
  -- the image, with the derivatives of the product rule
  set F : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) := fun x =>
    (((c.1 x).1.1 * q x, (c.1 x).1.2 + Θ x),
      fun i => (((c.1 x).2 i).1 * q x + (c.1 x).1.1 * frameDeriv e i q x,
        ((c.1 x).2 i).2 + frameDeriv e i Θ x)) with hF_def
  have hw : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) (fun x => (F x).2 i) := by
    intro i
    have h1 := ((hJ i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))).bilin_left
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hq hloc
    have h2 := ((hJ i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).add
      (isWeakFrameDeriv_frameDeriv he i (hΘ.of_le (by simp)))
    exact (h1.prodMk h2).congr (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => rfl)
  have hm0 : MemLp (fun x => (F x).1) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hprod _ q hv.fst hq.continuous, hv.snd.add (hcont Θ hΘ.continuous)⟩
  have hm1 : ∀ i, MemLp (fun x => (F x).2 i) 2 (frameVolume e) := fun i =>
    memLp_prod_iff.mpr ⟨(hprod _ q (hdv i).fst hq.continuous).add
      (hprod _ _ hv.fst (hdq i)), (hdv i).snd.add (hcont _ (hdΘ i))⟩
  have hG : MemLp F 2 (frameVolume e) := memLp_prod_iff.mpr ⟨hm0, memLp_pi_iff.mpr hm1⟩
  refine ⟨sobolevJetOf he F hG hw, fun i => frameDeriv e i γ,
    fun i => isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)), ?_⟩
  filter_upwards [sobolevJetOf_ae he F hG hw] with x hx
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj (hγ1 x)
  rw [hx, hinv]
  exact ⟨rfl, fun i => rfl⟩

/-- **Stabilisers along an orbit.**  For a nowhere vanishing vector field `u`, if the smooth
function `γ` of modulus one carries the configuration `c` to `c'` and the locally integrable
function `δ`, of modulus one almost everywhere, fixes `c'`, then `δ` fixes `c`: the group of
functions of modulus one is commutative, and `δ = γ⁻¹ (γ δ)`. -/
theorem IsGaugeImage.stabilizer_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    {γ δ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1)
    (hδ : LocallyIntegrable δ (frameVolume e)) (hδ1 : ∀ᵐ x ∂frameVolume e, ‖δ x‖ = 1)
    {c c' : Configuration he} (h : IsGaugeImage he u γ c c')
    (h' : IsGaugeImage he u δ c' c') : IsGaugeImage he u δ c c := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => conj (γ x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖conj (γ x)‖ = 1 := fun x => by rw [RCLike.norm_conj, hγ1 x]
  have h1 : IsGaugeImage he u (fun x => γ x * δ x) c c' :=
    h.mul_of_contMDiff hu hγ hγ1 hδ hδ1 h'
  have hδm : AEStronglyMeasurable δ (frameVolume e) := by
    rw [← Measure.restrict_univ (μ := frameVolume e), ← iUnion_compactCovering M,
      aestronglyMeasurable_iUnion_iff]
    exact fun k => (hδ.integrableOn_isCompact (isCompact_compactCovering M k)).1
  have hloc : LocallyIntegrable (fun x => γ x * δ x) (frameVolume e) := by
    refine hδ.mono (hγ.continuous.aestronglyMeasurable.mul hδm) (ae_of_all _ fun x => ?_)
    rw [norm_mul, hγ1 x, one_mul]
  have h2 : IsGaugeImage he u (fun x => conj (γ x) * (γ x * δ x)) c c :=
    h1.mul_of_contMDiff' hu hz hz1 hloc
      (hδ1.mono fun x hx => by rw [norm_mul, hγ1 x, hx, one_mul])
      (h.conj_of_norm_eq_one hu hγ1)
  have h3 : (fun x => conj (γ x) * (γ x * δ x)) = δ := by
    funext x
    rw [← mul_assoc, Complex.conj_mul', hγ1 x]
    simp
  rwa [h3] at h2

/-- **Products in the gauge group.**  On a compact Hausdorff three-manifold without boundary
with a smooth frame, the product of a smooth function of modulus one and a gauge transformation
of class `L²_2` is a gauge transformation of class `L²_2`. -/
theorem IsGaugeTransformation.mul_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {γ δ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (hγ1 : ∀ x, ‖γ x‖ = 1) (hδ : IsGaugeTransformation he δ) :
    IsGaugeTransformation he fun x => γ x * δ x := by
  have hre : ContMDiff I 𝓘(ℝ) ∞ fun x => (γ x).re := Complex.reCLM.contMDiff.comp hγ
  have him : ContMDiff I 𝓘(ℝ) ∞ fun x => (γ x).im := Complex.imCLM.contMDiff.comp hγ
  have h1 := (hδ.1.smul_of_contMDiff hre).add
    ((hδ.1.clm_comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)).smul_of_contMDiff him)
  refine ⟨h1.congr_ae (ae_of_all _ fun x => ?_), ?_⟩
  · simp only [ContinuousLinearMap.mul_apply', Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (γ x)]
    ring
  · filter_upwards [hδ.2] with x hx
    rw [norm_mul, hγ1 x, hx, one_mul]

end SeibergWitten
