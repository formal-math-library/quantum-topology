/-
The action of the gauge group of class `L²_2` on configurations of class `L²_1`.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.GaugeGroup.Group
import Canon.Lemmas.SeibergWitten.GaugeGroup.Commutator
import Canon.Lemmas.SeibergWitten.SmoothGaugeAction
import Canon.Lemmas.SeibergWitten.Direction

/-!
# The action of the gauge group

On a closed three-manifold with a frame and the spin-c structure of a smooth vector field without
zeros, the gauge transformations of class `L²_2` act on the configurations of class `L²_1`.  The
weak derivatives of an image are given by the product rule, and gauge equivalence is an
equivalence relation.

## Main results

* `SeibergWitten.IsGaugeTransformation.exists_derivs`: the weak derivatives of a gauge
  transformation and the identities which they satisfy.
* `SeibergWitten.IsGaugeImage.mul`: composition.
* `SeibergWitten.exists_isGaugeImage`: every configuration has an image under every gauge
  transformation.
* `SeibergWitten.IsGaugeImage.exists_ae_jet`: the jet of an image, with the closed one-form
  `γ⁻¹ dγ / i`.
* `SeibergWitten.gaugeEquivalent_refl_of_compactSpace`, `SeibergWitten.GaugeEquivalent.symm`,
  `SeibergWitten.GaugeEquivalent.trans`: gauge equivalence is an equivalence relation.
-/

open Set Quaternion Manifold MeasureTheory Module
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The weak derivatives of a gauge transformation.**  They are of class `L²` and `L⁴`, have
square integrable weak derivatives, which commute up to the structure functions, and are
imaginary multiples of the function. -/
theorem IsGaugeTransformation.exists_derivs (hE : finrank ℝ E = 3) {γ : M → ℂ}
    (h : IsGaugeTransformation he γ) :
    ∃ (dγ : Fin 3 → M → ℂ) (ddγ : Fin 3 → Fin 3 → M → ℂ),
      (∀ i, IsWeakFrameDeriv he i γ (dγ i) ∧ MemLp (dγ i) 2 (frameVolume e) ∧
        MemLp (dγ i) 4 (frameVolume e)) ∧
      (∀ i j, IsWeakFrameDeriv he i (dγ j) (ddγ i j) ∧ MemLp (ddγ i j) 2 (frameVolume e)) ∧
      ∀ᵐ x ∂frameVolume e, (∀ i, (conj (γ x) * dγ i x).re = 0) ∧
        ∀ i j, ddγ i j x - ddγ j i x = ∑ k, structureFunction he i j k x • dγ k x := by
  obtain ⟨hγ0, g, hg⟩ := h.1
  choose hg0 g₂ hg₂ using fun j => (hg j).2
  refine ⟨g, fun i j => g₂ j i, fun i => ⟨(hg i).1, hg0 i,
    memLp_four_of_memFrameL2Sobolev hE (hg i).2⟩, fun i j => hg₂ j i, ?_⟩
  have hre : ∀ i, ∀ᵐ x ∂frameVolume e, (conj (γ x) * g i x).re = 0 := by
    intro i
    have h1 := SobolevEmbedding.isWeakFrameDeriv_bilin he (ContinuousLinearMap.mul ℝ ℂ)
      (f := fun x => conj (γ x)) (g := fun j x => conj (g j x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hγ0)
      (fun j => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hg0 j))
      (fun j => (hg j).1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) hγ0 (hg0 i) (hg i).1
    have h2 : IsWeakFrameDeriv he i (fun _ => (1 : ℂ))
        (fun x => conj (g i x) * γ x + conj (γ x) * g i x) := by
      refine h1.congr ?_ (ae_of_all _ fun x => rfl)
      filter_upwards [h.2] with x hx
      simp [Complex.conj_mul', hx]
    have h3 : IsWeakFrameDeriv he i (fun _ => (1 : ℂ)) (fun _ => (0 : ℂ)) :=
      (isWeakFrameDeriv_frameDeriv he i (contMDiff_const (c := (1 : ℂ)))).congr (ae_eq_refl _)
        (ae_of_all _ fun x => frameDeriv_fun_const e i (1 : ℂ) x)
    filter_upwards [h2.ae_eq h3] with x hx
    have h4 := congrArg Complex.re hx
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h4 ⊢
    linarith
  have hcomm : ∀ i j, ∀ᵐ x ∂frameVolume e,
      g₂ j i x - g₂ i j x = ∑ k, structureFunction he i j k x • g k x := fun i j =>
    weakFrameDeriv_commutator he hγ0 hg0 (fun k => (hg k).1) (g₂ := fun a b => g₂ b a)
      (fun a b => (hg₂ b a).2) (fun a b => (hg₂ b a).1) i j
  filter_upwards [ae_all_iff.2 hre, ae_all_iff.2 fun i => ae_all_iff.2 (hcomm i)] with x h1 h2
  exact ⟨h1, h2⟩

omit [T2Space M] [CompactSpace M] in
/-- A complex number of modulus one with imaginary product `conj z * w` gives `w` as an imaginary
multiple of `z`. -/
theorem eq_I_mul_im_mul {z w : ℂ} (hz : ‖z‖ = 1) (h : (conj z * w).re = 0) :
    w = Complex.I * ((conj z * w).im : ℂ) * z := by
  have h1 : conj z * w = Complex.I * ((conj z * w).im : ℂ) := by
    apply Complex.ext <;> simp [h]
  rw [← h1, mul_comm (conj z) w, mul_assoc, Complex.conj_mul', hz]
  simp

/-- **Composition in the gauge action.**  If the gauge transformation `γ` carries `c` to `c'` and
`δ` carries `c'` to `c''`, then `γ δ` carries `c` to `c''`. -/
theorem IsGaugeImage.mul (hu : ∀ x, u x ≠ 0) {γ δ : M → ℂ} (hγ : IsGaugeTransformation he γ)
    (hδ : IsGaugeTransformation he δ) {c c' c'' : Configuration he}
    (h : IsGaugeImage he u γ c c') (h' : IsGaugeImage he u δ c' c'') :
    IsGaugeImage he u (fun x => γ x * δ x) c c'' := by
  obtain ⟨dγ, hdγ, haeγ⟩ := h
  obtain ⟨dδ, hdδ, haeδ⟩ := h'
  obtain ⟨hγ0, g, hg⟩ := hγ.1
  obtain ⟨hδ0, g', hg'⟩ := hδ.1
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ i x = g i x ∧ dδ i x = g' i x := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hdγ i).ae_eq (hg i).1, (hdδ i).ae_eq (hg' i).1] with x h1 h2
    exact ⟨h1, h2⟩
  refine ⟨fun i x => g i x * δ x + γ x * g' i x, fun i =>
    SobolevEmbedding.isWeakFrameDeriv_bilin he (ContinuousLinearMap.mul ℝ ℂ) hγ0
      (fun j => (hg j).2.1) (fun j => (hg j).1) hδ0 (hg' i).2.1 (hg' i).1, ?_⟩
  filter_upwards [hγ.2, hδ.2, haeγ, haeδ, hW] with x hq hq' ha hb hw
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have hγ0' : γ x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq; exact zero_ne_one hq
  have hδ0' : δ x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq'; exact zero_ne_one hq'
  refine ⟨?_, fun i => ?_⟩
  · rw [b1, a1, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu x)), mul_inv]
  · rw [b2 i, a2 i, (hw i).1, (hw i).2]
    have e1 : (γ x * δ x)⁻¹ * (g i x * δ x + γ x * g' i x) =
        (γ x)⁻¹ * g i x + (δ x)⁻¹ * g' i x := by
      field_simp
    rw [e1, Complex.add_im]
    ring

/-- Gauge equivalence is reflexive. -/
theorem gaugeEquivalent_refl_of_compactSpace
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) : GaugeEquivalent he u c c :=
  ⟨fun _ => 1, isGaugeTransformation_one he, hu, IsGaugeImage.one he u c⟩

omit [T2Space M] [CompactSpace M] in
/-- Gauge equivalence is symmetric. -/
theorem GaugeEquivalent.symm {c c' : Configuration he} (h : GaugeEquivalent he u c c') :
    GaugeEquivalent he u c' c := by
  obtain ⟨γ, hγ, hu, him⟩ := h
  exact ⟨fun x => conj (γ x), hγ.star_mem, hu, him.conj_of_ae_norm_eq_one hu.2 hγ.2⟩

/-- Gauge equivalence is transitive. -/
theorem GaugeEquivalent.trans (hE : finrank ℝ E = 3) {c c' c'' : Configuration he}
    (h : GaugeEquivalent he u c c') (h' : GaugeEquivalent he u c' c'') :
    GaugeEquivalent he u c c'' := by
  obtain ⟨γ, hγ, hu, him⟩ := h
  obtain ⟨δ, hδ, -, him'⟩ := h'
  exact ⟨fun x => γ x * δ x, hγ.mul hE hδ, hu, him.mul hu.2 hγ hδ him'⟩

omit [CompactSpace M] in
/-- The weak derivative of the field of quaternions `Re z - Im z • N` of a complex function with
weak derivatives and a smooth field `N`. -/
theorem isWeakFrameDeriv_re_sub_im_smul {i : Fin 3} {z dz : M → ℂ} {N : M → ℍ[ℝ]}
    (hz : IsWeakFrameDeriv he i z dz) (hzl : MemLp z 2 (frameVolume e))
    (hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N) :
    IsWeakFrameDeriv he i (fun x => ((z x).re : ℍ[ℝ]) - (z x).im • N x)
      (fun x => ((dz x).re : ℍ[ℝ]) - (dz x).im • N x - (z x).im • frameDeriv e i N x) := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  have hone : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  have h1 := hz.clm_comp (Complex.reCLM.smulRight (1 : ℍ[ℝ]))
  have h2 := (hz.clm_comp (-Complex.imCLM)).bilin_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).flip hN
    (((-Complex.imCLM).comp_memLp' hzl).locallyIntegrable one_le_two)
  refine (h1.add h2).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp [hone, sub_eq_add_neg, neg_smul]
  · simp [hone, sub_eq_add_neg, neg_smul, add_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The field `x ↦ imQ (direction u x)` is smooth. -/
theorem contMDiff_imQ_direction
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => imQ (direction he u x)) :=
  contMDiff_imQ (contMDiff_direction he u hu.1 hu.2)

/-- The spinor, one-form and derivatives of the image of a configuration under a gauge
transformation, in terms of the function and its weak derivatives. -/
def gaugeJet (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (γ : M → ℂ)
    (dγ : Fin 3 → M → ℂ) (ddγ : Fin 3 → Fin 3 → M → ℂ) (c : Configuration he) (x : M) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  ((spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1,
      (c.1 x).1.2 + (2 : ℝ) • fun k => (conj (γ x) * dγ k x).im),
    fun j => (spinorSMul (direction he u x) (conj (dγ j x)) (c.1 x).1.1
        + (spinorSMul (direction he u x) (conj (γ x)) ((c.1 x).2 j).1
          - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv e j
              (fun y => imQ (direction he u y)) x)),
      ((c.1 x).2 j).2
        + (2 : ℝ) • fun k => (conj (dγ j x) * dγ k x + conj (γ x) * ddγ j k x).im))

/-- **The weak derivatives of the expression for an image** are those of the product rule, and
the expression is square integrable. -/
theorem gaugeJet_isWeakFrameDeriv (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) {dγ : Fin 3 → M → ℂ}
    {ddγ : Fin 3 → Fin 3 → M → ℂ}
    (hd : ∀ i, IsWeakFrameDeriv he i γ (dγ i) ∧ MemLp (dγ i) 2 (frameVolume e) ∧
      MemLp (dγ i) 4 (frameVolume e))
    (hdd : ∀ i j, IsWeakFrameDeriv he i (dγ j) (ddγ i j) ∧ MemLp (ddγ i j) 2 (frameVolume e))
    (c : Configuration he) :
    (∀ j, IsWeakFrameDeriv he j (fun x => (gaugeJet he u γ dγ ddγ c x).1)
      (fun x => (gaugeJet he u γ dγ ddγ c x).2 j)) ∧
      MemLp (gaugeJet he u γ dγ ddγ c) 2 (frameVolume e) := by
  have hμ := isLocallyFiniteMeasure_frameVolume he
  set N : M → ℍ[ℝ] := fun x => imQ (direction he u x) with hN_def
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N := contMDiff_imQ_direction hu he
  have hdN : ∀ j, Continuous (frameDeriv e j N) := fun j =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hN).continuous
  have hγ0 : MemLp γ 2 (frameVolume e) := hγ.1.memLp
  have hzl : MemLp (fun x => conj (γ x)) 2 (frameVolume e) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hγ0
  have hzd : ∀ j, IsWeakFrameDeriv he j (fun x => conj (γ x)) (fun x => conj (dγ j x)) :=
    fun j => (hd j).1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  -- the field of quaternions of the conjugate
  set q : M → ℍ[ℝ] := fun x => ((conj (γ x)).re : ℍ[ℝ]) - (conj (γ x)).im • N x with hq_def
  set dq : Fin 3 → M → ℍ[ℝ] := fun j x => ((conj (dγ j x)).re : ℍ[ℝ])
    - (conj (dγ j x)).im • N x - (conj (γ x)).im • frameDeriv e j N x with hdq_def
  have hqd : ∀ j, IsWeakFrameDeriv he j q (dq j) := fun j =>
    isWeakFrameDeriv_re_sub_im_smul (hzd j) hzl hN
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn hN.continuous.continuousOn
  have hγb : ∀ᵐ x ∂frameVolume e, ‖conj (γ x)‖ ≤ 1 :=
    hγ.2.mono fun x h => by rw [Complex.norm_conj]; exact h.le
  have hzm : AEStronglyMeasurable (fun x => conj (γ x)) (frameVolume e) := hzl.1
  -- multiplication of a real function and a continuous quaternion function
  have hNp : ∀ (p : ℝ≥0∞) (a : M → ℂ) (b : M → ℍ[ℝ]), Continuous b → MemLp a p (frameVolume e) →
      MemLp (fun x => (a x).im • b x) p (frameVolume e) := by
    intro p a b hb ha
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
    exact memLp_bilin_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).flip hb.aestronglyMeasurable
      (ae_of_all _ fun x => hC x (mem_univ x)) (Complex.imCLM.comp_memLp' ha)
  have hre : ∀ (p : ℝ≥0∞) (a : M → ℂ), MemLp a p (frameVolume e) →
      MemLp (fun x => ((a x).re : ℍ[ℝ])) p (frameVolume e) := fun p a ha => by
    have h := (Complex.reCLM.smulRight (1 : ℍ[ℝ])).comp_memLp' ha
    refine h.ae_eq (ae_of_all _ fun x => ?_)
    simp [← Quaternion.coe_mul_eq_smul]
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hz4 : MemLp (fun x => conj (γ x)) 4 (frameVolume e) :=
    MemLp.of_bound hzm 1 hγb
  have hdz4 : ∀ j, MemLp (fun x => conj (dγ j x)) 4 (frameVolume e) := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hd j).2.2
  have hdz2 : ∀ j, MemLp (fun x => conj (dγ j x)) 2 (frameVolume e) := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hd j).2.1
  have hq4 : MemLp q 4 (frameVolume e) := (hre 4 _ hz4).sub (hNp 4 _ N hN.continuous hz4)
  have hq2 : MemLp q 2 (frameVolume e) := (hre 2 _ hzl).sub (hNp 2 _ N hN.continuous hzl)
  have hdq4 : ∀ j, MemLp (dq j) 4 (frameVolume e) := fun j =>
    ((hre 4 _ (hdz4 j)).sub (hNp 4 _ N hN.continuous (hdz4 j))).sub (hNp 4 _ _ (hdN j) hz4)
  have hdq2 : ∀ j, MemLp (dq j) 2 (frameVolume e) := fun j =>
    ((hre 2 _ (hdz2 j)).sub (hNp 2 _ N hN.continuous (hdz2 j))).sub (hNp 2 _ _ (hdN j) hzl)
  have hqb : ∀ᵐ x ∂frameVolume e, ‖q x‖ ≤ 1 + C₁ := by
    filter_upwards [hγb] with x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Quaternion.norm_coe, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans hx
    · rw [norm_smul, Real.norm_eq_abs]
      calc |(conj (γ x)).im| * ‖N x‖ ≤ 1 * C₁ :=
            mul_le_mul ((Complex.abs_im_le_norm _).trans hx) (hC₁ x (mem_univ x)) (norm_nonneg _)
              zero_le_one
        _ = C₁ := one_mul _
  -- the configuration
  have hc : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have hψd : ∀ j, IsWeakFrameDeriv he j (fun x => (c.1 x).1.1) (fun x => ((c.1 x).2 j).1) :=
    fun j => (c.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have had : ∀ j, IsWeakFrameDeriv he j (fun x => (c.1 x).1.2) (fun x => ((c.1 x).2 j).2) :=
    fun j => (c.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hcd : ∀ j, MemLp (fun x => (c.1 x).2 j) 2 (frameVolume e) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ))
      j).comp_memLp' hc.snd
  obtain ⟨C₄, hC₄⟩ :=
    SobolevEmbedding.exists_eLpNorm_le_sobolev (V := ℍ[ℝ]) hE he (p := 4) (by norm_num)
  have hψ4 : MemLp (fun x => (c.1 x).1.1) 4 (frameVolume e) :=
    (hC₄ _ _ hc.fst.fst (fun j => (hcd j).fst) hψd).1
  -- the spinor
  set mulR : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  have hSd : ∀ j, IsWeakFrameDeriv he j (fun x => (c.1 x).1.1 * q x)
      (fun x => ((c.1 x).2 j).1 * q x + (c.1 x).1.1 * dq j x) := fun j =>
    SobolevEmbedding.isWeakFrameDeriv_bilin he mulR hc.fst.fst (fun k => (hcd k).fst) hψd
      hq2 (hdq2 j) (hqd j)
  have hS0 : MemLp (fun x => (c.1 x).1.1 * q x) 2 (frameVolume e) :=
    memLp_bilin_of_ae_norm_le mulR.flip hq2.1 hqb hc.fst.fst
  have hS1 : ∀ j, MemLp (fun x => ((c.1 x).2 j).1 * q x + (c.1 x).1.1 * dq j x) 2
      (frameVolume e) := fun j =>
    (memLp_bilin_of_ae_norm_le mulR.flip hq2.1 hqb (hcd j).fst).add
      (memLp_two_bilin_of_memLp_four mulR hψ4 (hdq4 j))
  -- the one-form
  set θ : M → Fin 3 → ℝ := fun x k => (conj (γ x) * dγ k x).im
  set dθ : Fin 3 → M → Fin 3 → ℝ := fun j x k =>
    (conj (dγ j x) * dγ k x + conj (γ x) * ddγ j k x).im
  set mulC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hθd : ∀ j, IsWeakFrameDeriv he j θ (dθ j) := by
    intro j w hw hwc
    have h : ∀ k, IsWeakFrameDeriv he j (fun x => θ x k) (fun x => dθ j x k) := fun k =>
      (SobolevEmbedding.isWeakFrameDeriv_bilin he mulC hzl hdz2 hzd (hd k).2.1 (hdd j k).2
        (hdd j k).1).clm_comp Complex.imCLM
    have hi1 : Integrable (fun x => w x • dθ j x) (frameVolume e) :=
      Integrable.of_eval fun k => (h k w hw hwc).1
    have hi2 : Integrable (fun x => (frameDeriv e j w x + frameDivergence he j x * w x) • θ x)
        (frameVolume e) := Integrable.of_eval fun k => (h k w hw hwc).2.1
    refine ⟨hi1, hi2, funext fun k => ?_⟩
    rw [Pi.neg_apply, eval_integral (fun l => hi1.eval l), eval_integral (fun l => hi2.eval l)]
    exact (h k w hw hwc).2.2
  have hθ0 : MemLp θ 2 (frameVolume e) := memLp_pi_iff.mpr fun k =>
    Complex.imCLM.comp_memLp' (memLp_bilin_of_ae_norm_le mulC hzm hγb (hd k).2.1)
  have hθ1 : ∀ j, MemLp (dθ j) 2 (frameVolume e) := fun j => memLp_pi_iff.mpr fun k =>
    Complex.imCLM.comp_memLp' ((memLp_two_bilin_of_memLp_four mulC (hdz4 j) (hd k).2.2).add
      (memLp_bilin_of_ae_norm_le mulC hzm hγb (hdd j k).2))
  -- assembly
  have e0 : (fun x => ((c.1 x).1.1 * q x, (c.1 x).1.2 + (2 : ℝ) • θ x)) =
      fun x => (gaugeJet he u γ dγ ddγ c x).1 := rfl
  have e1 : ∀ j, (fun x => (((c.1 x).2 j).1 * q x + (c.1 x).1.1 * dq j x,
      ((c.1 x).2 j).2 + (2 : ℝ) • dθ j x)) = fun x => (gaugeJet he u γ dγ ddγ c x).2 j := by
    intro j
    funext x
    refine Prod.ext ?_ rfl
    simp only [gaugeJet, spinorSMul, hq_def, hdq_def, hN_def, mul_sub, mul_smul_comm]
    abel
  refine ⟨fun j => ?_, ?_⟩
  · rw [← e0, ← e1 j]
    exact (hSd j).prodMk ((had j).add ((hθd j).const_smul 2))
  · refine memLp_prod_iff.mpr ⟨?_, memLp_pi_iff.mpr fun j => ?_⟩
    · rw [← e0]
      exact memLp_prod_iff.mpr ⟨hS0, hc.fst.snd.add (hθ0.const_smul (2 : ℝ))⟩
    · rw [← e1 j]
      exact memLp_prod_iff.mpr ⟨hS1 j, (hcd j).snd.add ((hθ1 j).const_smul (2 : ℝ))⟩

/-- **Every configuration has an image** under every gauge transformation of class `L²_2`. -/
theorem exists_isGaugeImage (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) (c : Configuration he) :
    ∃ c' : Configuration he, IsGaugeImage he u γ c c' := by
  obtain ⟨dγ, ddγ, hd, hdd, -⟩ := hγ.exists_derivs hE
  obtain ⟨hw, hm⟩ := gaugeJet_isWeakFrameDeriv hE hu hγ hd hdd c
  refine ⟨sobolevJetOf he _ hm hw, dγ, fun i => (hd i).1, ?_⟩
  filter_upwards [sobolevJetOf_ae he _ hm hw, hγ.2] with x hx h1
  rw [hx, Complex.inv_eq_conj h1]
  exact ⟨rfl, fun i => rfl⟩

/-- **The jet of an image.**  If a gauge transformation carries `c` to `c'`, there is a one-form
`θ` with derivatives `dθ`, closed at almost every point, such that the jet of `c'` is given from
that of `c` by the product rule, with `conj dγ = -i θ conj γ`. -/
theorem IsGaugeImage.exists_ae_jet (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : M → ℂ} (hγ : IsGaugeTransformation he γ) {c c' : Configuration he}
    (h : IsGaugeImage he u γ c c') :
    ∃ (θ : M → Fin 3 → ℝ) (dθ : M → Fin 3 → Fin 3 → ℝ),
      ∀ᵐ x ∂frameVolume e,
        (∀ i j, dθ x i j - dθ x j i = ∑ k, structureFunction he i j k x * θ x k) ∧
        c'.1 x = ((spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1,
              (c.1 x).1.2 + (2 : ℝ) • θ x),
            fun j => (spinorSMul (direction he u x) (-Complex.I * θ x j * conj (γ x))
                  (c.1 x).1.1
                + (spinorSMul (direction he u x) (conj (γ x)) ((c.1 x).2 j).1
                  - (conj (γ x)).im • ((c.1 x).1.1 * frameDeriv e j
                      (fun y => imQ (direction he u y)) x)),
              ((c.1 x).2 j).2 + (2 : ℝ) • dθ x j)) := by
  obtain ⟨dγ, ddγ, hd, hdd, hid⟩ := hγ.exists_derivs hE
  obtain ⟨hw, hm⟩ := gaugeJet_isWeakFrameDeriv hE hu hγ hd hdd c
  have him : IsGaugeImage he u γ c (sobolevJetOf he _ hm hw) := by
    refine ⟨dγ, fun i => (hd i).1, ?_⟩
    filter_upwards [sobolevJetOf_ae he _ hm hw, hγ.2] with x hx h1
    rw [hx, Complex.inv_eq_conj h1]
    exact ⟨rfl, fun i => rfl⟩
  obtain rfl := h.unique him
  refine ⟨fun x k => (conj (γ x) * dγ k x).im,
    fun x j k => (conj (dγ j x) * dγ k x + conj (γ x) * ddγ j k x).im, ?_⟩
  filter_upwards [sobolevJetOf_ae he _ hm hw, hγ.2, hid] with x hx h1 hid
  have hflip : ∀ j, conj (dγ j x) =
      -Complex.I * ((conj (γ x) * dγ j x).im : ℂ) * conj (γ x) := fun j => by
    conv_lhs => rw [eq_I_mul_im_mul h1 (hid.1 j)]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hdd0 : ∀ i j, (conj (dγ i x) * dγ j x).im = 0 := fun i j => by
    rw [hflip i]
    have h3 : conj (γ x) * dγ j x = Complex.I * ((conj (γ x) * dγ j x).im : ℂ) := by
      apply Complex.ext <;> simp [hid.1 j]
    rw [mul_assoc, h3]
    simp [Complex.mul_im, Complex.mul_re]
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [Complex.add_im, hdd0, zero_add]
    rw [← Complex.sub_im, ← mul_sub, hid.2 i j, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
  · rw [hx]
    simp only [gaugeJet, ← hflip]

end SeibergWitten
