/-
The gauge of Coulomb by smooth gauge transformations of smooth configurations.
-/
import Canon.Lemmas.SeibergWitten.Compactness.AlmostMonopoles
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity

/-!
# The smooth gauge of Coulomb

On a closed three-manifold with a frame a smooth one-form has a smooth function with the same
codifferential of the differential, so a smooth configuration is carried by a smooth map to the
circle to a smooth co-closed one with bounded harmonic coordinates.  A bound on the values of the
equations then bounds it in `L²_1`.  The smoothness of the gauge transformation lets it be
compared pointwise with other phases, such as that of the spinor where it does not vanish.

## Main results

* `Manifold.FrameHodge.exists_contMDiff_exactPart`: the exact part of a smooth one-form.
* `SeibergWitten.isGaugeImage_smoothJet`: smooth gauge transformations of smooth configurations.
* `SeibergWitten.exists_contMDiff_gauge_norm_le`: the bound in a smooth gauge.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

namespace Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The exact part of a smooth one-form.**  A smooth function whose differential has the same
codifferential as the form. -/
theorem exists_contMDiff_exactPart (he : IsLocalFrameOn I E ∞ e univ) {a : M → Fin 3 → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x,
      codifferential he (fun i y => frameDeriv e i f y) x =
        codifferential he (fun i y => a y i) x := by
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ :=
    exists_signature_decomposition_smooth he (contMDiff_imQCLM ha)
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imCoords (p y) := imCoords.contMDiff.comp hp
  refine ⟨_, hf, fun x => ?_⟩
  have hcomp : ∀ i y, a y i = frameDeriv e i (fun z => reCoord (p z)) y +
      frameCurl he (fun m z => imCoords (p z) m) i y + imCoord i (q y) := fun i y => by
    have h := congrArg (imCoord i) (hpq y)
    rw [map_add, imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h
    simp only [imCoords_apply]
    exact h.symm
  have h1 := contMDiff_pi_space.1 (contMDiff_frameDeriv_pi he hf)
  have h2 := contMDiff_pi_space.1 (contMDiff_frameCurl_pi he hc)
  have h3 : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun y => imCoord i (q y) := fun i =>
    (imCoord i).contMDiff.comp hq
  have hd : ∀ i, frameDeriv e i (fun y => a y i) x =
      frameDeriv e i (fun y => frameDeriv e i (fun z => reCoord (p z)) y) x +
        frameDeriv e i (fun y => frameCurl he (fun m z => imCoords (p z) m) i y) x +
        frameDeriv e i (fun y => imCoord i (q y)) x := fun i => by
    simp only [hcomp]
    have h12 : ContMDiff I 𝓘(ℝ) ∞ fun y => frameDeriv e i (fun z => reCoord (p z)) y +
        frameCurl he (fun m z => imCoords (p z) m) i y := (h1 i).add (h2 i)
    rw [frameDeriv_fun_add e i (h12.mdifferentiableAt (by simp))
      ((h3 i).mdifferentiableAt (by simp)),
      frameDeriv_fun_add e i ((h1 i).mdifferentiableAt (by simp))
        ((h2 i).mdifferentiableAt (by simp))]
  have hq0 : codifferential he (fun i y => imCoord i (q y)) x = 0 := by
    rw [← reCoord_signature he (hq.mdifferentiableAt (by simp)), hSq, map_zero]
  have hc0 := codifferential_frameCurl he hc x
  simp only [codifferential, neg_eq_zero, neg_inj] at hq0 hc0 ⊢
  simp only [hd]
  simp only [hcomp, Finset.sum_add_distrib, mul_add] at hq0 hc0 ⊢
  linarith

end Manifold.FrameHodge

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The formula of a gauge image with the conjugate in place of the inverse is smooth for every
smooth complex function. -/
theorem contMDiff_conjGaugeImage (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => ((spinorSMul (direction he u x) (conj (g x)) (v x).1,
      fun i => (v x).2 i + 2 * (conj (g x) * frameDeriv e i g x).im) : C₇) := by
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (v x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  have ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (v x).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  have hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => conj (g x) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hg
  refine (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ ?_).prodMk_space
    (contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 ha i).add ?_)
  · exact ((algebraMapCLM ℝ ℍ[ℝ]).contMDiff.comp (Complex.reCLM.contMDiff.comp hc)).sub
      ((Complex.imCLM.contMDiff.comp hc).smul (contMDiff_imQ_direction hu he))
  · exact contMDiff_const.mul (Complex.imCLM.contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hc
        (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hg)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The image of a smooth configuration under a smooth map to the circle is smooth. -/
theorem contMDiff_gaugeImage (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => ((spinorSMul (direction he u x) (g x)⁻¹ (v x).1,
      fun i => (v x).2 i + 2 * ((g x)⁻¹ * frameDeriv e i g x).im) : C₇) := by
  simp only [Complex.inv_eq_conj (hg1 _)]
  exact contMDiff_conjGaugeImage he hu hg hv

/-- **Smooth gauge transformations of smooth configurations.** -/
theorem isGaugeImage_smoothJet {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    {v v' : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) (hv' : ContMDiff I 𝓘(ℝ, C₇) ∞ v')
    (h : ∀ x, v' x = (spinorSMul (direction he u x) (g x)⁻¹ (v x).1,
      fun i => (v x).2 i + 2 * ((g x)⁻¹ * frameDeriv e i g x).im)) :
    IsGaugeImage he u g (smoothJet he hv) (smoothJet he hv') := by
  refine ⟨fun i => frameDeriv e i g,
    fun i => isWeakFrameDeriv_frameDeriv he i (hg.of_le (by simp)), ?_⟩
  filter_upwards [coeFn_smoothJet he hv, coeFn_smoothJet he hv'] with x h1 h2
  rw [h1, h2, h]
  exact ⟨rfl, fun i => rfl⟩

/-- **The bound in a smooth gauge.**  A smooth configuration with bounded value is carried by a
smooth map to the circle to a smooth co-closed one which is bounded in `L²_1`. -/
theorem exists_contMDiff_gauge_norm_le (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    {F : Configuration he → Lp C₇ 2 (frameVolume e)}
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x)) (B : ℝ) :
    ∃ C : ℝ, ∀ (v : M → C₇) (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v), ‖F (smoothJet he hv)‖ ≤ B →
      ∃ (g : M → ℂ) (v' : M → C₇) (hv' : ContMDiff I 𝓘(ℝ, C₇) ∞ v'),
        ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
        (∀ x, v' x = (spinorSMul (direction he u x) (g x)⁻¹ (v x).1,
          fun i => (v x).2 i + 2 * ((g x)⁻¹ * frameDeriv e i g x).im)) ∧
        (∀ᵐ x ∂frameVolume e, ∑ i, ((((smoothJet he hv').1 x).2 i).2 i
          + frameDivergence he i x * ((smoothJet he hv').1 x).1.2 i) = 0) ∧
        ‖smoothJet he hv'‖ ≤ C := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨π, hπ⟩ := exists_harmonicCoordinates hh
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  replace hP : ∀ f : Configuration he, ∀ᵐ x ∂frameVolume e,
      (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2) := fun f => (hP f).mono fun x hx => hx
  obtain ⟨R, hR⟩ := exists_angularCoeffs_norm_add_smul_le hh horth hexp
  obtain ⟨C, hC⟩ := exists_bound_of_coclosed_value hE hu hη
    (fun _ hd hc h0 => eq_zero_of_harmonicCoordinates_eq_zero hexp hπ hd hc h0) hP R B
  refine ⟨C, fun v hv hB => ?_⟩
  have ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (v x).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  obtain ⟨f, hf, hdiv⟩ := exists_contMDiff_exactPart he ha
  set a₁ : M → Fin 3 → ℝ := fun x i => (v x).2 i - frameDeriv e i f x
  have hf' := contMDiff_pi_space.1 (contMDiff_frameDeriv_pi he hf)
  have ha₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a₁ :=
    contMDiff_pi_space.2 fun i => (contMDiff_pi_space.1 ha i).sub (hf' i)
  have hco₁ : ∀ᵐ x ∂frameVolume e, ∑ i, (((smoothJet he ha₁).1 x).2 i i
      + frameDivergence he i x * ((smoothJet he ha₁).1 x).1 i) = 0 := by
    filter_upwards [coeFn_smoothJet he ha₁] with x hx
    rw [hx]
    have hd : ∀ i, frameDeriv e i a₁ x i = frameDeriv e i (fun y => (v y).2 i) x -
        frameDeriv e i (fun y => frameDeriv e i f y) x := fun i => by
      rw [show frameDeriv e i a₁ x i = frameDeriv e i (fun y => a₁ y i) x from
        (frameDeriv_clm_apply e i (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
          (ha₁.mdifferentiableAt (by simp))).symm]
      refine eq_sub_of_add_eq ?_
      rw [← frameDeriv_fun_add e i ((contMDiff_pi_space.1 ha₁ i).mdifferentiableAt (by simp))
        ((hf' i).mdifferentiableAt (by simp))]
      simp only [a₁, sub_add_cancel]
    have hx' := hdiv x
    simp only [codifferential, neg_inj] at hx'
    simp only [hd, a₁, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hx' ⊢
    linarith
  obtain ⟨l, ⟨F₁, hF₁, hF1, hFl⟩, hle⟩ := hR (π (smoothJet he ha₁))
  set t : M → ℝ := fun x => -(f x) / 2
  have ht : ContMDiff I 𝓘(ℝ) ∞ t := (contMDiff_const.mul hf).congr fun x => by
    show -(f x) / 2 = (-1 / 2 : ℝ) * f x
    ring
  have hexp' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (t x * Complex.I) :=
    (show ContDiff ℝ ∞ fun s : ℝ => Complex.exp (s * Complex.I) from
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff ht
  set g : M → ℂ := fun x => Complex.exp (t x * Complex.I) * F₁ x
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hexp' hF₁
  have hg1 : ∀ x, ‖g x‖ = 1 := fun x => by
    rw [norm_mul, norm_expI, hF1, one_mul]
  have hv' := contMDiff_gaugeImage he hu hg hg1 hv
  refine ⟨g, _, hv', hg, hg1, fun x => rfl, ?_⟩
  have hdt : ∀ i x, frameDeriv e i t x = -(frameDeriv e i f x) / 2 := fun i x => by
    have h2 := frameDeriv_clm_apply e i ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (hf.mdifferentiableAt (by simp) (x := x))
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h2
    rw [show t = fun y => -1 / 2 * f y from funext fun y => by simp only [t]; ring, h2]
    ring
  have hform : ∀ x i, ((v x).2 i + 2 * ((g x)⁻¹ * frameDeriv e i g x).im) =
      a₁ x i + 4 * Real.pi * ∑ k, l k * h k x i := fun x i => by
    have hz : Complex.exp (t x * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hw : F₁ x ≠ 0 := fun h0 => by simpa [h0] using hF1 x
    rw [← hFl x i, angularForm_apply_frame, frameDeriv_fun_mul e i
      (hexp'.mdifferentiableAt (by simp)) (hF₁.mdifferentiableAt (by simp)),
      frameDeriv_expI (ht.mdifferentiableAt (by simp)), hdt]
    have key : (g x)⁻¹ * (Complex.exp (t x * Complex.I) * frameDeriv e i F₁ x +
        (-(frameDeriv e i f x) / 2) • (Complex.I * Complex.exp (t x * Complex.I)) * F₁ x) =
        (F₁ x)⁻¹ * frameDeriv e i F₁ x + ((-(frameDeriv e i f x) / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [g, Complex.real_smul]
      field_simp
    rw [key, Complex.add_im, Complex.inv_eq_conj (hF1 x), Complex.mul_I_im, Complex.ofReal_re]
    simp only [a₁]
    field_simp
    ring
  obtain ⟨hπ₂, hco₂⟩ := harmonicCoordinates_add_sum hh horth hπ (4 * Real.pi) l
    (J := smoothJet he ha₁) (K := P (smoothJet he hv')) (by
      filter_upwards [hP (smoothJet he hv'), coeFn_smoothJet he hv', coeFn_smoothJet he ha₁]
        with x e1 e2 e3
      rw [e1, e2, e3]
      exact funext fun i => hform x i)
  have hco : ∀ᵐ x ∂frameVolume e, ∑ i, ((((smoothJet he hv').1 x).2 i).2 i
      + frameDivergence he i x * ((smoothJet he hv').1 x).1.2 i) = 0 :=
    (coclosed_iff hP _).2 (hco₂ hco₁)
  refine ⟨hco, hC _ (F (smoothJet he hv')) (hF _) ?_ hco (by rw [hπ₂]; exact hle)⟩
  have hge : GaugeEquivalent he u (smoothJet he hv) (smoothJet he hv') :=
    ⟨g, isGaugeTransformation_of_smooth he hg hg1, hu,
      isGaugeImage_smoothJet hg hv hv' fun x => rfl⟩
  exact (hge.norm_value_eq hE hF).le.trans hB

end SeibergWitten

end
