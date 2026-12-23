/-
Cutting jets off and carrying them along an identification of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Manifold.SobolevJets
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Cut-off jets along an identification

Let `j` identify open sets of two framed manifolds `N` and `M`, and let `χ` be a smooth function
on `N` with support in the source, of absolute value at most `1` and with derivatives along the
frame at most `δ`.  If `(f, g)` is a jet of class `L²_1` on `M`, then
`(χ (f ∘ j), χ (g ∘ j) + dχ (f ∘ j))`, zero outside the source, is one on `N`, of norm at most
`(1 + δ)` times that of `(f, g)`.

## Main results

* `Manifold.IsFrameIdentification.integral_indicator_comp`: integrals agree.
* `Manifold.IsFrameIdentification.isWeakFrameDeriv_cut`: weak derivatives of a cut off function.
* `Manifold.IsFrameIdentification.exists_cutJets`: cutting off as a bounded map of jets.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold.IsFrameIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {e' : ι → (x : N) → TangentSpace I x} {j : OpenPartialHomeomorph N M}
  {W : Type*} [NormedAddCommGroup W]

/-- A square integrable function carried to the source and extended by zero is square integrable,
of no greater norm. -/
theorem memLp_indicator_comp (hj : IsFrameIdentification e' e j) {p : ℝ≥0∞} {F : M → W}
    (hF : MemLp F p (frameVolume e)) :
    MemLp (j.source.indicator (F ∘ j)) p (frameVolume e') ∧
      eLpNorm (j.source.indicator (F ∘ j)) p (frameVolume e') ≤
        eLpNorm F p (frameVolume e) := by
  have hr : MemLp F p (((frameVolume e').restrict j.source).map j) := by
    rw [hj.map_restrict]
    exact hF.restrict _
  refine ⟨(memLp_indicator_iff_restrict j.open_source.measurableSet).2
    (hr.comp_of_map (hj.aemeasurable _)), ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict j.open_source.measurableSet,
    ← eLpNorm_map_measure hr.1 (hj.aemeasurable _), hj.map_restrict]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

/-- **Integrals agree**: a function carried to the source and extended by zero has the integral
of the function over the target. -/
theorem integral_indicator_comp [NormedSpace ℝ W] (hj : IsFrameIdentification e' e j) {F : M → W}
    (hF : Integrable F (frameVolume e)) :
    Integrable (j.source.indicator (F ∘ j)) (frameVolume e') ∧
      ∫ x, j.source.indicator (F ∘ j) x ∂frameVolume e' =
        ∫ y in j.target, F y ∂frameVolume e := by
  refine ⟨memLp_one_iff_integrable.1
    (hj.memLp_indicator_comp (memLp_one_iff_integrable.2 hF)).1, ?_⟩
  have hr : AEStronglyMeasurable F (((frameVolume e').restrict j.source).map j) := by
    rw [hj.map_restrict]
    exact hF.1.restrict
  rw [integral_indicator j.open_source.measurableSet, ← hj.map_restrict,
    integral_map (hj.aemeasurable _) hr]
  rfl

omit [NormedAddCommGroup W] in
/-- Functions equal almost everywhere stay so when carried to the source. -/
theorem ae_eq_comp (hj : IsFrameIdentification e' e j) {F G : M → W}
    (h : F =ᵐ[frameVolume e] G) :
    ∀ᵐ x ∂frameVolume e', x ∈ j.source → F (j x) = G (j x) := by
  have h' : ∀ᵐ y ∂((frameVolume e').restrict j.source).map j, F y = G y := by
    rw [hj.map_restrict]
    exact ae_restrict_of_ae h
  exact (ae_restrict_iff' j.open_source.measurableSet).1
    (ae_of_ae_map (hj.aemeasurable _) h')

variable [BoundarylessManifold I M] [T2Space M] [T2Space N]
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [SigmaCompactSpace N] [Fintype ι] [BoundarylessManifold I M]
  [T2Space N] in
/-- A function on `N` with compact support in the source, carried to `M` and extended by zero. -/
private theorem exists_extension (hj : IsFrameIdentification e' e j) {v : N → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v) (hsub : tsupport v ⊆ j.source) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ j.target ∧
      ∀ x ∈ j.source, u (j x) = v x := by
  refine ⟨j.target.indicator (v ∘ j.symm), ?_⟩
  have hK : IsCompact (j '' tsupport v) := hc.image_of_continuousOn (j.continuousOn.mono hsub)
  have h0 : ∀ y ∉ j '' tsupport v, j.target.indicator (v ∘ j.symm) y = 0 := fun y hy => by
    by_cases hyt : y ∈ j.target
    · rw [indicator_of_mem hyt]
      exact image_eq_zero_of_notMem_tsupport (f := v) fun h => hy ⟨_, h, j.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  have hts : tsupport (j.target.indicator (v ∘ j.symm)) ⊆ j '' tsupport v :=
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed
  refine ⟨fun y => ?_, HasCompactSupport.intro hK h0,
    hts.trans (by rintro _ ⟨x, hx, rfl⟩; exact j.map_source (hsub hx)), fun x hx => ?_⟩
  · by_cases hy : y ∈ j.target
    · refine (hv.contMDiffAt.comp y (hj.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hyK : y ∉ j '' tsupport v := by
        rintro ⟨x, hx, rfl⟩
        exact hy (j.map_source (hsub hx))
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      exact h0 z hz
  · rw [indicator_of_mem (j.map_source hx), Function.comp_apply, j.left_inv hx]

omit [T2Space N] in
/-- **Weak derivatives of a cut off function** carried along the identification. -/
theorem isWeakFrameDeriv_cut (hj : IsFrameIdentification e' e j) {χ : N → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsub : tsupport χ ⊆ j.source) (i : ι) {f g : M → V}
    (hfg : IsWeakFrameDeriv he i f g) (hf : LocallyIntegrable f (frameVolume e)) :
    IsWeakFrameDeriv he' i (fun x => χ x • f (j x))
      (fun x => χ x • g (j x) + frameDeriv e' i χ x • f (j x)) := by
  intro w hw hc
  have hχd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e' i χ) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i) hχ
  have hsub1 : tsupport (fun x => w x * χ x) ⊆ j.source :=
    tsupport_mul_subset_right.trans hsub
  have hsub2 : tsupport (fun x => w x * frameDeriv e' i χ x) ⊆ j.source := by
    refine tsupport_mul_subset_right.trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
      |>.trans hsub)
    by_contra h
    exact hx (frameDeriv_eq_zero_of_notMem_tsupport e' i h)
  obtain ⟨u, hu, huc, hus, huj⟩ :=
    hj.exists_extension (v := fun x => w x * χ x) (hw.mul hχ) hc.mul_right hsub1
  obtain ⟨u', hu', hu'c, hu's, hu'j⟩ :=
    hj.exists_extension (v := fun x => w x * frameDeriv e' i χ x) (hw.mul hχd) hc.mul_right hsub2
  obtain ⟨h1, h2, h3⟩ := hfg u hu huc
  have h4 : Integrable (fun y => u' y • f y) (frameVolume e) :=
    hf.integrable_smul_left_of_hasCompactSupport hu'.continuous hu'c
  -- the three integrands carried to the source
  have e1 : j.source.indicator ((fun y => u y • g y) ∘ j) = fun x => (w x * χ x) • g (j x) := by
    funext x
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx, Function.comp_apply, huj x hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsub h),
        mul_zero, zero_smul]
  have e4 : j.source.indicator ((fun y => u' y • f y) ∘ j) =
      fun x => (w x * frameDeriv e' i χ x) • f (j x) := by
    funext x
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx, Function.comp_apply, hu'j x hx]
    · rw [indicator_of_notMem hx,
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h => hx (hsub h), mul_zero, zero_smul]
  have e2 : j.source.indicator
        ((fun y => (frameDeriv e i u y + frameDivergence he i y * u y) • f y) ∘ j) =
      fun x => (frameDeriv e' i w x + frameDivergence he' i x * w x) • χ x • f (j x) +
        (w x * frameDeriv e' i χ x) • f (j x) := by
    funext x
    by_cases hx : x ∈ j.source
    · have hev : u ∘ j =ᶠ[𝓝 x] fun z => w z * χ z := by
        filter_upwards [j.open_source.mem_nhds hx] with z hz
        exact huj z hz
      have hd : frameDeriv e i u (j x) = frameDeriv e' i (fun z => w z * χ z) x := by
        rw [← hj.frameDeriv_comp hx i (hu.mdifferentiableAt (by simp))]
        unfold frameDeriv
        rw [hev.mfderiv_eq]
        rfl
      have hl : frameDeriv e' i (fun z => w z * χ z) x =
          w x * frameDeriv e' i χ x + frameDeriv e' i w x * χ x := by
        have := frameDeriv_fun_smul e' i (hw.mdifferentiableAt (by simp) (x := x))
          (hχ.mdifferentiableAt (by simp) (x := x))
        simpa [mul_comm (frameDeriv e' i w x)] using this
      rw [indicator_of_mem hx, Function.comp_apply, hd, hl, huj x hx,
        ← hj.frameDivergence_eq (he := he) (he' := he') hx, smul_smul, ← add_smul]
      congr 1
      ring
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
      have h0' : frameDeriv e' i χ x = 0 :=
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h => hx (hsub h)
      rw [indicator_of_notMem hx, h0, h0']
      simp
  have hout : ∀ {G : M → V}, (∀ y ∉ tsupport u, G y = 0) →
      ∫ y in j.target, G y ∂frameVolume e = ∫ y, G y ∂frameVolume e := fun hG =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hG y fun h => hy (hus h)
  obtain ⟨i1, I1⟩ := hj.integral_indicator_comp h1
  obtain ⟨i2, I2⟩ := hj.integral_indicator_comp h2
  obtain ⟨i4, -⟩ := hj.integral_indicator_comp h4
  rw [e1] at i1 I1
  rw [e2] at i2 I2
  rw [e4] at i4
  rw [hout fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]] at I1
  rw [hout fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy,
    frameDeriv_eq_zero_of_notMem_tsupport e i hy, mul_zero, add_zero, zero_smul]] at I2
  have i2' : Integrable (fun x =>
      (frameDeriv e' i w x + frameDivergence he' i x * w x) • χ x • f (j x))
      (frameVolume e') := by
    refine (i2.sub i4).congr (ae_of_all _ fun x => ?_)
    simp
  have e0 : ∀ x, w x • (χ x • g (j x) + frameDeriv e' i χ x • f (j x)) =
      (w x * χ x) • g (j x) + (w x * frameDeriv e' i χ x) • f (j x) := fun x => by
    rw [smul_add, smul_smul, smul_smul]
  refine ⟨?_, i2', ?_⟩
  · simp only [e0]
    exact i1.add i4
  · simp only [e0]
    rw [integral_add i1 i4, I1, h3]
    rw [integral_add i2' i4] at I2
    rw [← I2]
    abel

omit [T2Space N] in
/-- **Cutting off jets** along the identification is a bounded map. -/
theorem exists_cutJets [SigmaCompactSpace M] (hj : IsFrameIdentification e' e j) {χ : N → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsub : tsupport χ ⊆ j.source) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ x, |χ x| ≤ 1) (hd : ∀ i x, |frameDeriv e' i χ x| ≤ δ)
    [SecondCountableTopologyEither N V] :
    ∃ C : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he'), ‖C‖ ≤ 1 + δ ∧ ∀ J,
      ((C J).1 : N → V × (ι → V)) =ᵐ[frameVolume e'] fun x =>
        (χ x • (J.1 (j x)).1,
          fun i => χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set Φ : Lp (V × (ι → V)) 2 (frameVolume e) → N → V × (ι → V) := fun J x =>
    (χ x • (J (j x)).1, fun i => χ x • (J (j x)).2 i + frameDeriv e' i χ x • (J (j x)).1)
  have hΦ : ∀ (J : Lp (V × (ι → V)) 2 (frameVolume e)) x, Φ J x =
      (χ x • (j.source.indicator (J ∘ j) x).1,
        fun i => χ x • (j.source.indicator (J ∘ j) x).2 i +
          frameDeriv e' i χ x • (j.source.indicator (J ∘ j) x).1) := fun J x => by
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      rfl
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
      have h0' : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h => hx (hsub h)
      simp [Φ, h0, h0']
  have hmem : ∀ J, MemLp (Φ J) 2 (frameVolume e') ∧
      eLpNorm (Φ J) 2 (frameVolume e') ≤ ENNReal.ofReal (1 + δ) * eLpNorm J 2 (frameVolume e) := by
    intro J
    obtain ⟨hP, hPn⟩ := hj.memLp_indicator_comp (Lp.memLp J)
    set P := j.source.indicator (J ∘ j)
    have hcont : Continuous fun q : (ℝ × (ι → ℝ)) × (V × (ι → V)) =>
        (q.1.1 • q.2.1, fun i => q.1.1 • q.2.2 i + q.1.2 i • q.2.1) := by fun_prop
    have hcd : Continuous fun x => (χ x, fun i => frameDeriv e' i χ x) :=
      hχ.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he' i).continuous hχ (by simp))
    have hbd : ∀ x, ‖Φ J x‖ ≤ (1 + δ) * ‖P x‖ := fun x => by
      rw [hΦ, Prod.norm_def]
      have hf : ‖(P x).1‖ ≤ ‖P x‖ := norm_fst_le _
      refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (h1 x) hf (norm_nonneg _) zero_le_one).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ) (norm_nonneg (P x)))
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
        exact add_le_add (mul_le_mul (h1 x) ((norm_le_pi_norm _ i).trans (norm_snd_le _))
          (norm_nonneg _) zero_le_one) (mul_le_mul (hd i x) hf (norm_nonneg _) hδ)
    have hmeas : AEStronglyMeasurable (Φ J) (frameVolume e') :=
      (hcont.comp_aestronglyMeasurable (hcd.aestronglyMeasurable.prodMk hP.1)).congr
        (ae_of_all _ fun x => (hΦ J x).symm)
    exact ⟨hP.of_le_mul hmeas (ae_of_all _ hbd),
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ hbd) 2).trans
        (mul_le_mul_right hPn _)⟩
  have hcongr : ∀ {J : Lp (V × (ι → V)) 2 (frameVolume e)} {F : M → V × (ι → V)},
      J =ᵐ[frameVolume e] F → Φ J =ᵐ[frameVolume e'] fun x =>
        (χ x • (F (j x)).1, fun i => χ x • (F (j x)).2 i + frameDeriv e' i χ x • (F (j x)).1) := by
    intro J F hJ
    filter_upwards [hj.ae_eq_comp hJ] with x hx
    by_cases hxj : x ∈ j.source
    · simp [Φ, hx hxj]
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxj (hsub h)
      have h0' : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h => hxj (hsub h)
      simp [Φ, h0, h0']
  have hjets : ∀ J : ↥(frameSobolevJets V he),
      (hmem J.1).1.toLp ∈ frameSobolevJets V he' := fun J i => by
    have hfl : LocallyIntegrable (fun y => (J.1 y).1) (frameVolume e) :=
      (((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1))).locallyIntegrable
        (by norm_num)
    refine (hj.isWeakFrameDeriv_cut (he' := he') hχ hsub i (J.2 i) hfl).congr ?_ ?_
    · filter_upwards [(hmem J.1).1.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [(hmem J.1).1.coeFn_toLp] with x hx
      rw [hx]
  let C : ↥(frameSobolevJets V he) →ₗ[ℝ] ↥(frameSobolevJets V he') :=
    { toFun := fun J => ⟨(hmem J.1).1.toLp, hjets J⟩
      map_add' := fun J K => Subtype.ext (Lp.ext (by
        filter_upwards [(hmem (J + K).1).1.coeFn_toLp,
          Lp.coeFn_add (hmem J.1).1.toLp (hmem K.1).1.toLp, (hmem J.1).1.coeFn_toLp,
          (hmem K.1).1.coeFn_toLp, hcongr (Lp.coeFn_add J.1 K.1)] with x h1 h2 h3 h4 h5
        simp only [Submodule.coe_add] at h1 h2 h5 ⊢
        rw [h1, h5, h2]
        simp only [Pi.add_apply]
        rw [h3, h4]
        refine Prod.ext (by simp [Φ, smul_add]) (funext fun i => ?_)
        simp only [Φ, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
        abel))
      map_smul' := fun c J => Subtype.ext (Lp.ext (by
        filter_upwards [(hmem (c • J).1).1.coeFn_toLp,
          Lp.coeFn_smul c (hmem J.1).1.toLp, (hmem J.1).1.coeFn_toLp,
          hcongr (Lp.coeFn_smul c J.1)] with x h1 h2 h3 h5
        simp only [SetLike.val_smul, RingHom.id_apply] at h1 h2 h5 ⊢
        rw [h1, h5, h2]
        simp only [Pi.smul_apply]
        rw [h3]
        refine Prod.ext (by simp [Φ, smul_comm c]) (funext fun i => ?_)
        simp [Φ, smul_comm c])) }
  have hC : ∀ J, ‖C J‖ ≤ (1 + δ) * ‖J‖ := fun J => by
    show ‖(hmem J.1).1.toLp‖ ≤ (1 + δ) * ‖(J.1 : Lp (V × (ι → V)) 2 (frameVolume e))‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + δ),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top J.1))
      (hmem J.1).2
  exact ⟨C.mkContinuous _ hC, C.mkContinuous_norm_le (by positivity) hC,
    fun J => (hmem J.1).1.coeFn_toLp⟩

end Manifold.IsFrameIdentification
