/-
The kernel on forms and functions at the zero configuration has one dimension for all frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.ExteriorDerivative
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TurnDefect.FormProjection
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range

/-!
# The kernel on forms and functions

At zero the kernel of the linearised operator on forms and functions consists of harmonic forms and
constants.  Its dimension is the same for any two frames: the closed form of one kernel has an
orthogonal projection to the other, and if that vanishes the form is a differential, which is
coclosed for the first frame, so it is zero.

## Main definitions

* `SeibergWitten.formKernel`: the kernel on forms and functions.

## Main results

* `SeibergWitten.inner_linearizationL_oneForm_function`: exact forms are orthogonal to co-exact
  ones.
* `SeibergWitten.finrank_formKernel_eq`: one dimension for all frames.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The forms and functions in the kernel of the operator at zero. -/
def formKernel (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Submodule ℝ (Lp TripleSpace 2 (frameVolume e)) :=
  (LinearMap.ker (linearizationL hE he hu 0 :
      ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))).map
    (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) ⊓
  LinearMap.ker (LinearMap.id -
    (tripleProj (frameVolume e) formProj :
      Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Forms and functions of the operator at zero. -/
private theorem linearizationSymbol_zero_snd (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : V₈ × (Fin 3 → V₈)) :
    (linearizationSymbol he u x 0 0 J).2 =
      (fun k => -((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1) -
          ∑ m, structureFunction he (k + 1) (k + 2) m x * J.1.2.1 m) + 2 * (J.2 k).2.2,
        -2 * ∑ i, ((J.2 i).2.1 i + frameDivergence he i x * J.1.2.1 i)) := by
  refine Prod.ext (funext fun k => ?_) ?_ <;>
    simp [linearizationSymbol, linearizationForm, linearizationFunction, quadraticPolar_eq,
      spinorInner, spinorSMul, clifford]

/-- **Exact forms are orthogonal to co-exact forms.** -/
theorem inner_linearizationL_oneForm_function (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {FX GX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hFX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (FX a).1 x = (oneFormProj (a.1 x).1, fun i => oneFormProj ((a.1 x).2 i)))
    (hGX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (GX a).1 x = (functionProj (a.1 x).1, fun i => functionProj ((a.1 x).2 i)))
    (a b : ↥(frameSobolevJets V₈ he)) :
    ⟪linearizationL hE he hu 0 (FX a), linearizationL hE he hu 0 (GX b)⟫ = 0 := by
  obtain ⟨w, hw, hlim⟩ := Manifold.FrameHodge.exists_seq_smoothJet_tendsto he b
  refine tendsto_nhds_unique (((continuous_const.inner ((linearizationL hE he hu 0).continuous.comp
    GX.continuous)).tendsto b).comp hlim) (tendsto_const_nhds.congr fun n => ?_)
  simp only [Function.comp_apply]
  let g : M → ℝ := fun x => (w n x).2.2
  let π : V₈ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)
  let ι : (Fin 3 → ℝ) →L[ℝ] V₈ :=
    (2 : ℝ) • (ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := π.contMDiff.comp (hw n)
  have hdg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x k => frameDeriv e k g x :=
    FrameHodge.contMDiff_frameDeriv_pi he hg
  have hgv : ∀ i x, (frameDeriv e i (w n) x).2.2 = frameDeriv e i g x := fun i x =>
    (frameDeriv_clm_apply e i π ((hw n).mdifferentiableAt (by simp))).symm
  have hz : ContMDiff I 𝓘(ℝ, V₈) ∞ fun x => ι fun k => frameDeriv e k g x :=
    ι.contMDiff.comp hdg
  set z := FrameHodge.smoothJet he hz
  have hLG : linearizationL hE he hu 0 (GX (FrameHodge.smoothJet he (hw n))) = tripleIncl he z := by
    refine Lp.ext ?_
    filter_upwards [coeFn_linearizationL_zero hE he hu (GX (FrameHodge.smoothJet he (hw n))),
      coeFn_tripleIncl he z, hGX (FrameHodge.smoothJet he (hw n)),
      FrameHodge.coeFn_smoothJet he (hw n), FrameHodge.coeFn_smoothJet he hz] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    refine congrArg tripleEquiv (Prod.ext ?_ ?_)
    · simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, spinorSMul, clifford, ι]
    · rw [linearizationSymbol_zero_snd]
      simp [hgv, ι, funext_iff, Pi.smul_apply]
  rw [hLG, (compactResolvent_linearizationL hE he hu 0).symm, L2.inner_def]
  refine (integral_eq_zero_of_ae ?_).symm
  filter_upwards [coeFn_tripleIncl he (FX a), coeFn_linearizationL_zero hE he hu z, hFX a,
    FrameHodge.coeFn_smoothJet he hz] with x h1 h2 h3 h4
  have hd : ∀ i k, (frameDeriv e i (fun y => ι fun k => frameDeriv e k g y) x).2.1 k =
      2 * frameDeriv e i (fun y => frameDeriv e k g y) x := fun i k => by
    rw [frameDeriv_clm_apply e i ι (hdg.mdifferentiableAt (by simp))]
    have := frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) k)
      (hdg.mdifferentiableAt (x := x) (by simp))
    simp only [ContinuousLinearMap.proj_apply] at this
    simp [ι, this]
  have hdf : ∀ i, (frameDeriv e i (fun y => ι fun k => frameDeriv e k g y) x).2.2 = 0 := fun i => by
    rw [frameDeriv_clm_apply e i ι (hdg.mdifferentiableAt (by simp))]
    simp [ι]
  rw [h1, h2, h3, h4, inner_tripleEquiv 0, linearizationSymbol_zero_snd]
  simp only [oneFormProj_apply, hd, hdf]
  have hcurl : ∀ k, -(2 * frameDeriv e (k + 1) (fun y => frameDeriv e (k + 2) g y) x -
      2 * frameDeriv e (k + 2) (fun y => frameDeriv e (k + 1) g y) x -
      ∑ m, structureFunction he (k + 1) (k + 2) m x * (ι fun l => frameDeriv e l g x).2.1 m) +
        2 * 0 = 0 := fun k => by
    have h := frameCurl_frameDeriv he hg k x
    simp only [frameCurl] at h
    simp only [ι, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three] at h ⊢
    linear_combination (-2 : ℝ) * h
  simp [dotProduct, spinorInner]
  exact Finset.sum_eq_zero fun k _ => by linear_combination (a.1 x).1.2.1 k * hcurl k

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A closed form stays closed in another frame. -/
private theorem frameMatrix_curl_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (b : Fin 3 → ℝ) (db : Fin 3 → Fin 3 → ℝ)
    (h : ∀ k, db (k + 1) (k + 2) - db (k + 2) (k + 1) -
      ∑ n, structureFunction he (k + 1) (k + 2) n x * b n = 0) (i j : Fin 3) :
    (∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * b l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * db k l))
        - (∑ l, (frameDeriv e' j (fun y => frameMatrix he e' y i l) x * b l
          + frameMatrix he e' x i l * ∑ k, frameMatrix he e' x j k * db k l))
        - ∑ m, structureFunction he' i j m x * ∑ n, frameMatrix he e' x m n * b n = 0 := by
  have hs : ∀ a c n, structureFunction he c a n x = -structureFunction he a c n x := fun a c n => by
    simp only [structureFunction]
    rw [VectorField.mlieBracket_swap]
    simp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hd : ∀ a n, structureFunction he a a n x = 0 := fun a n => by linarith [hs a a n]
  have hzero : ∀ k l, db k l - db l k - ∑ n, structureFunction he k l n x * b n = 0 := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, hd, hs 0 1, hs 2 0, hs 1 2,
        Fin.reduceFinMk, Fin.zero_eta, Fin.isValue] at h0 h1 h2 ⊢ <;> linarith
  rw [frameExteriorDerivative_of_frames he he' b db i j x]
  simp only [hzero, mul_zero, Finset.sum_const_zero]

/-- The projection to forms and functions is the sum of those to forms and to functions. -/
private theorem linearizationL_formProj_eq_add (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {PX FX GX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i)))
    (hFX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (FX a).1 x = (oneFormProj (a.1 x).1, fun i => oneFormProj ((a.1 x).2 i)))
    (hGX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (GX a).1 x = (functionProj (a.1 x).1, fun i => functionProj ((a.1 x).2 i)))
    (a : ↥(frameSobolevJets V₈ he)) :
    linearizationL hE he hu 0 (PX a) =
      linearizationL hE he hu 0 (FX a) + linearizationL hE he hu 0 (GX a) := by
  have h : PX a = FX a + GX a := Subtype.ext (Lp.ext (by
    filter_upwards [hPX a, hFX a, hGX a, Lp.coeFn_add (FX a).1 (GX a).1] with x h1 h2 h3 h4
    rw [show ((FX a + GX a : ↥(frameSobolevJets V₈ he)).1 x) = _ from h4, Pi.add_apply, h1, h2, h3]
    simp [Prod.ext_iff, funext_iff]))
  rw [h, map_add]

/-- A triple in the kernel has no spinor, a constant function and a harmonic form. -/
private theorem ae_of_mem_kernel (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : linearizationL hE he hu 0 J = 0)
    (hJP : tripleProj (frameVolume e) formProj (tripleIncl he J) = tripleIncl he J) :
    ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0 ∧ (∀ k, ((J.1 x).2 k).2.2 = 0) ∧
      ∀ k, ((J.1 x).2 (k + 1)).2.1 (k + 2) - ((J.1 x).2 (k + 2)).2.1 (k + 1) -
        ∑ n, structureFunction he (k + 1) (k + 2) n x * (J.1 x).1.2.1 n = 0 := by
  obtain ⟨PX, hPj, hPX⟩ := exists_jetProj he formProj
  obtain ⟨FX, -, hFX⟩ := exists_jetProj he oneFormProj
  obtain ⟨GX, -, hGX⟩ := exists_jetProj he functionProj
  have hPJ : PX J = J := injective_tripleIncl he ((hPj J).trans hJP)
  have hsplit := linearizationL_formProj_eq_add hE he hu hPX hFX hGX J
  rw [hPJ, hJ] at hsplit
  have h0 : linearizationL hE he hu 0 (GX J) = 0 := by
    have h := congrArg (fun v => ⟪v, linearizationL hE he hu 0 (GX J)⟫) hsplit
    simp only [inner_add_left, inner_linearizationL_oneForm_function hE he hu hFX hGX J J,
      zero_add, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  filter_upwards [coeFn_linearizationL_zero hE he hu (GX J),
    coeFn_linearizationL_zero hE he hu J, Lp.coeFn_zero TripleSpace 2 (frameVolume e), hGX J,
    hPX J] with x h1 h2 h3 h4 h5
  rw [h0, h3, h4] at h1
  rw [hJ, h3] at h2
  rw [hPJ] at h5
  have hdf : ∀ k, ((J.1 x).2 k).2.2 = 0 := fun k => by
    have := congrArg (fun v => v.2.1 k)
      (tripleEquiv.injective (h1.symm.trans (map_zero tripleEquiv).symm))
    simp [linearizationSymbol_zero_snd] at this
    exact this
  refine ⟨by rw [h5]; simp, hdf, fun k => ?_⟩
  have := congrArg (fun v => v.2.1 k)
    (tripleEquiv.injective (h2.symm.trans (map_zero tripleEquiv).symm))
  simp [linearizationSymbol_zero_snd, hdf] at this
  linarith

/-- A triple of the kernel of one frame which is a differential for another frame is zero. -/
private theorem eq_zero_of_transport_exact (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {X : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hX : ∀ J, ∀ᵐ x ∂frameVolume e', (X J).1 x =
      jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x))
    (hA : ∀ x, Function.Injective (frameMatrix he e' x).mulVec)
    {GX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hGX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (GX a).1 x = (functionProj (a.1 x).1, fun i => functionProj ((a.1 x).2 i)))
    {GX' : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hGX' : ∀ a, ∀ᵐ x ∂frameVolume e',
      (GX' a).1 x = (functionProj (a.1 x).1, fun i => functionProj ((a.1 x).2 i)))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : linearizationL hE he hu 0 J = 0)
    (hJP : tripleProj (frameVolume e) formProj (tripleIncl he J) = tripleIncl he J)
    {y : ↥(frameSobolevJets V₈ he')}
    (hy : tripleIncl he' (X J) = linearizationL hE he' hu' 0 (GX' y)) :
    tripleIncl he J = 0 := by
  set y₀ := X.symm (GX' y)
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have h1 := coeFn_linearizationL_zero hE he' hu' (GX' y)
  rw [← hy] at h1
  have h4 := hX y₀
  rw [X.apply_symm_apply] at h4
  have hex : tripleIncl he J = linearizationL hE he hu 0 (GX y₀) := by
    refine Lp.ext ?_
    filter_upwards [hac.ae_le h1, hac.ae_le (coeFn_tripleIncl he' (X J)), hac.ae_le (hX J),
      hac.ae_le h4, hac.ae_le (hGX' y), coeFn_tripleIncl he J,
      coeFn_linearizationL_zero hE he hu (GX y₀), hGX y₀, ae_of_mem_kernel hE he hu hJ hJP]
      with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e6, e7, e8]
    have heq := tripleEquiv.injective (e2.symm.trans e1)
    rw [e3, e5] at heq
    rw [e5] at e4
    have hd : ∀ i, ((y.1 x).2 i).2.2 = ∑ k, frameMatrix he e' x i k * ((y₀.1 x).2 k).2.2 :=
      fun i => by simpa [jetTransportAt_tripleFrame he he'] using congrArg (fun v => (v.2 i).2.2) e4
    have hb : (frameMatrix he e' x).mulVec (J.1 x).1.2.1 =
        (frameMatrix he e' x).mulVec ((2 : ℝ) • fun k => ((y₀.1 x).2 k).2.2) := by
      funext i
      have := congrArg (fun v => v.2.1 i) heq
      simp [jetTransportAt_tripleFrame he he', linearizationSymbol_zero_snd, hd] at this
      rw [Matrix.mulVec_smul]
      simpa [Matrix.mulVec, dotProduct] using this
    have hf : (J.1 x).1.2.2 = 0 := by
      simpa [jetTransportAt_tripleFrame he he', linearizationSymbol_zero_snd] using
        congrArg (fun v => v.2.2) heq
    refine congrArg tripleEquiv (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [e9.1, linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, spinorSMul,
        clifford]
    · rw [hA x hb]
      simp [linearizationSymbol_zero_snd, funext_iff]
    · simp [hf, linearizationSymbol_zero_snd]
  have h := (compactResolvent_linearizationL hE he hu 0).symm J (GX y₀)
  rw [hJ, inner_zero_left, ← hex] at h
  exact inner_self_eq_zero.1 h.symm

/-- The transported kernel has no form in the image of the operator at zero. -/
private theorem ae_transport_form_eq_zero (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {X : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hX : ∀ J, ∀ᵐ x ∂frameVolume e', (X J).1 x =
      jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : linearizationL hE he hu 0 J = 0)
    (hJP : tripleProj (frameVolume e) formProj (tripleIncl he J) = tripleIncl he J) :
    ∀ᵐ x ∂frameVolume e', ((X J).1 x).1.1 = 0 ∧ ∀ k,
      (linearizationSymbol he' u' x 0 0 ((X J).1 x)).2.1 k = 0 := by
  filter_upwards [hX J, (frameVolume_absolutelyContinuous_of_frames he he').ae_le
    (ae_of_mem_kernel hE he hu hJ hJP)] with x h1 h2
  refine ⟨by rw [h1, jetTransportAt_tripleFrame he he']; exact h2.1, fun k => ?_⟩
  have h := frameMatrix_curl_eq_zero he he' x (J.1 x).1.2.1 (fun i => ((J.1 x).2 i).2.1) h2.2.2
    (k + 1) (k + 2)
  rw [h1, linearizationSymbol_zero_snd, jetTransportAt_tripleFrame he he']
  simp only [h2.2.1, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-- Forms and functions which are orthogonal to the kernel and closed are differentials. -/
private theorem exists_exact_of_orthogonal (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {GX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hGX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (GX a).1 x = (functionProj (a.1 x).1, fun i => functionProj ((a.1 x).2 i)))
    {a : ↥(frameSobolevJets V₈ he)}
    (ha : tripleProj (frameVolume e) formProj (tripleIncl he a) = tripleIncl he a)
    (hclosed : ∀ᵐ x ∂frameVolume e, ∀ k, (linearizationSymbol he u x 0 0 (a.1 x)).2.1 k = 0)
    (horth : ∀ v, linearizationL hE he hu 0 v = 0 → ⟪tripleIncl he v, tripleIncl he a⟫ = 0) :
    ∃ y, tripleIncl he a = linearizationL hE he hu 0 (GX y) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨PX, -, hPX⟩ := exists_jetProj he formProj
  obtain ⟨FX, -, hFX⟩ := exists_jetProj he oneFormProj
  have hcr := compactResolvent_linearizationL hE he hu 0
  obtain ⟨y, hy, -⟩ := hcr.exists_apply_eq horth
  refine ⟨y, ?_⟩
  have hP : linearizationL hE he hu 0 (PX y) = tripleIncl he a := by
    refine Lp.ext ?_
    filter_upwards [coeFn_linearizationL_zero hE he hu (PX y), hPX y,
      coeFn_linearizationL_zero hE he hu y,
      coeFn_tripleProj (frameVolume e) formProj (tripleIncl he a)] with x h1 h2 h3 h4
    rw [hy] at h3
    rw [ha] at h4
    rw [h1, h2, h4, h3, ContinuousLinearEquiv.symm_apply_apply,
      linearizationSymbol_zero_formProj he u]
  rw [linearizationL_formProj_eq_add hE he hu hPX hFX hGX y] at hP
  have h0 : ⟪linearizationL hE he hu 0 a, tripleIncl he (FX y)⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_linearizationL_zero hE he hu a, coeFn_tripleIncl he (FX y), hFX y,
      hclosed] with x h1 h2 h3 h4
    rw [h1, h2, h3, inner_tripleEquiv 0]
    simp [dotProduct, h4, spinorInner]
  have h := hcr.symm a (FX y)
  rw [h0, ← hP, inner_add_left, real_inner_comm _ (linearizationL hE he hu 0 (GX y)),
    inner_linearizationL_oneForm_function hE he hu hFX hGX, add_zero] at h
  rw [← hP, inner_self_eq_zero.1 h.symm, zero_add]

/-- The dimension does not grow from one frame to another. -/
private theorem finrank_formKernel_le (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0) :
    finrank ℝ (formKernel hE he hu) ≤ finrank ℝ (formKernel hE he' hu') := by
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have hA : ∀ x, Function.Injective (frameMatrix he e' x).mulVec := fun x v w h => by
    have hone : frameMatrix he' e x * frameMatrix he e' x = 1 := by
      ext m l
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact frameMatrix_mul_frameMatrix he he' x m l
    simpa [Matrix.mulVec_mulVec, hone] using congrArg (frameMatrix he' e x).mulVec h
  obtain ⟨Φ, X, -, hX, hj⟩ := exists_tripleTransport he he' (contMDiff_tripleFrame he he')
    fun x v w h => by
      simp only [tripleFrame_apply, Prod.ext_iff] at h
      exact Prod.ext h.1 (Prod.ext (hA x h.2.1) h.2.2)
  obtain ⟨PX', hPj', hPX'⟩ := exists_jetProj he' formProj
  obtain ⟨GX', -, hGX'⟩ := exists_jetProj he' functionProj
  obtain ⟨GX, -, hGX⟩ := exists_jetProj he functionProj
  have hcr' := compactResolvent_linearizationL hE he' hu' 0
  have := hcr'.finiteDimensional_map_ker
  obtain ⟨K, hK⟩ : ∃ K, K = formKernel hE he' hu' := ⟨_, rfl⟩
  rw [← hK]
  have : FiniteDimensional ℝ K := by
    rw [hK]
    exact Submodule.finiteDimensional_of_le inf_le_left
  let π : formKernel hE he hu →ₗ[ℝ] K :=
    (K.orthogonalProjectionOnto ∘L (Φ : Lp TripleSpace 2 (frameVolume e) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e'))).toLinearMap ∘ₗ (formKernel hE he hu).subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := π)
    ((injective_iff_map_eq_zero π).2 ?_)
  rintro ⟨_, ⟨J, hJ, rfl⟩, hJP⟩ hπ
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, ContinuousLinearMap.coe_coe] at hJ hJP
  refine Subtype.ext ?_
  show tripleIncl he J = 0
  have hae := ae_transport_form_eq_zero (u' := u') hE he he' hu hX hJ hJP.symm
  have hP'a : tripleProj (frameVolume e') formProj (tripleIncl he' (X J)) =
      tripleIncl he' (X J) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleProj (frameVolume e') formProj (tripleIncl he' (X J)),
      coeFn_tripleIncl he' (X J), hae] with x h1 h2 h3
    rw [h1, h2, ContinuousLinearEquiv.symm_apply_apply]
    simp [Prod.ext_iff, h3.1]
  have hP's : ∀ v w, ⟪tripleProj (frameVolume e') formProj v, w⟫ =
      ⟪v, tripleProj (frameVolume e') formProj w⟫ :=
    inner_tripleProj _ fun v w => by simp [inner_tripleEquiv 0, spinorInner]
  have hcomm : ∀ v, linearizationL hE he' hu' 0 (PX' v) =
      tripleProj (frameVolume e') formProj (linearizationL hE he' hu' 0 v) := fun v => by
    refine Lp.ext ?_
    filter_upwards [coeFn_linearizationL_zero hE he' hu' (PX' v), hPX' v,
      coeFn_tripleProj (frameVolume e') formProj (linearizationL hE he' hu' 0 v),
      coeFn_linearizationL_zero hE he' hu' v] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, ContinuousLinearEquiv.symm_apply_apply,
      linearizationSymbol_zero_formProj he' u']
  -- it is orthogonal to the kernel, hence in the range
  have horth : ∀ v, linearizationL hE he' hu' 0 v = 0 →
      ⟪tripleIncl he' v, tripleIncl he' (X J)⟫ = 0 := by
    intro v hv
    have hmem : tripleIncl he' (PX' v) ∈ K := by
      rw [hK]
      refine ⟨⟨PX' v, by simp [hcomm, hv], rfl⟩, ?_⟩
      simp [hPj', tripleProj_tripleProj _ (B := formProj) fun w => by simp]
    have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := K)
      ⟨_, hmem⟩ (Φ (tripleIncl he J))
    rw [show K.orthogonalProjectionOnto (Φ (tripleIncl he J)) = 0 from hπ, inner_zero_right,
      ← hj J] at h
    simp only [hPj', hP's, hP'a] at h
    exact h.symm
  obtain ⟨y, hy⟩ := exists_exact_of_orthogonal hE he' hu' hGX' hP'a
    (hae.mono fun x hx => hx.2) horth
  exact eq_zero_of_transport_exact hE he he' hu hu' hX hA hGX hGX' hJ hJP.symm hy

/-- **The kernel on forms and functions has one dimension for all frames.** -/
theorem finrank_formKernel_eq (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0) :
    finrank ℝ (formKernel hE he hu) = finrank ℝ (formKernel hE he' hu') :=
  le_antisymm (finrank_formKernel_le hE he he' hu hu') (finrank_formKernel_le hE he' he hu' hu)

end SeibergWitten

end
