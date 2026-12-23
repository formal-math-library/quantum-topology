/-
Regularity of weak solutions of the linear equations on the slice.
-/
import Canon.Lemmas.Manifold.FrameHodge.Coclosed
import Canon.Lemmas.SeibergWitten.FrameTransport.Symmetric
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition

/-!
# Weak solutions on the slice

At the trivial configuration the transported linear equations separate into the Dirac operator of
the second frame on spinors and `-∗d` of the reference frame on one-forms.  A weak solution tested
on co-closed configurations is one tested on all configurations, since a smooth one-form is
co-closed up to a differential.  So it is of class `L²_1`.

## Main results

* `SeibergWitten.exists_form_of_weakSlice`: the one-forms.
* `SeibergWitten.exists_spinor_of_weakSlice`: the spinors.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff Topology RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace SeibergWitten

/-- The spinor of a Euclidean triple, as a triple. -/
def tripleSpinorPart : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace) ∘L
    ((ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap 0) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)

/-- The one-form of a Euclidean triple, as a triple. -/
def tripleFormPart : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace) ∘L
    ((0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).prodMap ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prodMap 0)) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)

theorem tripleSpinorPart_apply (p : TripleSpace) :
    tripleSpinorPart p = tripleEquiv ((tripleEquiv.symm p).1, 0, 0) := by
  simp [tripleSpinorPart, Prod.map, Prod.ext_iff]

theorem tripleFormPart_apply (p : TripleSpace) :
    tripleFormPart p = tripleEquiv (0, (tripleEquiv.symm p).2.1, 0) := by
  simp [tripleFormPart, Prod.map]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- The operator of the trivial configuration at a point. -/
theorem linearizationSymbol_zero_apply (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x 0 0 J = (dirac he u x 0 J.1.1 (fun i => (J.2 i).1),
      fun k => -((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1)
          - ∑ m, structureFunction he (k + 1) (k + 2) m x * J.1.2.1 m) + 2 * (J.2 k).2.2,
      -2 * ∑ i, ((J.2 i).2.1 i + frameDivergence he i x * J.1.2.1 i)) := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [linearizationSymbol, linearizationSpinor, clifford, spinorSMul]
  · simp [linearizationSymbol, linearizationForm, quadraticPolar_im, spinorInner, spinorSMul,
      clifford]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] in
/-- The curl of a one-form is that of its co-closed part. -/
theorem frameCurl_eq_of_add_gradient (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {c c' : M → Fin 3 → ℝ}
    (hc' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c') (h : ∀ x i, c x i = frameDeriv e i g x + c' x i)
    (k : Fin 3) (x : M) :
    frameCurl he (fun i y => c y i) k x = frameCurl he (fun i y => c' y i) k x := by
  have hadd : ∀ i j, frameDeriv e i (fun y => c y j) x =
      frameDeriv e i (frameDeriv e j g) x + frameDeriv e i (fun y => c' y j) x := fun i j => by
    rw [show (fun y => c y j) = fun y => frameDeriv e j g y + c' y j from funext fun y => h y j]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) (mfderiv_add
      ((contMDiff_pi_space.1 (FrameHodge.contMDiff_frameDeriv_pi he hg) j).mdifferentiableAt
        (x := x) (by simp))
      ((contMDiff_pi_space.1 hc' j).mdifferentiableAt (x := x) (by simp)))
  have h0 := frameCurl_frameDeriv he hg k x
  simp only [frameCurl] at h0 ⊢
  simp only [hadd]
  simp only [h, mul_add, Finset.sum_add_distrib]
  linarith

/-- **Weak solutions for one-forms.**  If `y` solves `-∗d a = z` weakly against co-closed smooth
forms and both are in the closure of the slice, then `y` is a co-closed jet and a solution. -/
theorem exists_form_of_weakSlice (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (y z : sliceTarget he)
    (hw : ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c →
      (∀ x, ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i) = 0) →
      ∫ x, ⟪y.1 x, tripleEquiv (0, fun l => -frameCurl he (fun i w => c w i) l x, 0)⟫
          ∂frameVolume e =
        ∫ x, ⟪z.1 x, tripleEquiv (0, c x, 0)⟫ ∂frameVolume e) :
    ∃ b : coclosedSlice he, ∀ᵐ x ∂frameVolume e,
      (b.1.1 x).1 = (0, (tripleEquiv.symm (y.1 x)).2.1) ∧ (∀ i, ((b.1.1 x).2 i).1 = 0) ∧
      (fun l => -((((b.1.1 x).2 (l + 1)).2 (l + 2)) - (((b.1.1 x).2 (l + 2)).2 (l + 1))
          - ∑ m, structureFunction he (l + 1) (l + 2) m x * (b.1.1 x).1.2 m)) =
        (tripleEquiv.symm (z.1 x)).2.1 := by
  obtain ⟨Pf, hPf⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun _ : M => tripleFormPart)
    continuous_const
  set hA := Pf y.1
  set kA := Pf z.1
  -- the test with smooth triples
  have hsmooth : ∀ (F : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (hF : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F),
      ⟪hA, linearizationL hE he hu 0 (FrameHodge.smoothJet he hF)⟫ =
        ⟪kA, tripleIncl he (FrameHodge.smoothJet he hF)⟫ := by
    intro F hF
    let Lb : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] Fin 3 → ℝ :=
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)
    let Lf : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)
    have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (F x).2.1 := Lb.contMDiff.comp hF
    have hf : ContMDiff I 𝓘(ℝ) ∞ fun x => (F x).2.2 := Lf.contMDiff.comp hF
    have hdb : ∀ (i j : Fin 3) x,
        frameDeriv e i (fun y => (F y).2.1 j) x = (frameDeriv e i F x).2.1 j := fun i j x =>
      frameDeriv_clm_apply e i ((ContinuousLinearMap.proj j).comp Lb)
        (hF.mdifferentiableAt (by simp))
    have hdf : ∀ i x, frameDeriv e i (fun y => (F y).2.2) x = (frameDeriv e i F x).2.2 :=
      fun i x => frameDeriv_clm_apply e i Lf (hF.mdifferentiableAt (by simp))
    obtain ⟨g, c', hg, hc', hsplit, hdiv⟩ := exists_coclosed_add_gradient he hc
    have hcurl := frameCurl_eq_of_add_gradient he hg hc' hsplit
    have e1 := inner_sliceTarget_exact he y (FrameHodge.smoothJet he hf)
    have e2 := inner_sliceTarget_exact he z (FrameHodge.smoothJet he hg)
    have key : ∀ (v : sliceTarget he) (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w),
        ⟪(v : Lp TripleSpace 2 (frameVolume e)),
            pairEmbedding (frameVolume e) (exactPair he (FrameHodge.smoothJet he hw))⟫ =
          ∫ x, ⟪v.1 x, tripleEquiv (0, fun i => frameDeriv e i w x, 0)⟫ ∂frameVolume e := by
      intro v w hw
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp
          ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
          (exactPair he (FrameHodge.smoothJet he hw)),
        coeFn_exactPair he (FrameHodge.smoothJet he hw), FrameHodge.coeFn_smoothJet he hw]
        with x h1 h2 h3
      refine congrArg (fun q : TripleSpace => ⟪v.1 x, q⟫) (h1.trans ?_)
      rw [h2, h3]
      rfl
    rw [key] at e1 e2
    have := isFiniteMeasure_frameVolume he
    have hint : ∀ (v : sliceTarget he) {q : M → Fin 3 → ℝ}, Continuous q →
        Integrable (fun x => ⟪v.1 x, tripleEquiv (0, q x, 0)⟫) (frameVolume e) := fun v {q} hq =>
      (L2.integrable_inner v.1 (((tripleEquiv.continuous.comp
        (continuous_const.prodMk (hq.prodMk continuous_const))).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).toLp _)).congr (by
        filter_upwards [MemLp.coeFn_toLp ((tripleEquiv.continuous.comp
          (continuous_const.prodMk (hq.prodMk continuous_const))).memLp_of_hasCompactSupport
            (μ := frameVolume e) (p := 2) (HasCompactSupport.of_compactSpace _))] with x hx
        exact congrArg (fun p : TripleSpace => ⟪v.1 x, p⟫) hx)
    have hcc := (FrameHodge.contMDiff_frameCurl_pi he hc').continuous
    have hgc := (FrameHodge.contMDiff_frameDeriv_pi he hg).continuous
    have hfc := (FrameHodge.contMDiff_frameDeriv_pi he hf).continuous
    have hl : ⟪hA, linearizationL hE he hu 0 (FrameHodge.smoothJet he hF)⟫ =
        ∫ x, ⟪y.1 x, tripleEquiv (0, fun l => -frameCurl he (fun i w => c' w i) l x, 0)⟫
          ∂frameVolume e +
        2 * ∫ x, ⟪y.1 x, tripleEquiv (0, fun i => frameDeriv e i (fun w => (F w).2.2) x, 0)⟫
          ∂frameVolume e := by
      have i1 : Integrable (fun x => ⟪y.1 x,
          tripleEquiv (0, fun l => -frameCurl he (fun i w => c' w i) l x, 0)⟫) (frameVolume e) :=
        hint y (continuous_pi fun l => (continuous_apply l).neg.comp hcc)
      rw [L2.inner_def, ← integral_const_mul, ← integral_add i1 ((hint y hfc).const_mul 2)]
      refine integral_congr_ae ?_
      filter_upwards [hPf y.1, coeFn_linearizationL hE he hu 0 (FrameHodge.smoothJet he hF),
        FrameHodge.coeFn_smoothJet he hF,
        Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e)] with x h1 h2 h3 h4
      rw [h1, h2, h4, h3]
      simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, linearizationSymbol_zero_apply,
        tripleFormPart_apply, ← hcurl]
      obtain ⟨v, hv⟩ := tripleEquiv.surjective (y.1 x)
      simp only [← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0, frameCurl,
        hdb, hdf]
      simp [spinorInner, dotProduct, Fin.sum_univ_three]
      ring
    have hr : ⟪kA, tripleIncl he (FrameHodge.smoothJet he hF)⟫ =
        ∫ x, ⟪z.1 x, tripleEquiv (0, c' x, 0)⟫ ∂frameVolume e +
        ∫ x, ⟪z.1 x, tripleEquiv (0, fun i => frameDeriv e i g x, 0)⟫ ∂frameVolume e := by
      rw [L2.inner_def, ← integral_add (hint z hc'.continuous) (hint z hgc)]
      refine integral_congr_ae ?_
      filter_upwards [hPf z.1, coeFn_tripleIncl he (FrameHodge.smoothJet he hF),
        FrameHodge.coeFn_smoothJet he hF] with x h1 h2 h3
      rw [h1, h2, h3, tripleFormPart_apply]
      obtain ⟨v, hv⟩ := tripleEquiv.surjective (z.1 x)
      simp only [← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0]
      simp [spinorInner, dotProduct, Fin.sum_univ_three, hsplit x]
      ring
    rw [hl, hr, e1, e2, mul_zero, add_zero, add_zero]
    exact hw c' hc' hdiv
  have hweak : ∀ b, ⟪hA, linearizationL hE he hu 0 b⟫ = ⟪kA, tripleIncl he b⟫ := fun b => by
    obtain ⟨F, hF, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he b
    exact tendsto_nhds_unique
      ((((innerSL ℝ hA).comp (linearizationL hE he hu 0)).continuous.tendsto b).comp hlim)
      (((((innerSL ℝ kA).comp (tripleIncl he)).continuous.tendsto b).comp hlim).congr
        fun n => (hsmooth _ (hF n)).symm)
  obtain ⟨a, ha, hTa⟩ := exists_tripleIncl_eq_of_weakSolution hE he hu hA kA hweak
  obtain ⟨R, hR⟩ := exists_jetComp he (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ)
  obtain ⟨P, hP⟩ := exists_jetComp he (((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] _))) :
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ))
  have hval : ∀ᵐ x ∂frameVolume e, (a.1 x).1 = (0, (tripleEquiv.symm (y.1 x)).2.1, 0) := by
    filter_upwards [coeFn_tripleIncl he a, hPf y.1] with x h1 h2
    refine tripleEquiv.injective ?_
    rw [← tripleFormPart_apply, ← h2, ← h1, ha]
  have hR0 : R a = 0 := frameSobolevJets_eq_zero_of_fst_ae_eq_zero he (R a) (by
    filter_upwards [hR a, hval] with x h1 h2
    rw [h1]
    simp [h2])
  have hz0 : ∀ᵐ x ∂frameVolume e, ∀ i, ((a.1 x).2 i).2.2 = 0 := by
    filter_upwards [hR a, Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 i
    have h3 : (R a).1 x = 0 := by rw [hR0]; exact h2
    rw [h1] at h3
    simpa using congrFun (congrArg Prod.snd h3) i
  have hsol : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x 0 0 (a.1 x) =
      (0, (tripleEquiv.symm (z.1 x)).2.1, 0) := by
    filter_upwards [coeFn_linearizationL hE he hu 0 a, hPf z.1,
      Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e)] with x h1 h2 h3
    refine tripleEquiv.injective ?_
    rw [← tripleFormPart_apply, ← h2]
    show _ = kA x
    rw [← hTa, h1, h3]
    rfl
  refine ⟨⟨P a, mem_coclosedSlice.2 ?_⟩, ?_⟩
  · filter_upwards [hP a, hsol] with x h1 h2
    rw [linearizationSymbol_zero_apply] at h2
    have h3 := congrArg (fun p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => p.2.2) h2
    rw [h1]
    simpa using h3
  · filter_upwards [hP a, hsol, hval, hz0] with x h1 h2 h3 h4
    rw [linearizationSymbol_zero_apply] at h2
    show (((P a).1 x).1 = _) ∧ (∀ i, (((P a).1 x).2 i).1 = 0) ∧ _
    refine ⟨by rw [h1]; simp [h3], fun i => by rw [h1]; simp, ?_⟩
    rw [← congrArg (fun p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => p.2.1) h2]
    simp [h1, h4]

/-- The configuration of a reference frame with the spinor of a triple of a second one. -/
theorem exists_slice_of_spinor (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ σ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he') → coclosedSlice he,
      ∀ b, ∀ᵐ x ∂frameVolume e, ((σ b).1.1 x).1 = ((b.1 x).1.1, 0) ∧
        (∀ i, (((σ b).1.1 x).2 i).2 = 0) ∧
        ∀ i, ∑ k, frameMatrix he e' x i k • (((σ b).1.1 x).2 k).1 = ((b.1 x).2 i).1 := by
  obtain ⟨P, hP⟩ := exists_jetComp he' (((ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap 0) :
    ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ))
  obtain ⟨S, hS⟩ := exists_configurationTransport_forward he' he
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have hσ : ∀ b : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he'),
      ∀ᵐ x ∂frameVolume e, ((S (P b)).1 x).1 = ((b.1 x).1.1, 0) ∧
        (∀ i, (((S (P b)).1 x).2 i).2 = 0) ∧
        ∀ i, ∑ k, frameMatrix he e' x i k • (((S (P b)).1 x).2 k).1 = ((b.1 x).2 i).1 := fun b => by
    filter_upwards [hS (P b), hac (hP b)] with x h1 h2
    rw [h1, show (P b).1 x = _ from h2]
    refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · simp [transportJet, Prod.map, Pi.zero_def]
    · simp [transportJet, Prod.map, Pi.zero_def]
    · simp only [transportJet, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, frameMatrix_mul_frameMatrix he' he]
      simp
  have hmem : ∀ b, S (P b) ∈ coclosedSlice he := fun b => mem_coclosedSlice.2 (by
    filter_upwards [hσ b] with x hx
    simp [hx.1, hx.2.1])
  exact ⟨fun b => ⟨S (P b), hmem b⟩, hσ⟩

/-- **Weak solutions for spinors.**  A weak solution of the weighted Dirac equation of a second
frame is a spinor of class `L²_1` and a solution. -/
theorem exists_spinor_of_weakSlice (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u' : (x : M) → TangentSpace I x}
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (y z : Lp TripleSpace 2 (frameVolume e))
    (hw : ∀ s : coclosedSlice he, (∀ᵐ x ∂frameVolume e, (s.1.1 x).1.2 = 0 ∧
        ∀ i, ((s.1.1 x).2 i).2 = 0) →
      ∫ x, ⟪y x, tripleEquiv (frameRatio he e' x • dirac he' u' x 0 (s.1.1 x).1.1
          (fun i => ∑ k, frameMatrix he e' x i k • ((s.1.1 x).2 k).1), 0, 0)⟫ ∂frameVolume e =
        ∫ x, ⟪z x, tripleEquiv ((s.1.1 x).1.1, 0, 0)⟫ ∂frameVolume e) :
    ∃ s : coclosedSlice he, ∀ᵐ x ∂frameVolume e,
      (s.1.1 x).1 = ((tripleEquiv.symm (y x)).1, 0) ∧ (∀ i, ((s.1.1 x).2 i).2 = 0) ∧
      frameRatio he e' x • dirac he' u' x 0 (s.1.1 x).1.1
          (fun i => ∑ k, frameMatrix he e' x i k • ((s.1.1 x).2 k).1) =
        (tripleEquiv.symm (z x)).1 := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, frameRatio he e' x ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range (contMDiff_frameRatio he he').continuous).bddAbove
    exact ⟨R, fun x => hR ⟨x, rfl⟩⟩
  have hν : frameVolume e' ≤ R.toNNReal • frameVolume e := by
    rw [frameVolume_eq_withDensity_frameRatio he he']
    refine (withDensity_mono (g := fun _ => (R.toNNReal : ℝ≥0∞))
      (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
    · exact ENNReal.ofReal_le_ofReal (hR x)
    · rw [withDensity_const]
      rfl
  have hρ : ∀ x, frameRatio he e' x ≠ 0 := fun x =>
    inv_ne_zero (abs_ne_zero.2 (isUnit_det_frameMatrix he he' x).ne_zero)
  obtain ⟨S₁, hS₁⟩ := exists_transportLp hν (A := fun _ : M => tripleSpinorPart) continuous_const
  obtain ⟨S₂, hS₂⟩ := exists_transportLp hν
    (A := fun x : M => (frameRatio he e' x)⁻¹ • tripleSpinorPart)
    (((contMDiff_frameRatio he he').continuous.inv₀ hρ).smul continuous_const)
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have hac' := frameVolume_absolutelyContinuous_of_frames he he'
  obtain ⟨σ, hσ⟩ := exists_slice_of_spinor he he'
  have hweak : ∀ b, ⟪S₁ y, linearizationL hE he' hu' 0 b⟫ = ⟪S₂ z, tripleIncl he' b⟫ := by
    intro b
    have h := hw (σ b) (by
      filter_upwards [hσ b] with x hx
      exact ⟨congrArg Prod.snd hx.1, hx.2.1⟩)
    rw [L2.inner_def, L2.inner_def, integral_frameVolume_eq_integral_frameRatio_smul he he',
      integral_frameVolume_eq_integral_frameRatio_smul he he']
    refine Eq.trans ?_ (h.trans ?_) <;> refine integral_congr_ae ?_
    · filter_upwards [hac (hS₁ y), hac (coeFn_linearizationL hE he' hu' 0 b),
        hac (Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e')), hσ b] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4.1, funext h4.2.2, tripleSpinorPart_apply]
      simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, linearizationSymbol_zero_apply]
      obtain ⟨v, hv⟩ := tripleEquiv.surjective (y x)
      simp only [← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0, smul_eq_mul]
      simp [spinorInner, dotProduct, Fin.sum_univ_three]
    · filter_upwards [hac (hS₂ z), hac (coeFn_tripleIncl he' b), hσ b] with x h1 h2 h3
      rw [h1, h2, h3.1, smul_apply, tripleSpinorPart_apply, real_inner_smul_left, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (hρ x), one_mul]
      obtain ⟨v, hv⟩ := tripleEquiv.surjective (z x)
      simp only [← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0]
      simp [spinorInner, dotProduct]
  obtain ⟨a, ha, hTa⟩ := exists_tripleIncl_eq_of_weakSolution hE he' hu' (S₁ y) (S₂ z) hweak
  refine ⟨σ a, ?_⟩
  filter_upwards [hσ a, hac (coeFn_tripleIncl he' a), hac (hS₁ y), hac (hS₂ z),
    hac (coeFn_linearizationL hE he' hu' 0 a),
    hac (Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e'))] with x h1 h2 h3 h4 h5 h6
  rw [ha, h3, tripleSpinorPart_apply] at h2
  have hψ : (a.1 x).1.1 = (tripleEquiv.symm (y x)).1 :=
    (congrArg Prod.fst (tripleEquiv.injective h2)).symm
  refine ⟨by rw [h1.1, hψ], h1.2.1, ?_⟩
  rw [hTa, h4, h6] at h5
  have h7 := congrArg (fun q => (tripleEquiv.symm q).1) h5
  simp only [smul_apply, map_smul, Prod.smul_fst, tripleSpinorPart_apply,
    ContinuousLinearEquiv.symm_apply_apply, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
    linearizationSymbol_zero_apply] at h7
  show frameRatio he e' x • dirac he' u' x 0 ((σ a).1.1 x).1.1
    (fun i => ∑ k, frameMatrix he e' x i k • (((σ a).1.1 x).2 k).1) = _
  rw [h1.1, funext h1.2.2, ← h7, smul_smul, mul_inv_cancel₀ (hρ x), one_smul]

end SeibergWitten
