/-
Flows of linearised operators on manifolds with ends do not change under rotations of the frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndParity
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.TurnedFactor
import Canon.Lemmas.SeibergWitten.FrameRotation.BoundedJets
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.Invariance.Sign.JetTransportSupport
import Canon.Lemmas.SeibergWitten.TurnDefect.Covariance
import Canon.Lemmas.SpectralFlow.SpectralGap.Intertwined
import Canon.Lemmas.SpectralFlow.SpectralGap.PathFlow

/-!
# The flow in a rotated frame

Let two frames of a sigma compact manifold differ by a rotation at every point and have bounded
structure functions.  The rotation makes triples of class `L²` and `L²_1` correspond and carries
the linearised operator at a configuration, with a term of order zero, to that at the rotated
configuration with the rotated term.  So the gaps and kernels of such operators correspond and
the flows along paths of them are equal, in particular along segments.

## Main results

* `SeibergWitten.Cylinder.exists_rotationEquiv`: the two linear equivalences.
* `SeibergWitten.Cylinder.segmentFlow_rotation`: the invariance.
* `SeibergWitten.Cylinder.gapResolvent_rotation`: the gaps and kernels.
* `SeibergWitten.Cylinder.perturbedSegment_rotation`: all three for segments.
* `SeibergWitten.Cylinder.defectTerm_tripleRotation`,
  `SeibergWitten.Cylinder.tripleScale_tripleRotation`: rotated terms of order zero.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A rotation of Euclidean triples keeps the norm. -/
private theorem norm_tripleConj_tripleRotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (p : TripleSpace) : ‖tripleConj (tripleRotation A) p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, tripleConj_apply, inner_tripleRotation]
  simp [tripleRotation_apply, rotTriple_rotTriple_of_mul_eq_one (mul_eq_one_comm.mp hA)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u : (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- The rotation of square integrable triples as a linear map. -/
private theorem exists_rotationLp (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) :
    ∃ T : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e'),
      ∀ G, T G =ᵐ[frameVolume e'] fun x =>
        tripleConj (tripleRotation (frameMatrix he e' x)) (G x) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine exists_transportLp_of_norm_le (C := 1)
    (by rw [one_smul, frameVolume_eq_of_det_eq_one he he' hdet])
    (continuous_const.clm_comp ((contMDiff_tripleRotation he he').continuous.clm_comp
      continuous_const)) (c := 1) fun x => ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [norm_tripleConj_tripleRotation (hA x), one_mul]

/-- The rotation of jets of class `L²_1` as a linear map. -/
private theorem exists_rotationJets (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N') :
    ∃ T : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ he'),
      ∀ J, ∀ᵐ x ∂frameVolume e',
        ((T J).1 x).1 = tripleRotation (frameMatrix he e' x) (J.1 x).1 ∧
          (T J).1 x = rotatedTripleJet he e' x (J.1 x) := by
  choose F hF using fun J : ↥(frameSobolevJets V₈ he) =>
    exists_frameSobolevJets_rotatedTripleJet_of_bounded he he' hA hdet hN hN' J
  have hF1 : ∀ J, ∀ᵐ x ∂frameVolume e',
      ((F J).1 x).1 = tripleRotation (frameMatrix he e' x) (J.1 x).1 := fun J => by
    filter_upwards [hF J] with x hx
    rw [hx]
    rfl
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  refine ⟨
    { toFun := F
      map_add' := fun J K => sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ ?_)
      map_smul' := fun c J => sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ ?_) },
    fun J => (hF1 J).and (hF J)⟩
  · filter_upwards [Lp.coeFn_sub (F (J + K)).1 (F J + F K).1, Lp.coeFn_add (F J).1 (F K).1,
      hF1 (J + K), hF1 J, hF1 K, hac.ae_le (Lp.coeFn_add J.1 K.1)] with x h1 h2 h3 h4 h5 h6
    rw [show (F (J + K) - (F J + F K)).1 x = _ from h1, Pi.sub_apply,
      show (F J + F K).1 x = _ from h2, Pi.add_apply, Prod.fst_sub, Prod.fst_add, h3, h4, h5,
      show (J + K).1 x = _ from h6, Pi.add_apply, Prod.fst_add, map_add, sub_self]
  · filter_upwards [Lp.coeFn_sub (F (c • J)).1 (c • F J).1, Lp.coeFn_smul c (F J).1,
      hF1 (c • J), hF1 J, hac.ae_le (Lp.coeFn_smul c J.1)] with x h1 h2 h3 h4 h6
    rw [RingHom.id_apply, show (F (c • J) - c • F J).1 x = _ from h1, Pi.sub_apply,
      show (c • F J).1 x = _ from h2, Pi.smul_apply, Prod.fst_sub, Prod.smul_fst, h3, h4,
      show (c • J).1 x = _ from h6, Pi.smul_apply, Prod.smul_fst, map_smul, sub_self]

/-- **The rotation makes triples of class `L²` and `L²_1` correspond.** -/
theorem exists_rotationEquiv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N') :
    ∃ (U : Lp TripleSpace 2 (frameVolume e) ≃ₗ[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (V : ↥(frameSobolevJets V₈ he) ≃ₗ[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ G, U G =ᵐ[frameVolume e'] fun x =>
        tripleConj (tripleRotation (frameMatrix he e' x)) (G x)) ∧
      (∀ J, ∀ᵐ x ∂frameVolume e', (V J).1 x = rotatedTripleJet he e' x (J.1 x)) ∧
      ∀ J, tripleIncl he' (V J) = U (tripleIncl he J) := by
  have htr : ∀ x, frameMatrix he' e x = (frameMatrix he e' x)ᵀ := fun x =>
    frameMatrix_eq_transpose he he' (hA x)
  have hA' := frameMatrix_mul_transpose_symm he he' hA
  have hdet' : ∀ x, (frameMatrix he' e x).det = 1 := fun x => by
    rw [htr, Matrix.det_transpose, hdet]
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  obtain ⟨U₀, hU₀⟩ := exists_rotationLp he he' hA hdet
  obtain ⟨U₁, hU₁⟩ := exists_rotationLp he' he hA' hdet'
  obtain ⟨V₀, hV₀⟩ := exists_rotationJets he he' hA hdet hN hN'
  obtain ⟨V₁, hV₁⟩ := exists_rotationJets he' he hA' hdet' hN' hN
  have hl : ∀ x v, tripleRotation (frameMatrix he' e x) (tripleRotation (frameMatrix he e' x) v) =
      v := fun x v => by
    rw [tripleRotation_apply, tripleRotation_apply, htr,
      rotTriple_rotTriple_of_mul_eq_one (mul_eq_one_comm.mp (hA x))]
  have hr : ∀ x v, tripleRotation (frameMatrix he e' x) (tripleRotation (frameMatrix he' e x) v) =
      v := fun x v => by
    rw [tripleRotation_apply, tripleRotation_apply, htr, rotTriple_rotTriple_of_mul_eq_one (hA x)]
  have h1 : U₀.toLinearMap ∘ₗ U₁.toLinearMap = LinearMap.id := LinearMap.ext fun G => Lp.ext <| by
    filter_upwards [hU₀ (U₁ G), hac.ae_le (hU₁ G)] with x ha hb
    show U₀ (U₁ G) x = G x
    rw [ha, hb]
    simp [hr]
  have h2 : U₁.toLinearMap ∘ₗ U₀.toLinearMap = LinearMap.id := LinearMap.ext fun G => Lp.ext <| by
    filter_upwards [hU₁ (U₀ G), hac'.ae_le (hU₀ G)] with x ha hb
    show U₁ (U₀ G) x = G x
    rw [ha, hb]
    simp [hl]
  have h3 : V₀ ∘ₗ V₁ = LinearMap.id := LinearMap.ext fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
      filter_upwards [Lp.coeFn_sub (V₀ (V₁ J)).1 J.1, hV₀ (V₁ J), hac.ae_le (hV₁ J)]
        with x ha hb hc
      rw [show ((V₀ ∘ₗ V₁) J - LinearMap.id J).1 x = _ from ha, Pi.sub_apply, Prod.fst_sub, hb.1,
        hc.1, hr, sub_self])
  have h4 : V₁ ∘ₗ V₀ = LinearMap.id := LinearMap.ext fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ (by
      filter_upwards [Lp.coeFn_sub (V₁ (V₀ J)).1 J.1, hV₁ (V₀ J), hac'.ae_le (hV₀ J)]
        with x ha hb hc
      rw [show ((V₁ ∘ₗ V₀) J - LinearMap.id J).1 x = _ from ha, Pi.sub_apply, Prod.fst_sub, hb.1,
        hc.1, hl, sub_self])
  refine ⟨LinearEquiv.ofLinearMap U₀.toLinearMap U₁.toLinearMap h1 h2,
    LinearEquiv.ofLinearMap V₀ V₁ h3 h4, hU₀, fun J => (hV₀ J).mono fun x hx => hx.2,
    fun J => Lp.ext ?_⟩
  show tripleIncl he' (V₀ J) =ᵐ[frameVolume e'] U₀ (tripleIncl he J)
  filter_upwards [coeFn_tripleIncl he' (V₀ J), hV₀ J, hU₀ (tripleIncl he J),
    hac.ae_le (coeFn_tripleIncl he J)] with x ha hb hc hd
  rw [ha, hb.1, hc, hd]
  simp

/-- The rotations intertwine the operators. -/
private theorem rotation_intertwines
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U : Lp TripleSpace 2 (frameVolume e) ≃ₗ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {V : ↥(frameSobolevJets V₈ he) ≃ₗ[ℝ] ↥(frameSobolevJets V₈ he')}
    (hU : ∀ G, U G =ᵐ[frameVolume e'] fun x =>
      tripleConj (tripleRotation (frameMatrix he e' x)) (G x))
    (hV : ∀ J, ∀ᵐ x ∂frameVolume e', (V J).1 x = rotatedTripleJet he e' x (J.1 x))
    (hUV : ∀ J, tripleIncl he' (V J) = U (tripleIncl he J)) {c c' : M → C₇}
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hc' : MemLp (linearizationField he' u c') ∞ (frameVolume e'))
    (hcc : ∀ x, c' x = (rotQ (frameMatrix he e' x) (c x).1,
      fun m => ∑ n, frameMatrix he e' x m n * ((c x).2 n - frameRotationForm he e' u n x)))
    {A A' : M → TripleSpace →L[ℝ] TripleSpace}
    (hAm : MemLp A ∞ (frameVolume e)) (hAm' : MemLp A' ∞ (frameVolume e'))
    (hAA : ∀ x p, A' x (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
      tripleConj (tripleRotation (frameMatrix he e' x)) (A x p))
    (J : ↥(frameSobolevJets V₈ he)) :
    (boundedLinearization he' u c' hc' + fieldMulL (frameVolume e') A' hAm' ∘L tripleIncl he')
        (V J) =
      U ((boundedLinearization he u c hc + fieldMulL (frameVolume e) A hAm ∘L tripleIncl he)
        J) := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, map_add]
  congr 1
  · refine Lp.ext ?_
    filter_upwards [coeFn_boundedLinearization hc' (V J), hV J,
      hU (boundedLinearization he u c hc J),
      hac.ae_le (coeFn_boundedLinearization hc J)] with x h1 h2 h3 h4
    rw [h1, h3, h4, h2, hcc x, linearizationSymbol_rotatedTripleJet he he' hA hdet hu.1 hu.2 x]
    simp [tripleRotation_apply]
  · refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hAm' (tripleIncl he' (V J)),
      hU (fieldMulL (frameVolume e) A hAm (tripleIncl he J)),
      hac.ae_le (coeFn_fieldMulL hAm (tripleIncl he J)),
      hU (tripleIncl he J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, hUV J, h4, hAA]

omit [T2Space M] in
/-- The rotation of square integrable triples keeps the norm. -/
private theorem norm_rotation (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (he' : IsLocalFrameOn I E ∞ e' univ)
    {U : Lp TripleSpace 2 (frameVolume e) ≃ₗ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hU : ∀ G, U G =ᵐ[frameVolume e'] fun x =>
      tripleConj (tripleRotation (frameMatrix he e' x)) (G x))
    (G : Lp TripleSpace 2 (frameVolume e)) : ‖U G‖ = ‖G‖ := by
  have h1 : eLpNorm (U G : M → TripleSpace) 2 (frameVolume e') =
      eLpNorm (G : M → TripleSpace) 2 (frameVolume e') :=
    eLpNorm_congr_norm_ae (g := (G : M → TripleSpace))
      ((hU G).mono fun x hx => by
        rw [hx, norm_tripleConj_tripleRotation (hA x)])
  rw [Lp.norm_def, Lp.norm_def, h1, frameVolume_eq_of_det_eq_one he he' hdet]

/-- **A rotation of the frame carries gaps and kernels.** -/
theorem gapResolvent_rotation (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N')
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c c' : M → C₇} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hc' : MemLp (linearizationField he' u c') ∞ (frameVolume e'))
    (hcc : ∀ x, c' x = (rotQ (frameMatrix he e' x) (c x).1,
      fun m => ∑ n, frameMatrix he e' x m n * ((c x).2 n - frameRotationForm he e' u n x)))
    {A A' : M → TripleSpace →L[ℝ] TripleSpace}
    (hAm : MemLp A ∞ (frameVolume e)) (hAm' : MemLp A' ∞ (frameVolume e'))
    (hAA : ∀ x p, A' x (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
      tripleConj (tripleRotation (frameMatrix he e' x)) (A x p))
    {d : ℝ} (h : SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u c hc + fieldMulL (frameVolume e) A hAm ∘L tripleIncl he) d) :
    SpectralFlow.GapResolvent (tripleIncl he')
        (boundedLinearization he' u c' hc' + fieldMulL (frameVolume e') A' hAm' ∘L tripleIncl he')
        d ∧
      (Function.Injective
          (boundedLinearization he u c hc + fieldMulL (frameVolume e) A hAm ∘L tripleIncl he) →
        Function.Injective (boundedLinearization he' u c' hc' +
          fieldMulL (frameVolume e') A' hAm' ∘L tripleIncl he')) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_rotationEquiv he he' hA hdet hN hN'
  have hT := rotation_intertwines hA hdet hu hU hV hUV hc hc' hcc hAm hAm' hAA
  refine ⟨h.of_intertwined ⟨U, norm_rotation hA hdet he' hU⟩ V hUV hT, fun hi a' b' hab => ?_⟩
  obtain ⟨a, rfl⟩ := V.surjective a'
  obtain ⟨b, rfl⟩ := V.surjective b'
  rw [hT, hT] at hab
  rw [hi (U.injective hab)]

/-- **The flow along a path does not change under a rotation of the frame.** -/
theorem segmentFlow_rotation (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N')
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c c' : ℝ → M → C₇}
    (hc : ∀ s, MemLp (linearizationField he u (c s)) ∞ (frameVolume e))
    (hc' : ∀ s, MemLp (linearizationField he' u (c' s)) ∞ (frameVolume e'))
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, c' s x = (rotQ (frameMatrix he e' x) (c s x).1,
      fun m => ∑ n, frameMatrix he e' x m n * ((c s x).2 n - frameRotationForm he e' u n x)))
    {A A' : ℝ → M → TripleSpace →L[ℝ] TripleSpace}
    (hAm : ∀ s, MemLp (A s) ∞ (frameVolume e)) (hAm' : ∀ s, MemLp (A' s) ∞ (frameVolume e'))
    (hAA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x p,
      A' s x (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
        tripleConj (tripleRotation (frameMatrix he e' x)) (A s x p))
    {d : ℝ} (hd : 0 < d)
    (hS : ContinuousOn (fun s => boundedLinearization he u (c s) (hc s) +
      fieldMulL (frameVolume e) (A s) (hAm s) ∘L tripleIncl he) (Icc 0 1))
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hAm s) ∘L tripleIncl he) d) :
    SpectralFlow.segmentFlow (tripleIncl he') (fun s => boundedLinearization he' u (c' s) (hc' s) +
        fieldMulL (frameVolume e') (A' s) (hAm' s) ∘L tripleIncl he') 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he) (fun s => boundedLinearization he u (c s) (hc s) +
        fieldMulL (frameVolume e) (A s) (hAm s) ∘L tripleIncl he) 0 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_rotationEquiv he he' hA hdet hN hN'
  exact SpectralFlow.GapResolvent.segmentFlow_path_map hd hS hgap (injective_tripleIncl he') U V
    hUV fun s hs J => rotation_intertwines hA hdet hu hU hV hUV (hc s) (hc' s) (hcc s hs) (hAm s)
      (hAm' s) (hAA s hs) J

/-- The defect term in a rotated frame. -/
theorem defectTerm_tripleRotation (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) (x : M) (p : TripleSpace) :
    defectTerm he' (fun y => frameMatrix he e' y *ᵥ q y) x
        (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
      tripleConj (tripleRotation (frameMatrix he e' x)) (defectTerm he q x p) := by
  simp only [defectTerm, ContinuousLinearMap.comp_apply, tripleConj_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    scaleFunction_tripleRotation, turnDefect_tripleRotation he he' hA hdet hq (hq1 x)]

/-- The scalings of the function commute with rotations. -/
theorem tripleScale_tripleRotation (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (p : TripleSpace) :
    tripleScale c (tripleConj (tripleRotation A) p) =
      tripleConj (tripleRotation A) (tripleScale c p) := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  simp only [tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply, tripleScale_tripleEquiv,
    scaleFunction_tripleRotation]

/-- **Segments in a rotated frame**: with rotated configurations and a rotated term they have the
gap, no more kernel and the same flow. -/
theorem perturbedSegment_rotation
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {N N' : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hN' : ∀ x i j k, |structureFunction he' i j k x| ≤ N')
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {A A' : M → TripleSpace →L[ℝ] TripleSpace}
    (hAA : ∀ x p, A' x (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
      tripleConj (tripleRotation (frameMatrix he e' x)) (A x p)) {ρ f ρ' f' : M → C₇}
    (hρρ' : ∀ x, ρ' x = rotatedConfiguration he e' u (fun y => (ρ y).1) (fun y => (ρ y).2) x)
    (hff' : ∀ x, f' x = rotatedConfiguration he e' u (fun y => (f y).1) (fun y => (f y).2) x)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hD : MemLp A ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he' u ρ') ∞ (frameVolume e'))
    (hf' : MemLp (linearizationField he' u f') ∞ (frameVolume e'))
    (hD' : MemLp A' ∞ (frameVolume e')) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (perturbedSegment hρ hf hD s) d) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      SpectralFlow.GapResolvent (tripleIncl he') (perturbedSegment hρ' hf' hD' s) d ∧
        (Function.Injective (perturbedSegment hρ hf hD s) →
          Function.Injective (perturbedSegment hρ' hf' hD' s))) ∧
      SpectralFlow.segmentFlow (tripleIncl he') (perturbedSegment hρ' hf' hD') 0 1 =
        SpectralFlow.segmentFlow (tripleIncl he) (perturbedSegment hρ hf hD) 0 1 := by
  rw [funext fun s => (perturbed_lineMap hρ' hf' hD' s).symm,
    funext fun s => (perturbed_lineMap hρ hf hD s).symm]
  rw [funext fun s => (perturbed_lineMap hρ hf hD s).symm] at hgap
  have hcc : ∀ (s : ℝ) x, (1 - s) • ρ' x + s • f' x = (rotQ (frameMatrix he e' x)
      ((1 - s) • ρ x + s • f x).1, fun m => ∑ n, frameMatrix he e' x m n *
        (((1 - s) • ρ x + s • f x).2 n - frameRotationForm he e' u n x)) := fun s x => by
    rw [hρρ', hff']
    simp only [rotatedConfiguration, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, rotQ_add, rotQ_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hAs : ∀ (s : ℝ) x p,
      ((1 - s) • A' x) (tripleConj (tripleRotation (frameMatrix he e' x)) p) =
        tripleConj (tripleRotation (frameMatrix he e' x)) (((1 - s) • A x) p) := fun s x p => by
    rw [_root_.smul_apply, _root_.smul_apply, map_smul, hAA]
  refine ⟨fun s hs => gapResolvent_rotation hA hdet hN hN' hu _ _ (hcc s) _ _ (hAs s) (hgap s hs),
    segmentFlow_rotation (he := he) (he' := he') hA hdet hN hN' hu _ _ (fun s _ => hcc s)
      _ _ (fun s _ => hAs s) hd ?_ hgap⟩
  exact lineMap_continuous.continuousOn.congr fun s _ => perturbed_lineMap hρ hf hD s

end SeibergWitten.Cylinder

end
