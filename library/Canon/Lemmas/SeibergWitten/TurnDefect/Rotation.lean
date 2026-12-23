/-
The parity of the turn defect in a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.Covariance
import Canon.Lemmas.SeibergWitten.TurnDefect.FieldIndependence

/-!
# Rotated frames have one parity

The rotation of triples is an isometry of the square integrable triples of two frames which differ
by a rotation at every point.  It carries the operators on forms and functions with multiples of
the turn defect of a field to those of the rotated field, so both fields have one parity.

## Main results

* `SeibergWitten.turnParity_eq_of_rotation`: one parity.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding Matrix
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The rotation commutes with the projection to forms and functions. -/
private theorem formProj_tripleRotation (A : Matrix (Fin 3) (Fin 3) ℝ) (v : V₈) :
    tripleRotation A (formProj v) = formProj (tripleRotation A v) := by
  simp [tripleRotation_apply, rotTriple, rotQ_zero]

/-- The coupling to a form is not seen on forms and functions. -/
private theorem linearizationCross_formProj (n a : Fin 3 → ℝ) (v : V₈) :
    linearizationCross n (0, a) (formProj v) = 0 := by
  simp [linearizationCross_apply, linearizationCrossFun, quadraticPolar_im, spinorInner, clifford,
    spinorSMul, funext_iff]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The rotation of triples as an isometry, with its action on jets. -/
private theorem exists_rotationTransport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) :
    ∃ (W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ a, tripleIncl he' (WX a) = W (tripleIncl he a)) ∧
      (∀ y : Lp TripleSpace 2 (frameVolume e), W y =ᵐ[frameVolume e'] fun x =>
        tripleEquiv (tripleRotation (frameMatrix he e' x) (tripleEquiv.symm (y x)))) ∧
      ∀ a, ∀ᵐ x ∂frameVolume e', (WX a).1 x =
        jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x (a.1 x) := by
  have hinv : ∀ x (v : V₈), tripleRotation (frameMatrix he e' x)ᵀ
      (tripleRotation (frameMatrix he e' x) v) = v := fun x v => by
    rw [tripleRotation_apply, tripleRotation_apply,
      rotTriple_rotTriple_of_mul_eq_one (mul_eq_one_comm.mp (hA x))]
  obtain ⟨Φ, ΦX, hΦ, hΦX, hj⟩ := exists_tripleTransport he he'
    (B := fun x => tripleRotation (frameMatrix he e' x)) (contMDiff_tripleRotation he he')
    fun x v w h => by
      have := congrArg (tripleRotation (frameMatrix he e' x)ᵀ) h
      rwa [hinv, hinv] at this
  have hiso : ∀ y z, ⟪Φ y, Φ z⟫ = ⟪y, z⟫ := fun y z => by
    rw [L2.inner_def, L2.inner_def, integral_frameVolume_eq_integral_frameRatio_smul he he']
    refine integral_congr_ae ?_
    have hac := frameVolume_absolutelyContinuous_of_frames he' he
    filter_upwards [hac.ae_le (hΦ y), hac.ae_le (hΦ z)] with x h1 h2
    rw [h1, h2, tripleConj_apply, tripleConj_apply, inner_tripleRotation, hinv,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [frameRatio, hdet x]
  exact ⟨Φ.toLinearEquiv.isometryOfInner hiso, ΦX, hj, fun y => hΦ y, hΦX⟩

/-- On forms and functions the rotation carries the operators to those of the rotated field. -/
private theorem defectFamily_rotation (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q q' : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hqq' : ∀ x, q' x = frameMatrix he e' x *ᵥ q x)
    {W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hW : ∀ y : Lp TripleSpace 2 (frameVolume e), W y =ᵐ[frameVolume e'] fun x =>
      tripleEquiv (tripleRotation (frameMatrix he e' x) (tripleEquiv.symm (y x))))
    (hWX : ∀ a, ∀ᵐ x ∂frameVolume e', (WX a).1 x =
      jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x (a.1 x))
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i)))
    (s : ℝ) (a : ↥(frameSobolevJets V₈ he)) :
    defectFamily hE he' hu hq' (0, s) (WX (PX a)) = W (defectFamily hE he hu hq (0, s) (PX a)) := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  refine Lp.ext ?_
  filter_upwards [coeFn_defectFamily_zero hE he' hu hq' s (WX (PX a)),
    hW (defectFamily hE he hu hq (0, s) (PX a)),
    hac.ae_le (coeFn_defectFamily_zero hE he hu hq s (PX a)), hWX (PX a), hac.ae_le (hPX a)]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  have hsym : ∀ J : V₈ × (Fin 3 → V₈), linearizationSymbol he' u x 0 0
      (jetTransportAt he e' (fun y => tripleRotation (frameMatrix he e' y)) x J) =
      tripleRotation (frameMatrix he e' x)
        (linearizationSymbol he u x 0 (fun n => frameRotationForm he e' u n x) J) := fun J => by
    have h := linearizationSymbol_rotatedTripleJet he he' hA hdet hu.1 hu.2 x 0
      (fun n => frameRotationForm he e' u n x) J
    rw [rotQ_zero, ← jetTransportAt_tripleRotation he he' hA] at h
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
    exact h
  have hd : ∀ v, turnDefect he' q' x (tripleRotation (frameMatrix he e' x) v) =
      tripleRotation (frameMatrix he e' x) (turnDefect he q x v) := fun v => by
    rw [funext hqq']
    exact turnDefect_tripleRotation he he' hA hdet hq (hq1 x) v
  rw [hsym, linearizationSymbol_eq_add_cross, linearizationCross_formProj, add_zero]
  simp only [jetTransportAt, scaleFunction_tripleRotation, hd, map_add, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **A rotation of the frame does not change the parity** of the rotated field. -/
theorem turnParity_eq_of_rotation (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {q q' : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hqq' : ∀ x, q' x = frameMatrix he e' x *ᵥ q x) :
    turnParity hE he hu hq = turnParity hE he' hu' hq' := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have hq'1 : ∀ x, q' x ⬝ᵥ q' x = 1 := fun x => by
    rw [hqq', dotProduct_mulVec_mulVec (mul_eq_one_comm.mp (hA x)), hq1]
  rw [turnParity_eq_of_field hE he' hu' hu hq' hq'1]
  obtain ⟨W, WX, hWj, hW, hWX⟩ := exists_rotationTransport he he' hA hdet
  obtain ⟨PX, hjP, hPX⟩ := exists_jetProj he formProj
  obtain ⟨PX', hjP', hPX'⟩ := exists_jetProj he' formProj
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hWP : ∀ y, W (tripleProj (frameVolume e) formProj y) =
      tripleProj (frameVolume e') formProj (W y) := fun y => by
    refine Lp.ext ?_
    filter_upwards [hW (tripleProj (frameVolume e) formProj y),
      hac.ae_le (coeFn_tripleProj (frameVolume e) formProj y),
      coeFn_tripleProj (frameVolume e') formProj (W y), hW y] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, formProj_tripleRotation]
  have hWXP : ∀ a, WX (PX a) = PX' (WX a) := fun a =>
    injective_tripleIncl he' (by rw [hWj, hjP, hWP, ← hWj, hjP'])
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      T = fun s => defectFamily hE he hu hq (0, s) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ → ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e'),
      T' = fun s => defectFamily hE he' hu hq' (0, s) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      S = fun s => congruence (T' s) (W : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
        (WX : _ →L[ℝ] ↥(frameSobolevJets V₈ he')) := ⟨_, rfl⟩
  have hSW : ∀ s a, W (S s a) = T' s (WX a) := fun s a => by
    simp [hS, congruence, LinearIsometryEquiv.adjoint_eq_symm]
  have hT'c : ContinuousOn T' univ := by
    rw [hT']
    exact ((continuous_defectFamily hE he' hu hq').comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hTc : ContinuousOn T univ := by
    rw [hT]
    exact ((continuous_defectFamily hE he hu hq).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hT'cr : ∀ s ∈ univ, SpectralFlow.CompactResolvent (tripleIncl he') (T' s) := fun s _ => by
    rw [hT']
    exact compactResolvent_defectFamily hE he' hu hq' hq'1 (0, s)
  have hSc : ContinuousOn S univ := by
    rw [hS]
    exact hT'c.congruence continuousOn_const continuousOn_const
  have hScr : ∀ s ∈ univ, SpectralFlow.CompactResolvent (tripleIncl he) (S s) := fun s hs => by
    rw [hS]
    exact compactResolvent_congruence (hT'cr s hs) W.toContinuousLinearEquiv WX hWj
  have hTcr : ∀ s ∈ univ, SpectralFlow.CompactResolvent (tripleIncl he) (T s) := fun s _ => by
    rw [hT]
    exact compactResolvent_defectFamily hE he hu hq hq1 (0, s)
  have hflow : turnParity hE he hu hq =
      (SpectralFlow.segmentFlow (tripleIncl he) T 0 1).negOnePow ∧
      turnParity hE he' hu hq' = (SpectralFlow.segmentFlow (tripleIncl he') T' 0 1).negOnePow := by
    constructor <;> refine congrArg Int.negOnePow (SpectralFlow.segmentFlow_congr _ fun t => ?_) <;>
      simp [hT, hT', AffineMap.lineMap_apply_module]
  have hSflow : SpectralFlow.segmentFlow (tripleIncl he) S 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he') T' 0 1 := by
    rw [hS]
    exact SpectralFlow.CompactResolvent.segmentFlow_congruence_isometry convex_univ hT'c hT'cr W WX
      hWj trivial trivial
  rw [hflow.1, hflow.2, ← hSflow]
  refine congrArg Int.negOnePow (segmentFlow_eq_of_reducing (tripleProj (frameVolume e) formProj)
    PX (tripleProj_tripleProj _ fun w => by simp)
    (inner_tripleProj _ fun v w => by simp [inner_tripleEquiv 0, spinorInner]) hjP convex_univ hTc
    hTcr hScr (fun s _ a => ?_) (fun s _ a => ?_) (fun s _ a => ?_) trivial trivial
    (fun s _ a => ?_) fun s _ a => ?_)
  · simp only [hT]
    exact defectFamily_formProj hE he hu hu hq hPX s a
  · refine W.injective ?_
    simp only [hWP, hSW, hWXP, hT']
    exact defectFamily_formProj hE he' hu hu hq' hPX' s _
  · refine W.injective ?_
    simp only [hSW, hT, hT']
    exact (defectFamily_rotation hE he he' hA hdet hu hq hq' hq1 hqq' hW hWX hPX s a).symm
  · simp only [hT]
    exact defectFamily_sub_formProj hE he hu hq hPX s a
  · refine W.injective ?_
    simp only [hSW, map_sub WX, hWXP, hT']
    exact defectFamily_sub_formProj hE he' hu hq' hPX' s _

end SeibergWitten

end
