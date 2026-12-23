/-
The flow of the identity of the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.CrossingModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RotationTerm
import Canon.Lemmas.Manifold.FrameDiracType.Smooth

/-!
# The flow of the identity of the three-sphere

For the identity `q` of the three-sphere the operator `T` of Dirac type goes to `T + K`, `K` the
constant map `R`.  The constants are the kernel, `T - 1` is bounded below by two off them and
`‖(K - 1) v‖ = 2 ‖v‖`, so the flow is the number of constants with `R v = 3 v`, which is four.

## Main results

* `FarTopology.InstantonClosed.leftFlow_unitQuaternion`: the flow is four.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed SpectralFlow SpectralFlow.CompactResolvent

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {σ : Fin 3 → F →L[ℝ] F}

omit [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
/-- The operator of a frame without divergences. -/
theorem diracFun_one_of_frameDivergence_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (hdiv : ∀ i x, frameDivergence he i x = 0) (φ : M → F) (x : M) :
    diracFun he σ (fun _ : M => (1 : Matrix (Fin 3) (Fin 3) ℝ)) φ x =
      ∑ a, σ a (frameDeriv e a φ x) := by
  simp [diracFun, diracAt_apply, halfDivergence, hdiv, frameDeriv_fun_const, Matrix.one_apply]

/-- An eigenvector of the operator of a frame without divergences is smooth. -/
theorem exists_smooth_eigenfunction (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hdiv : ∀ i x, frameDivergence he i x = 0) {b : ↥(frameSobolevJets F he)} {μ : ℝ}
    (hb : diracL he σ _ (isFrameChange_one (M := M)) b = μ • SeibergWitten.jetValue he F b) :
    ∃ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ ∧
      SeibergWitten.jetValue he F b =ᵐ[frameVolume e] φ ∧
      ∀ x, ∑ a, σ a (frameDeriv e a φ x) = μ • φ x := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have := isOpenPosMeasure_frameVolume he
  set h := SeibergWitten.jetValue he F b with hh
  have hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ →
      ∫ x, (⟪h x, ∑ a, σ a (frameDeriv e a φ x)⟫ +
        ⟪((-μ) • ContinuousLinearMap.id ℝ F) (h x), φ x⟫) ∂frameVolume e =
      ∫ x, ⟪(0 : F), φ x⟫ ∂frameVolume e := fun φ hφ _ => by
    have h1 : ⟪h, diracL he σ _ (isFrameChange_one (M := M)) (smoothJet he ⟨φ, hφ⟩)⟫ -
        μ * ⟪h, SeibergWitten.jetValue he F (smoothJet he ⟨φ, hφ⟩)⟫ = 0 := by
      rw [hh, ← inner_diracL hσ he, hb, real_inner_smul_left, sub_self]
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_sub
      (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul μ)] at h1
    simp only [inner_zero_left, integral_zero]
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_smoothJet he ⟨φ, hφ⟩,
      coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one ⟨φ, hφ⟩] with x e1 e2
    rw [e1, e2, diracFun_one_of_frameDivergence_eq_zero he hdiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, neg_mul,
      sub_eq_add_neg]
  obtain ⟨φ, hφ, hbφ⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he hσ.skew
    hσ.clifford (contMDiff_const (c := (-μ) • ContinuousLinearMap.id ℝ F)) (Lp.memLp h)
    contMDiff_const hweak
  refine ⟨φ, hφ, hbφ, ?_⟩
  have hjet : smoothJet he ⟨φ, hφ⟩ = b :=
    SeibergWitten.injective_jetValue he (Lp.ext ((coeFn_smoothJet he _).trans hbφ.symm))
  refine congrFun ((Continuous.ae_eq_iff_eq (frameVolume e) ?_ (hφ.continuous.const_smul μ)).1 ?_)
  · exact continuous_finsetSum _ fun a _ => (σ a).continuous.comp
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he a).continuous hφ (by simp))
  · have h2 := coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one ⟨φ, hφ⟩
    rw [hjet, hb] at h2
    filter_upwards [h2, Lp.coeFn_smul μ h, hbφ] with x e1 e2 e3
    rw [← diracFun_one_of_frameDivergence_eq_zero he hdiv, ← e1, e2, Pi.smul_apply, e3]
    rfl

end Smooth

/-- The constant functions of the three-sphere. -/
def constants : Submodule ℝ (Lp PairSpace 2 (frameVolume sphereModel.toFun)) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  LinearMap.range (Lp.constL 2 (frameVolume sphereModel.toFun) ℝ : PairSpace →L[ℝ] (Lp PairSpace 2
    (frameVolume sphereModel.toFun))).toLinearMap

instance : FiniteDimensional ℝ constants :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  LinearMap.finiteDimensional_range _

/-- The constant function of a vector. -/
theorem exists_jet_of_mem_constants {v : Lp PairSpace 2 (frameVolume sphereModel.toFun)}
    (hv : v ∈ constants) :
    ∃ b, SeibergWitten.jetValue sphereModel.isFrame PairSpace b = v ∧
      diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one b = 0 ∧
      ∃ c : PairSpace,
        (v : RoundThree → PairSpace) =ᵐ[frameVolume sphereModel.toFun] fun _ => c := by
  have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hv
  have hc : ((Lp.constL 2 (frameVolume sphereModel.toFun) ℝ :
      PairSpace →L[ℝ] Lp PairSpace 2 (frameVolume sphereModel.toFun)) c : RoundThree → PairSpace)
        =ᵐ[frameVolume sphereModel.toFun] fun _ => c :=
    Lp.coeFn_const ..
  refine ⟨smoothJet sphereModel.isFrame ⟨fun _ => c, contMDiff_const⟩,
    Lp.ext ((coeFn_smoothJet sphereModel.isFrame _).trans hc.symm), Lp.ext ?_, c, hc⟩
  filter_upwards [coeFn_diracL_smoothJet (σ := hessianSymbol) sphereModel.isFrame
    isFrameChange_one ⟨fun _ : RoundThree => c, contMDiff_const⟩, Lp.coeFn_zero PairSpace 2
      (frameVolume sphereModel.toFun)]
    with p h1 h2
  rw [h1, h2]
  simp [diracFun_one_of_frameDivergence_eq_zero sphereModel.isFrame frameDivergence_sphereModel,
    frameDeriv_fun_const]

/-- The operator takes values orthogonal to the constants. -/
theorem diracL_mem_orthogonal (a : ↥(frameSobolevJets PairSpace sphereModel.isFrame)) :
    diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one a ∈ constantsᗮ :=
  fun v hv => by
  obtain ⟨b, rfl, hb, -⟩ := exists_jet_of_mem_constants hv
  rw [← inner_diracL isCliffordSystem_hessianSymbol sphereModel.isFrame, hb, inner_zero_left]

/-- An eigenvalue with an eigenvector of mean zero has distance at least two from one. -/
theorem two_le_of_eigen {b : ↥(frameSobolevJets PairSpace sphereModel.isFrame)} {μ : ℝ}
    (hb : b ≠ 0)
    (hTb : diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one b =
      μ • SeibergWitten.jetValue sphereModel.isFrame PairSpace b)
    (hC : SeibergWitten.jetValue sphereModel.isFrame PairSpace b ∈ constantsᗮ) :
    2 ≤ |μ - 1| := by
  have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  have hopen := isOpenPosMeasure_frameVolume sphereModel.isFrame
  have hcr := compactResolvent_diracL isCliffordSystem_hessianSymbol sphereModel.isFrame
    (isFrameChange_one (M := RoundThree))
  obtain ⟨φ, hφ, hbφ, hD⟩ := exists_smooth_eigenfunction isCliffordSystem_hessianSymbol
    sphereModel.isFrame frameDivergence_sphereModel hTb
  refine two_le_abs_sub_one hφ hD (fun c => ?_) ?_
  · have h1 := hC _ (LinearMap.mem_range_self
      (Lp.constL 2 (frameVolume sphereModel.toFun) ℝ : PairSpace →L[ℝ] (Lp PairSpace 2 (frameVolume
        sphereModel.toFun))).toLinearMap c)
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := (frameVolume sphereModel.toFun)) c, hbφ] with p
      e1 e2
    rw [← e2]
    exact congrArg (fun z => ⟪z, (SeibergWitten.jetValue sphereModel.isFrame PairSpace) b p⟫)
      e1.symm
  · have h1 : (0 : ℝ) < ⟪(SeibergWitten.jetValue sphereModel.isFrame PairSpace) b,
    (SeibergWitten.jetValue sphereModel.isFrame PairSpace) b⟫ :=
      real_inner_self_pos.2 fun h0 => hb (hcr.injective (h0.trans (map_zero _).symm))
    rw [L2.inner_def] at h1
    refine h1.trans_eq (integral_congr_ae ?_)
    filter_upwards [hbφ] with p e1
    rw [e1]

/-- Off the constants `T - 1` is bounded below by two. -/
theorem two_mul_norm_le {a : ↥(frameSobolevJets PairSpace sphereModel.isFrame)}
    (ha : SeibergWitten.jetValue sphereModel.isFrame PairSpace a ∈ constantsᗮ) :
    2 * ‖SeibergWitten.jetValue sphereModel.isFrame PairSpace a‖ ≤
      ‖diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one a -
        SeibergWitten.jetValue sphereModel.isFrame PairSpace a‖ := by
  have := completeSpace_frameSobolevJets (V := PairSpace) sphereModel.isFrame
  have hC : ∀ v ∈ constants, ∃ b, (SeibergWitten.jetValue sphereModel.isFrame PairSpace) b = v ∧
    (diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one) b = 0 :=
    fun v hv => by
    obtain ⟨b, hb1, hb2, -⟩ := exists_jet_of_mem_constants hv
    exact ⟨b, hb1, hb2⟩
  exact two_mul_norm_le_of_gap (compactResolvent_diracL isCliffordSystem_hessianSymbol
    sphereModel.isFrame (isFrameChange_one (M := RoundThree))) constants hC
    (fun b μ hb0 hb hm => two_le_of_eigen hb0 hb hm) ha

/-- The term of the identity. -/
def rotationOp : (Lp PairSpace 2 (frameVolume sphereModel.toFun)) →L[ℝ] (Lp PairSpace 2
    (frameVolume sphereModel.toFun)) :=
  gaugeTerm sphereModel.isFrame isFrameChange_one
    (isGaugeField_leftMul unitQuaternion_mem_gaugeGroup)

/-- The term is the map `R` at each point. -/
theorem coeFn_rotationOp (f : Lp PairSpace 2 (frameVolume sphereModel.toFun)) :
    rotationOp f =ᵐ[frameVolume sphereModel.toFun] fun p => rotationTerm (f p) := by
  filter_upwards [coeFn_gaugeTerm sphereModel.isFrame isFrameChange_one
    (isGaugeField_leftMul unitQuaternion_mem_gaugeGroup) f] with p hp
  rw [rotationOp, hp, gaugeTermAt_unitQuaternion]

/-- The term of a constant function. -/
theorem rotationOp_const (c : PairSpace) {v : (Lp PairSpace 2 (frameVolume sphereModel.toFun))}
    (hv : (v : RoundThree → PairSpace) =ᵐ[frameVolume sphereModel.toFun] fun _ => c) :
    (rotationOp v : RoundThree → PairSpace) =ᵐ[frameVolume sphereModel.toFun] fun _ =>
      rotationTerm c := by
  filter_upwards [coeFn_rotationOp v, hv] with p h1 h2
  rw [h1, h2]

/-- The constants with the term of the identity are a model of a kernel. -/
theorem kernelModel_sphere : KernelModel (SeibergWitten.jetValue sphereModel.isFrame PairSpace)
    (diracL sphereModel.isFrame hessianSymbol (fun _ => 1) isFrameChange_one) constants
    rotationOp := by
  have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  refine ⟨compactResolvent_diracL isCliffordSystem_hessianSymbol sphereModel.isFrame
      isFrameChange_one, fun v hv => (exists_jet_of_mem_constants hv).imp fun b hb =>
      ⟨hb.1, hb.2.1⟩, fun a ha => two_mul_norm_le ha, fun v w => ?_, fun v hv => ?_, fun v => ?_⟩
  · rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rotationOp v, coeFn_rotationOp w] with p h1 h2
    rw [h1, h2, inner_rotationTerm]
  · obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hv
    exact ⟨rotationTerm c, Lp.ext ((Lp.coeFn_const ..).trans
      (rotationOp_const c (Lp.coeFn_const ..)).symm)⟩
  · have h : ‖rotationOp v - v‖ = ‖(2 : ℝ) • v‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
      filter_upwards [Lp.coeFn_sub (rotationOp v) v, Lp.coeFn_smul (2 : ℝ) v, coeFn_rotationOp v]
        with p h1 h2 h3
      rw [h1, h2, Pi.sub_apply, h3, norm_rotationTerm_sub, Pi.smul_apply, norm_smul]
      norm_num
    rw [h, norm_smul]
    norm_num

/-- Four constants are eigenvectors of the term for three. -/
theorem finrank_constants_eigen :
    finrank ℝ ↥(constants ⊓ End.eigenspace (rotationOp : End ℝ (Lp PairSpace 2 (frameVolume
      sphereModel.toFun))) 3) = 4 := by
  have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
  have := isOpenPosMeasure_frameVolume sphereModel.isFrame
  have hne : ((frameVolume sphereModel.toFun) : Measure RoundThree) ≠ 0 := fun h0 => by
    have := (isOpen_univ.measure_pos (frameVolume sphereModel.toFun) ⟨⟨EuclideanSpace.single 0 1,
      by simp⟩, trivial⟩).ne'
    simp [h0] at this
  have : (ae ((frameVolume sphereModel.toFun) : Measure RoundThree)).NeBot := ae_neBot.2 hne
  set ι : ℍ[ℝ] →ₗ[ℝ] (Lp PairSpace 2 (frameVolume sphereModel.toFun)) :=
    (Lp.constL 2 (frameVolume sphereModel.toFun) ℝ : PairSpace →L[ℝ] (Lp PairSpace 2 (frameVolume
      sphereModel.toFun))).toLinearMap.comp diagonalEmbed with hι
  have hι' : ∀ w, (ι w : RoundThree → PairSpace) =ᵐ[frameVolume sphereModel.toFun] fun _ =>
    diagonalEmbed w := fun w =>
    Lp.coeFn_const ..
  have hval : Function.Injective ι := fun w w' h => by
    obtain ⟨p, e1, e2⟩ := ((hι' w).and (hι' w')).exists
    exact injective_diagonalEmbed (e1.symm.trans ((by rw [h] : (ι w : RoundThree → PairSpace) p =
      _).trans e2))
  have heq : constants ⊓ End.eigenspace (rotationOp : End ℝ (Lp PairSpace 2 (frameVolume
    sphereModel.toFun))) 3 = LinearMap.range ι := by
    refine le_antisymm (fun v hv => ?_) ?_
    · obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
      rw [End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hv2
      obtain ⟨-, -, -, c, hc⟩ := exists_jet_of_mem_constants hv1
      have hr := rotationOp_const c hc
      rw [hv2] at hr
      obtain ⟨p, e1, e2, e3⟩ := (hr.and ((Lp.coeFn_smul (3 : ℝ) v).and hc)).exists
      rw [e2, Pi.smul_apply, e3] at e1
      obtain ⟨w, rfl⟩ := exists_diagonalEmbed_of_eigen e1.symm
      exact ⟨w, Lp.ext ((hι' w).trans hc.symm)⟩
    · rintro _ ⟨w, rfl⟩
      refine Submodule.mem_inf.2 ⟨⟨diagonalEmbed w, rfl⟩, End.mem_eigenspace_iff.2 (Lp.ext ?_)⟩
      filter_upwards [rotationOp_const _ (hι' w), Lp.coeFn_smul (3 : ℝ) (ι w), hι' w]
        with p e1 e2 e3
      rw [ContinuousLinearMap.coe_coe, e1, e2, Pi.smul_apply, e3, rotationTerm_diagonalEmbed]
  rw [heq, LinearMap.finrank_range_of_inj hval]
  exact Quaternion.finrank_eq_four

/-- **The flow of the identity of the three-sphere is four.** -/
theorem leftFlow_unitQuaternion :
    leftFlow sphereModel isFrameChange_one unitQuaternion_mem_gaugeGroup = 4 := by
  have := completeSpace_frameSobolevJets (V := PairSpace) sphereModel.isFrame
  have h := kernelModel_sphere.boundedFlow_eq (U := gaugeIsometry sphereModel.isFrame
    (isGaugeField_leftMul (M := RoundThree) unitQuaternion_mem_gaugeGroup))
    (intertwines_fieldIsometry isCliffordSystem_hessianSymbol sphereModel.isFrame isFrameChange_one
      (isGaugeField_leftMul (M := RoundThree) unitQuaternion_mem_gaugeGroup))
  rw [finrank_constants_eigen] at h
  exact h

end FarTopology.InstantonClosed
