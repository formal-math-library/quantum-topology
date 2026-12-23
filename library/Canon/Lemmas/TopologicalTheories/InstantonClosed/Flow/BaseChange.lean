/-
The flow of a field of isometries does not depend on the frame the operator is read in.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.PieceTransport

/-!
# Change of the base frame

For two frames `e` and `e'` with the matrix `A` of `e'` in `e` and the ratio `ρ` of their volumes
the multiplication by `ρ^{-1/2}` is an isometry of the square integrable functions of the two
volumes.  It carries the symmetric operator of the matrix field `A` in `e` to the operator of
`e'`, and commutes with fields of operators, so the flows of fields of isometries agree.

## Main results

* `FarTopology.InstantonClosed.diracFun_frameScale`: the operators on smooth functions.
* `FarTopology.InstantonClosed.gaugeFlow_frameMatrix`: the flows agree.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {σ : Fin 3 → F →L[ℝ] F} {G G' : M → F →L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The matrix of a frame in another one changes frames. -/
theorem isFrameChange_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) : IsFrameChange (I := I) (frameMatrix he e') :=
  ⟨contMDiff_frameMatrix he he', isUnit_det_frameMatrix he he'⟩

/-- The factor `ρ^{-1/2}` of the ratio of two volumes. -/
def frameScale (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 3 → (x : M) → TangentSpace I x)
    (x : M) : ℝ :=
  (Real.sqrt (frameRatio he e' x))⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The factor is positive. -/
theorem frameScale_pos (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (x : M) : 0 < frameScale he e' x :=
  inv_pos.2 (Real.sqrt_pos.2 (frameRatio_pos he he' x))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The factor is smooth. -/
theorem contMDiff_frameScale (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) : ContMDiff I 𝓘(ℝ) ∞ (frameScale he e') := fun x => by
  have h0 := frameRatio_pos he he' x
  exact ContDiffAt.comp_contMDiffAt (f := frameRatio he e')
    ((Real.contDiffAt_sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne') (contMDiff_frameRatio he he' x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The square of the factor is the inverse of the ratio. -/
theorem frameScale_mul_self_mul (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) :
    frameScale he e' x * frameScale he e' x * frameRatio he e' x = 1 := by
  rw [frameScale, ← mul_inv, Real.mul_self_sqrt (frameRatio_pos he he' x).le,
    inv_mul_cancel₀ (frameRatio_pos he he' x).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ F] in
/-- The operator of the identity matrices. -/
theorem diracFun_one (he : IsLocalFrameOn I E ∞ e univ) (φ : M → F) (x : M) :
    diracFun he σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) φ x =
      (∑ a, σ a (frameDeriv e a φ x)) +
        ∑ a, ((1 / 2 : ℝ) * frameDivergence he a x) • σ a (φ x) := by
  simp [diracFun, diracAt_apply, halfDivergence, frameDeriv_fun_const, Matrix.one_apply,
    Finset.smul_sum, smul_smul]

omit [FiniteDimensional ℝ F] in
/-- **The operator of the frame on a scaled function.** -/
theorem diracFun_frameScale (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (x : M) :
    diracFun he' σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun y => frameScale he e' y • φ y) x =
      frameScale he e' x • diracFun he σ (frameMatrix he e') φ x := by
  have hc := contMDiff_frameScale he he'
  have hρ := contMDiff_frameRatio he he'
  have hρ0 := (frameRatio_pos he he' x).ne'
  set c := frameScale he e' x
  set ρ := frameRatio he e' x
  set A := frameMatrix he e' x
  set S : Fin 3 → ℝ := fun a => ∑ j,
    (frameDeriv e j (fun y => frameMatrix he e' y a j) x + frameDivergence he j x * A a j)
  have hdiv : ∀ a, ρ * frameDivergence he' a x = frameDeriv e' a (frameRatio he e') x + ρ * S a :=
    fun a => by
    rw [frameRatio_mul_frameDivergence he he', frameDeriv_eq_sum_frameMatrix_smul he e' a _ x,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frameDeriv_mul_of_contMDiff hρ (contMDiff_frameMatrix he he' a j) j x, smul_eq_mul]
    ring
  have hsq : ∀ a, frameDeriv e' a (frameScale he e') x =
      -(c * frameDeriv e' a (frameRatio he e') x) / (2 * ρ) := fun a => by
    have h1 : frameDeriv e' a
        (fun y => frameScale he e' y * frameScale he e' y * frameRatio he e' y) x = 0 := by
      simp only [frameScale_mul_self_mul he he']
      exact frameDeriv_fun_const e' a _ x
    rw [frameDeriv_mul_of_contMDiff (w := fun y => frameScale he e' y * frameScale he e' y)
      (hc.mul hc) hρ a x, frameDeriv_mul_of_contMDiff hc hc a x] at h1
    have hc0 := (frameScale_pos he he' x).ne'
    have h2 : c * (2 * (frameDeriv e' a (frameScale he e') x * ρ) +
        c * frameDeriv e' a (frameRatio he e') x) = 0 := by
      linear_combination h1
    field_simp
    linear_combination (mul_eq_zero.1 h2).resolve_left hc0
  have hd : ∀ a, frameDeriv e' a φ x = ∑ j, A a j • frameDeriv e j φ x := fun a =>
    frameDeriv_eq_sum_frameMatrix_smul he e' a φ x
  have key : ∀ a, (1 / 2 : ℝ) * (c * frameDivergence he' a x) +
      frameDeriv e' a (frameScale he e') x = (1 / 2 : ℝ) * (c * S a) := fun a => by
    rw [hsq, show frameDivergence he' a x =
      (frameDeriv e' a (frameRatio he e') x + ρ * S a) / ρ by rw [← hdiv]; field_simp]
    field_simp
    ring
  rw [diracFun_smul he' hc hφ, diracFun_one]
  simp only [diracFun, diracAt_apply, halfDivergence, symbolTerm, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_add, Finset.smul_sum, smul_smul, hd, map_sum, map_smul]
  rw [add_assoc]
  congr 1
  · exact Finset.sum_comm
  · conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, ← Finset.sum_smul]
    congr 1
    rw [show c * (1 / 2 * frameDivergence he' a x) = 1 / 2 * (c * frameDivergence he' a x) by ring,
      key, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- The multiplication by the factor as an isometry of square integrable functions. -/
theorem exists_frameScaleIsometry (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ U : Lp F 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp F 2 (frameVolume e'),
      ∀ v, U v =ᵐ[frameVolume e'] fun x => frameScale he e' x • v x := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  have hc := (contMDiff_frameScale he he').continuous
  have hci : Continuous fun x => (frameScale he e' x)⁻¹ :=
    hc.inv₀ fun x => (frameScale_pos he he' x).ne'
  have key : ∀ (f : M → F) x,
      frameRatio he e' x • ‖frameScale he e' x • f x‖ ^ 2 = ‖f x‖ ^ 2 := fun f x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    linear_combination ‖f x‖ ^ 2 * frameScale_mul_self_mul he he' x
  have hto : ∀ v : Lp F 2 (frameVolume e),
      MemLp (fun x => frameScale he e' x • v x) 2 (frameVolume e') := fun v => by
    refine (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable v).mono_ac hac))).2 ?_
    rw [integrable_frameVolume_iff_frameRatio_smul he he']
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)).congr
      (ae_of_all _ fun x => (key v x).symm)
  have hfrom : ∀ w : Lp F 2 (frameVolume e'),
      MemLp (fun x => (frameScale he e' x)⁻¹ • w x) 2 (frameVolume e) := fun w => by
    refine (memLp_two_iff_integrable_sq_norm
      (hci.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable w).mono_ac hac'))).2 ?_
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
    rw [integrable_frameVolume_iff_frameRatio_smul he he'] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    show frameRatio he e' x • ‖w x‖ ^ 2 = ‖(frameScale he e' x)⁻¹ • w x‖ ^ 2
    rw [← key (fun y => (frameScale he e' y)⁻¹ • w y) x]
    simp [smul_smul, mul_inv_cancel₀ (frameScale_pos he he' x).ne']
  refine ⟨
    { toFun := fun v => (hto v).toLp
      invFun := fun w => (hfrom w).toLp
      map_add' := fun v w => Lp.ext (by
        filter_upwards [(hto (v + w)).coeFn_toLp, Lp.coeFn_add ((hto v).toLp) ((hto w).toLp),
          (hto v).coeFn_toLp, (hto w).coeFn_toLp, hac.ae_le (Lp.coeFn_add v w)] with x a b c d h
        rw [a, b, Pi.add_apply, c, d, h, Pi.add_apply, smul_add])
      map_smul' := fun r v => Lp.ext (by
        filter_upwards [(hto (r • v)).coeFn_toLp, Lp.coeFn_smul r ((hto v).toLp),
          (hto v).coeFn_toLp, hac.ae_le (Lp.coeFn_smul r v)] with x a b c h
        rw [a, RingHom.id_apply, b, Pi.smul_apply, c, h, Pi.smul_apply, smul_comm])
      left_inv := fun v => Lp.ext (by
        filter_upwards [(hfrom ((hto v).toLp)).coeFn_toLp, hac'.ae_le (hto v).coeFn_toLp]
          with x a b
        rw [a, b, smul_smul, inv_mul_cancel₀ (frameScale_pos he he' x).ne', one_smul])
      right_inv := fun w => Lp.ext (by
        filter_upwards [(hto ((hfrom w).toLp)).coeFn_toLp, hac.ae_le (hfrom w).coeFn_toLp]
          with x a b
        rw [a, b, smul_smul, mul_inv_cancel₀ (frameScale_pos he he' x).ne', one_smul])
      norm_map' := fun v => ?_ }, fun v => (hto v).coeFn_toLp⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    integral_frameVolume_eq_integral_frameRatio_smul he he']
  refine integral_congr_ae ?_
  filter_upwards [hac'.ae_le (hto v).coeFn_toLp] with x hx
  show frameRatio he e' x • ⟪(hto v).toLp _ x, (hto v).toLp _ x⟫ = ⟪v x, v x⟫
  rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, key v x]

/-- **The flow does not depend on the frame**: the flow for the matrix of `e'` in `e` is the flow
of the frame `e'`. -/
theorem gaugeFlow_frameMatrix (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hG : IsGaugeField (I := I) σ G G') :
    gaugeFlow he (isFrameChange_frameMatrix he he') hG =
      gaugeFlow he' isFrameChange_one hG := by
  have := completeSpace_frameSobolevJets (V := F) he
  have := completeSpace_frameSobolevJets (V := F) he'
  have hA := isFrameChange_frameMatrix he he'
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  obtain ⟨U, hU⟩ := exists_frameScaleIsometry (F := F) he he'
  have hcr := compactResolvent_diracL hσ he hA
  have hcr' := compactResolvent_diracL hσ he' (isFrameChange_one (M := M))
  have key : ∀ φ ψ : SmoothFun F I M, (∀ x, ψ.1 x = frameScale he e' x • φ.1 x) →
      U (SeibergWitten.jetValue he F (smoothJet he φ)) =
          SeibergWitten.jetValue he' F (smoothJet he' ψ) ∧
        U (diracL he σ _ hA (smoothJet he φ)) =
          diracL he' σ _ isFrameChange_one (smoothJet he' ψ) := by
    intro φ ψ hψ
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [hU (SeibergWitten.jetValue he F (smoothJet he φ)),
        hac.ae_le (coeFn_smoothJet he φ), coeFn_smoothJet he' ψ] with x a b c
      rw [a, b, c, hψ]
    · filter_upwards [hU (diracL he σ _ hA (smoothJet he φ)),
        hac.ae_le (coeFn_diracL_smoothJet (σ := σ) he hA φ),
        coeFn_diracL_smoothJet (σ := σ) he' isFrameChange_one ψ] with x a b c
      rw [a, b, c, show ψ.1 = fun y => frameScale he e' y • φ.1 y from funext hψ,
        diracFun_frameScale he he' φ.2]
  have hi : Intertwines (SeibergWitten.jetValue he F) (diracL he σ _ hA)
      (SeibergWitten.jetValue he' F) (diracL he' σ _ isFrameChange_one) U 0 := by
    refine intertwines_of_hasCore hcr hcr' (hasCore_smoothJet hσ he hA)
      (hasCore_smoothJet hσ he' isFrameChange_one) U 0 (fun ψ => ?_) fun φ => ?_
    · obtain ⟨h1, h2⟩ := key ⟨fun x => (frameScale he e' x)⁻¹ • ψ.1 x,
        ((contMDiff_frameScale he he').inv₀ fun x => (frameScale_pos he he' x).ne').smul ψ.2⟩ ψ
        fun x => by
          rw [smul_smul, mul_inv_cancel₀ (frameScale_pos he he' x).ne', one_smul]
      exact ⟨_, h1, by simpa using h2⟩
    · obtain ⟨h1, h2⟩ := key φ ⟨fun x => frameScale he e' x • φ.1 x,
        (contMDiff_frameScale he he').smul φ.2⟩ fun x => rfl
      exact ⟨_, h1.symm, by simpa using h2.symm⟩
  have iG := intertwines_fieldIsometry hσ he hA hG
  have h := iG.flow_conj hcr hcr' hi
  rw [show (-conjOp U.symm 0 + conjOp U.symm (gaugeTerm he hA hG +
      conjOp (gaugeIsometry he hG) 0)) = gaugeTerm he' isFrameChange_one hG from ?_] at h
  · exact h.symm
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 : U (gaugeTerm he hA hG (U.symm w)) = gaugeTerm he' isFrameChange_one hG w := by
    refine Lp.ext ?_
    filter_upwards [hU (gaugeTerm he hA hG (U.symm w)),
      hac.ae_le (coeFn_gaugeTerm he hA hG (U.symm w)),
      coeFn_gaugeTerm he' isFrameChange_one hG w, hU (U.symm w)] with x a b c d
    rw [U.apply_symm_apply] at d
    rw [a, b, c, d, ← map_smul]
    congr 1
    simp only [gaugeTermAt]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [frameDeriv_eq_sum_frameMatrix_smul he e' a G x]
    refine ContinuousLinearMap.ext fun p => ?_
    simp
  simp [h1]

end FarTopology.InstantonClosed
