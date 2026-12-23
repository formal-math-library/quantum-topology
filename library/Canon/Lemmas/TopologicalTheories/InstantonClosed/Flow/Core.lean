/-
Intertwining maps of operators of Dirac type from their values on smooth functions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DiracOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow

/-!
# Intertwining maps from smooth functions

A family of elements of the domain is a core if a weak solution against it is a solution.  An
isometry which carries the cores into the domains and the operators into each other there, up to a
bounded term, intertwines the operators.  Smooth functions are a core of an operator of Dirac
type, so a smooth field of isometries of the values which commutes with the Clifford operators
intertwines the operator with itself.

## Main results

* `FarTopology.InstantonClosed.intertwines_of_hasCore`: the criterion.
* `FarTopology.InstantonClosed.intertwines_fieldIsometry`: fields of isometries.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Abstract

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']

/-- The family `c` is a core: a weak solution against it is a solution. -/
def HasCore (j T : X →L[ℝ] 𝓗) {C : Type*} (c : C → X) : Prop :=
  ∀ h k : 𝓗, (∀ i, ⟪h, T (c i)⟫ = ⟪k, j (c i)⟫) → ∃ a, j a = h ∧ T a = k

variable [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗']

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- **An isometry intertwines two operators if it does so on cores.** -/
theorem intertwines_of_hasCore {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}
    (hT : SpectralFlow.CompactResolvent j T) (hT' : SpectralFlow.CompactResolvent j' T')
    {C C' : Type*} {c : C → X} {c' : C' → X'} (hc : HasCore j T c) (hc' : HasCore j' T' c')
    (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (K : 𝓗 →L[ℝ] 𝓗)
    (h₁ : ∀ i', ∃ a, U (j a) = j' (c' i') ∧ U (T a + K (j a)) = T' (c' i'))
    (h₂ : ∀ i, ∃ a', j' a' = U (j (c i)) ∧ T' a' = U (T (c i) + K (j (c i)))) :
    Intertwines j T j' T' U K := by
  have hd : Intertwines j T j' T' U (adjoint K) := by
    refine ⟨fun a => hc' _ _ fun i' => ?_, fun a' => ?_⟩
    · obtain ⟨b, hb1, hb2⟩ := h₁ i'
      rw [← hb1, ← hb2, U.inner_map_map, U.inner_map_map, inner_add_right, inner_add_left,
        hT.symm, adjoint_inner_left]
    · obtain ⟨a, ha, -⟩ := hc (U.symm (j' a')) (U.symm (T' a') - adjoint K (U.symm (j' a')))
        fun i => by
          obtain ⟨b', hb1, hb2⟩ := h₂ i
          have h := hT'.symm a' b'
          rw [hb1, hb2, ← U.apply_symm_apply (T' a'), ← U.apply_symm_apply (j' a'),
            U.inner_map_map, U.inner_map_map, inner_add_right] at h
          rw [inner_sub_left, adjoint_inner_left]
          linarith
      exact ⟨a, by rw [ha, U.apply_symm_apply]⟩
  have hs := hd.mem_symmOps hT hT'
  have hK : adjoint K = K := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [hs v w, adjoint_inner_right]
  rwa [hK] at hd

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
/-- Cores of two operators give a core of the pair. -/
theorem hasCore_pairOp {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {C C' : Type*} {c : C → X}
    {c' : C' → X'} (hc : HasCore j T c) (hc' : HasCore j' T' c') :
    HasCore (SpectralFlow.CompactResolvent.pairOp j j') (SpectralFlow.CompactResolvent.pairOp T T')
      (Sum.elim (fun i => (c i, 0)) fun i => (0, c' i)) := by
  intro h k hw
  obtain ⟨a, ha1, ha2⟩ := hc (WithLp.ofLp h).1 (WithLp.ofLp k).1 fun i => by
    simpa [SpectralFlow.CompactResolvent.pairOp_apply, WithLp.prod_inner_apply] using hw (.inl i)
  obtain ⟨b, hb1, hb2⟩ := hc' (WithLp.ofLp h).2 (WithLp.ofLp k).2 fun i => by
    simpa [SpectralFlow.CompactResolvent.pairOp_apply, WithLp.prod_inner_apply] using hw (.inr i)
  exact ⟨(a, b), (WithLp.ofLp_injective 2) (Prod.ext ha1 hb1),
    (WithLp.ofLp_injective 2) (Prod.ext ha2 hb2)⟩

end Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {A : M → Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → F →L[ℝ] F}

variable (I M F) in
/-- The smooth functions. -/
abbrev SmoothFun : Type _ := {φ : M → F // ContMDiff I 𝓘(ℝ, F) ∞ φ}

/-- The jet of a smooth function. -/
def smoothJet (he : IsLocalFrameOn I E ∞ e univ) (φ : SmoothFun F I M) :
    ↥(frameSobolevJets F he) :=
  (exists_jet_of_smooth he φ.2).choose

/-- The value of the jet is the function. -/
theorem coeFn_smoothJet (he : IsLocalFrameOn I E ∞ e univ) (φ : SmoothFun F I M) :
    SeibergWitten.jetValue he F (smoothJet he φ) =ᵐ[frameVolume e] φ.1 :=
  (exists_jet_of_smooth he φ.2).choose_spec.2

/-- The operator on the jet is the operator on the function. -/
theorem coeFn_diracL_smoothJet (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    (φ : SmoothFun F I M) :
    diracL he σ A hA (smoothJet he φ) =ᵐ[frameVolume e] diracFun he σ A φ.1 := by
  filter_upwards [coeFn_diracL (σ := σ) he hA (smoothJet he φ),
    (exists_jet_of_smooth he φ.2).choose_spec.1] with x h1 h2
  rw [h1, show (smoothJet he φ).1 x = _ from h2]
  rfl

/-- Smooth functions are a core. -/
theorem hasCore_smoothJet (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) :
    HasCore (SeibergWitten.jetValue he F) (diracL he σ A hA) (smoothJet he) := by
  intro h k hw
  refine exists_eq_of_smooth_weak hσ he hA h k fun φ hφ => ?_
  refine (integral_congr_ae ?_).trans ((hw ⟨φ, hφ⟩).trans (integral_congr_ae ?_))
  · exact (coeFn_diracL_smoothJet (σ := σ) he hA ⟨φ, hφ⟩).mono fun x hx => by simp [hx]
  · exact (coeFn_smoothJet he ⟨φ, hφ⟩).mono fun x hx => by simp [hx]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] in
/-- The derivative of a field of operators applied to a function. -/
theorem frameDeriv_field_apply (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3)
    {G : M → F →L[ℝ] F} (hG : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ G) {φ : M → F}
    (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (x : M) :
    frameDeriv e i (fun y => G y (φ y)) x =
      frameDeriv e i G x (φ x) + G x (frameDeriv e i φ x) :=
  frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
    (hG.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))

section Isometry

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F']

/-- A continuous field of isometries as an isometry of square integrable functions. -/
def fieldIsometry (μ : Measure Y) [IsFiniteMeasure μ] (G : C(Y, F →L[ℝ] F')) (G' : C(Y, F' →L[ℝ] F))
    (hG : ∀ y v, ‖G y v‖ = ‖v‖) (hGG' : ∀ y v, G y (G' y v) = v) :
    Lp F 2 μ ≃ₗᵢ[ℝ] Lp F' 2 μ :=
  have hG'G : ∀ y v, G' y (G y v) = v := fun y v => by
    have h : Function.Injective (G y) := (injective_iff_map_eq_zero _).2 fun w hw => by
      rw [← norm_eq_zero, ← hG y, hw, norm_zero]
    exact h (hGG' y _)
  { toLinearEquiv := LinearEquiv.ofLinearMap (fieldOp μ G).toLinearMap (fieldOp μ G').toLinearMap
      (LinearMap.ext fun f => Lp.ext <| by
        filter_upwards [coeFn_fieldOp μ G (fieldOp μ G' f), coeFn_fieldOp μ G' f] with y h1 h2
        simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
          LinearMap.id_coe, id_eq]
        rw [h1, h2, hGG'])
      (LinearMap.ext fun f => Lp.ext <| by
        filter_upwards [coeFn_fieldOp μ G' (fieldOp μ G f), coeFn_fieldOp μ G f] with y h1 h2
        simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
          LinearMap.id_coe, id_eq]
        rw [h1, h2, hG'G])
    norm_map' := fun f => by
      show ‖fieldOp μ G f‖ = ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
      filter_upwards [coeFn_fieldOp μ G f] with y hy
      rw [hy, hG] }

end Isometry

/-- A smooth field of isometries of the values which commute with the Clifford operators. -/
structure IsGaugeField (σ : Fin 3 → F →L[ℝ] F) (G G' : M → F →L[ℝ] F) : Prop where
  /-- The field is smooth. -/
  smooth : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ G
  /-- Its inverse is smooth. -/
  smooth' : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ G'
  /-- The values are isometries. -/
  norm_map : ∀ x v, ‖G x v‖ = ‖v‖
  /-- The inverse on the right. -/
  apply_inv : ∀ x v, G x (G' x v) = v
  /-- The field commutes with the Clifford operators. -/
  comm : ∀ x a v, G x (σ a v) = σ a (G x v)

/-- The term `G⁻¹ σ(dG)` of a field of isometries at a point. -/
def gaugeTermAt (σ : Fin 3 → F →L[ℝ] F) (e : Fin 3 → (x : M) → TangentSpace I x)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (G G' : M → F →L[ℝ] F) (x : M) : F →L[ℝ] F :=
  G' x ∘L ∑ b, ∑ a, A x a b • (σ a ∘L frameDeriv e b G x)

omit [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [CompactSpace M] in
/-- The term depends continuously on the point. -/
theorem continuous_gaugeTermAt (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G') :
    Continuous (gaugeTermAt σ e A G G') := by
  refine hG.smooth'.continuous.clm_comp ?_
  exact continuous_finsetSum Finset.univ fun b _ => continuous_finsetSum Finset.univ fun a _ =>
    (hA.smooth a b).continuous.smul (continuous_const.clm_comp (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he b).continuous hG.smooth (by simp)))

/-- The isometry of square integrable functions of a field of isometries. -/
def gaugeIsometry (he : IsLocalFrameOn I E ∞ e univ) {G G' : M → F →L[ℝ] F}
    (hG : IsGaugeField (I := I) σ G G') :
    Lp F 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp F 2 (frameVolume e) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume he
  haveI := SeibergWitten.secondCountableTopology_of_compact he
  fieldIsometry (frameVolume e) ⟨G, hG.smooth.continuous⟩ ⟨G', hG.smooth'.continuous⟩
    hG.norm_map hG.apply_inv

omit [BoundarylessManifold I M] [T2Space M] in
/-- The isometry is pointwise. -/
theorem coeFn_gaugeIsometry (he : IsLocalFrameOn I E ∞ e univ) {G G' : M → F →L[ℝ] F}
    (hG : IsGaugeField (I := I) σ G G') (f : Lp F 2 (frameVolume e)) :
    gaugeIsometry he hG f =ᵐ[frameVolume e] fun x => G x (f x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  exact coeFn_fieldOp (frameVolume e) _ f

/-- The bounded term of a field of isometries. -/
def gaugeTerm (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G') :
    Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume he
  haveI := SeibergWitten.secondCountableTopology_of_compact he
  fieldOp (frameVolume e) ⟨gaugeTermAt σ e A G G', continuous_gaugeTermAt he hA hG⟩

omit [BoundarylessManifold I M] [T2Space M] in
/-- The term is pointwise. -/
theorem coeFn_gaugeTerm (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G') (f : Lp F 2 (frameVolume e)) :
    gaugeTerm he hA hG f =ᵐ[frameVolume e] fun x => gaugeTermAt σ e A G G' x (f x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  exact coeFn_fieldOp (frameVolume e) _ f

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The operator of a rotated function. -/
theorem diracFun_gauge (he : IsLocalFrameOn I E ∞ e univ) {G G' : M → F →L[ℝ] F}
    (hG : IsGaugeField (I := I) σ G G') {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (x : M) :
    diracFun he σ A (fun y => G y (φ y)) x =
      G x (diracFun he σ A φ x + gaugeTermAt σ e A G G' x (φ x)) := by
  have hh : halfDivergence he σ A x (G x (φ x)) = G x (halfDivergence he σ A x (φ x)) := by
    simp [halfDivergence, map_sum, map_smul, hG.comm]
  simp only [diracFun, diracAt_apply, frameDeriv_field_apply e _ hG.smooth hφ, hh, gaugeTermAt,
    ContinuousLinearMap.comp_apply, map_add, hG.apply_inv]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    smul_add, map_sum, map_smul, hG.comm, Finset.sum_add_distrib]
  abel

/-- **A field of isometries intertwines the operator with itself.** -/
theorem intertwines_fieldIsometry (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) {G G' : M → F →L[ℝ] F}
    (hG : IsGaugeField (I := I) σ G G') :
    Intertwines (SeibergWitten.jetValue he F) (diracL he σ A hA) (SeibergWitten.jetValue he F)
      (diracL he σ A hA) (gaugeIsometry he hG) (gaugeTerm he hA hG) := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  have key : ∀ φ ψ : SmoothFun F I M, (∀ x, ψ.1 x = G x (φ.1 x)) →
      gaugeIsometry he hG (SeibergWitten.jetValue he F (smoothJet he φ)) =
          SeibergWitten.jetValue he F (smoothJet he ψ) ∧
        gaugeIsometry he hG (diracL he σ A hA (smoothJet he φ) +
            gaugeTerm he hA hG (SeibergWitten.jetValue he F (smoothJet he φ))) =
          diracL he σ A hA (smoothJet he ψ) := by
    intro φ ψ hψ
    have hψ' : ψ.1 = fun y => G y (φ.1 y) := funext hψ
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [coeFn_gaugeIsometry he hG (SeibergWitten.jetValue he F (smoothJet he φ)),
        coeFn_smoothJet he φ, coeFn_smoothJet he ψ] with x h1 h2 h3
      rw [h1, h2, h3, hψ]
    · filter_upwards [coeFn_gaugeIsometry he hG (diracL he σ A hA (smoothJet he φ) +
          gaugeTerm he hA hG (SeibergWitten.jetValue he F (smoothJet he φ))),
        Lp.coeFn_add (diracL he σ A hA (smoothJet he φ))
          (gaugeTerm he hA hG (SeibergWitten.jetValue he F (smoothJet he φ))),
        coeFn_gaugeTerm he hA hG (SeibergWitten.jetValue he F (smoothJet he φ)),
        coeFn_smoothJet he φ, coeFn_diracL_smoothJet (σ := σ) he hA φ,
        coeFn_diracL_smoothJet (σ := σ) he hA ψ] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, hψ', diracFun_gauge he hG φ.2]
  have hc := hasCore_smoothJet hσ he hA
  refine intertwines_of_hasCore hcr hcr hc hc _ _ (fun ψ => ?_) fun φ => ?_
  · obtain ⟨h1, h2⟩ := key ⟨fun x => G' x (ψ.1 x), hG.smooth'.clm_apply ψ.2⟩ ψ
      fun x => (hG.apply_inv x _).symm
    exact ⟨_, h1, h2⟩
  · obtain ⟨h1, h2⟩ := key φ ⟨fun x => G x (φ.1 x), hG.smooth.clm_apply φ.2⟩ fun x => rfl
    exact ⟨_, h1.symm, h2.symm⟩

end FarTopology.InstantonClosed
