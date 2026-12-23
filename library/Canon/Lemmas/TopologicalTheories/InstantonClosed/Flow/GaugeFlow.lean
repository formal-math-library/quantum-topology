/-
The flow of a field of isometries.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core

/-!
# The flow of a field of isometries

For a smooth field `G` of isometries of the values which commute with the Clifford operators the
flow from the operator of Dirac type `D` to `G⁻¹ D G` is a homomorphism, unchanged by homotopies
of `G` and of the frame, and kept by a constant change of the values.

## Main definitions

* `FarTopology.InstantonClosed.gaugeFlow`: the flow.

## Main results

* `FarTopology.InstantonClosed.gaugeFlow_comp`: additivity.
* `FarTopology.InstantonClosed.gaugeFlow_eq_of_homotopy`: homotopies of the field.
* `FarTopology.InstantonClosed.gaugeFlow_eq_of_frame_homotopy`: homotopies of the frame.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- The term of an intertwining map is unique. -/
theorem Intertwines.unique {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
    {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U U' : 𝓗 ≃ₗᵢ[ℝ] 𝓗'} {K K' : 𝓗 →L[ℝ] 𝓗}
    (hT : SpectralFlow.CompactResolvent j T) (hT' : SpectralFlow.CompactResolvent j' T')
    (hU : ∀ v, U v = U' v) (h : Intertwines j T j' T' U K) (h' : Intertwines j T j' T' U' K') :
    K = K' := by
  have h1 : ∀ a, K (j a) = K' (j a) := fun a => by
    obtain ⟨b, hb1, hb2⟩ := h.map a
    obtain ⟨b', hb1', hb2'⟩ := h'.map a
    obtain rfl : b = b' := hT'.injective (by rw [hb1, hb1', hU])
    rw [hb2, ← hU] at hb2'
    exact add_left_cancel (U.injective hb2')
  have hs := h.mem_symmOps hT hT'
  have hs' := h'.mem_symmOps hT hT'
  refine ContinuousLinearMap.ext fun v => sub_eq_zero.1 (hT.eq_zero_of_forall_inner_incl fun a => ?_)
  rw [inner_sub_left, hs, hs', h1, sub_self]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {A : M → Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → F →L[ℝ] F} {G G' : M → F →L[ℝ] F}

/-- The flow from the operator to its transform by a field of isometries. -/
def gaugeFlow (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    (hG : IsGaugeField (I := I) σ G G') : ℤ :=
  boundedFlow (SeibergWitten.jetValue he F) (diracL he σ A hA) 0 (gaugeTerm he hA hG)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] in
/-- Fields of isometries compose. -/
theorem IsGaugeField.comp {G₂ G₂' : M → F →L[ℝ] F} (h₂ : IsGaugeField (I := I) σ G₂ G₂')
    (h : IsGaugeField (I := I) σ G G') :
    IsGaugeField (I := I) σ (fun x => G₂ x ∘L G x) (fun x => G' x ∘L G₂' x) :=
  ⟨h₂.smooth.clm_comp h.smooth, h.smooth'.clm_comp h₂.smooth',
    fun x v => by simp [h₂.norm_map, h.norm_map], fun x v => by simp [h.apply_inv, h₂.apply_inv],
    fun x a v => by simp [h.comm, h₂.comm]⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] in
/-- A constant isometry is a field of isometries. -/
theorem isGaugeField_const (V : F ≃ₗᵢ[ℝ] F) (hV : ∀ a v, V (σ a v) = σ a (V v)) :
    IsGaugeField (I := I) σ (fun _ : M => (V.toContinuousLinearEquiv : F →L[ℝ] F))
      (fun _ => (V.symm.toContinuousLinearEquiv : F →L[ℝ] F)) :=
  ⟨contMDiff_const, contMDiff_const, fun _ v => V.norm_map v, fun _ v => V.apply_symm_apply v,
    fun _ a v => hV a v⟩

/-- **The flow is additive.** -/
theorem gaugeFlow_comp (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) {G₂ G₂' : M → F →L[ℝ] F}
    (h₂ : IsGaugeField (I := I) σ G₂ G₂') (h : IsGaugeField (I := I) σ G G') :
    gaugeFlow he hA (h₂.comp h) = gaugeFlow he hA h₂ + gaugeFlow he hA h := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  have i1 := intertwines_fieldIsometry hσ he hA h
  have i2 := intertwines_fieldIsometry hσ he hA h₂
  have hK := Intertwines.unique hcr hcr (fun v => Lp.ext ?_)
    (intertwines_fieldIsometry hσ he hA (h₂.comp h)) (i1.trans i2)
  · rw [gaugeFlow, hK, i1.flow_trans hcr i2, add_comm]
    rfl
  · filter_upwards [coeFn_gaugeIsometry he (h₂.comp h) v,
      coeFn_gaugeIsometry he h₂ (gaugeIsometry he h v), coeFn_gaugeIsometry he h v] with x a b c
    rw [a, show ((gaugeIsometry he h).trans (gaugeIsometry he h₂)) v =
      gaugeIsometry he h₂ (gaugeIsometry he h v) from rfl, b, c]
    rfl

/-- Fields with one graph have one flow. -/
theorem gaugeFlow_congr (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) {G₂ G₂' : M → F →L[ℝ] F}
    (h : IsGaugeField (I := I) σ G G') (h₂ : IsGaugeField (I := I) σ G₂ G₂')
    (heq : ∀ x v, G x v = G₂ x v) : gaugeFlow he hA h = gaugeFlow he hA h₂ := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  rw [gaugeFlow, gaugeFlow, Intertwines.unique hcr hcr (fun v => Lp.ext ?_)
    (intertwines_fieldIsometry hσ he hA h) (intertwines_fieldIsometry hσ he hA h₂)]
  filter_upwards [coeFn_gaugeIsometry he h v, coeFn_gaugeIsometry he h₂ v] with x a b
  rw [a, b, heq]

/-- A constant field has no flow. -/
theorem gaugeFlow_const (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (h : IsGaugeField (I := I) σ G G')
    (hc : ∀ x y, G x = G y) : gaugeFlow he hA h = 0 := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  have hd : ∀ b x, frameDeriv e b G x = 0 := fun b x => by
    rw [show G = fun _ : M => G x from funext fun y => hc y x]
    exact frameDeriv_fun_const e b _ x
  have hz : gaugeTerm he hA h = 0 := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_gaugeTerm he hA h f, Lp.coeFn_zero F 2 (frameVolume e)] with x a b
    rw [a, _root_.zero_apply, b]
    simp [gaugeTermAt, hd]
  rw [gaugeFlow, hz, boundedFlow_self hcr zero_mem_symmOps]

/-- The inverse field has the opposite flow. -/
theorem gaugeFlow_inv (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (h : IsGaugeField (I := I) σ G G')
    (h' : IsGaugeField (I := I) σ G' G) : gaugeFlow he hA h' = -gaugeFlow he hA h := by
  have h1 := gaugeFlow_comp hσ he hA h h'
  rw [gaugeFlow_const hσ he hA (h.comp h') fun x y => ContinuousLinearMap.ext fun v => by
    simp [h.apply_inv]] at h1
  omega

omit [BoundarylessManifold I M] [T2Space M] in
/-- Continuous fields in a parameter give continuous bounded operators. -/
theorem continuous_fieldOp_family (he : IsLocalFrameOn I E ∞ e univ) {P : Type*}
    [TopologicalSpace P] {B : P → M → F →L[ℝ] F} (hB : Continuous fun q : P × M => B q.1 q.2)
    {K : P → Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    (hK : ∀ p f, K p f =ᵐ[frameVolume e] fun x => B p x (f x)) : Continuous K := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  set c : P → C(M, F →L[ℝ] F) := fun p =>
    ⟨B p, hB.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c hB
  refine ((fieldOp (V := F) (W := F) (frameVolume e)).continuous.comp hc).congr fun p => ?_
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fieldOp (frameVolume e) (c p) f, hK p f] with x a b
  rw [b]
  exact a

/-- **Homotopies of the field keep the flow.** -/
theorem gaugeFlow_eq_of_homotopy (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) {Gs Gs' : ℝ → M → F →L[ℝ] F}
    (h : ∀ s, IsGaugeField (I := I) σ (Gs s) (Gs' s))
    (hG' : Continuous fun q : ℝ × M => Gs' q.1 q.2)
    (hd : ∀ b, Continuous fun q : ℝ × M => frameDeriv e b (Gs q.1) q.2) :
    gaugeFlow he hA (h 0) = gaugeFlow he hA (h 1) := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  refine Intertwines.flow_eq_of_homotopy (Us := fun s => gaugeIsometry he (h s))
    (Ks := fun s => gaugeTerm he hA (h s)) hcr (Continuous.continuousOn ?_)
    fun s _ => intertwines_fieldIsometry hσ he hA (h s)
  refine continuous_fieldOp_family he (B := fun s => gaugeTermAt σ e A (Gs s) (Gs' s)) ?_
    fun s f => coeFn_gaugeTerm he hA (h s) f
  exact hG'.clm_comp (continuous_finsetSum Finset.univ fun b _ =>
    continuous_finsetSum Finset.univ fun a _ =>
      ((hA.smooth a b).continuous.comp continuous_snd).smul
        (continuous_const.clm_comp (hd b)))

/-- **Homotopies of the frame keep the flow.** -/
theorem gaugeFlow_eq_of_frame_homotopy (hσ : IsCliffordSystem σ)
    (he : IsLocalFrameOn I E ∞ e univ) {As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ s, IsFrameChange (I := I) (As s))
    (hc : ∀ a b, Continuous fun q : ℝ × M => As q.1 q.2 a b)
    (hd : ∀ a b, Continuous fun q : ℝ × M => frameDeriv e b (fun y => As q.1 y a b) q.2)
    (h : IsGaugeField (I := I) σ G G') :
    gaugeFlow he (hA 0) h = gaugeFlow he (hA 1) h := by
  have := completeSpace_frameSobolevJets (V := F) he
  have := SeibergWitten.secondCountableTopology_of_compact he
  refine Intertwines.flow_eq_of_operator_homotopy (Ts := fun s => diracL he σ (As s) (hA s))
    (Ks := fun s => gaugeTerm he (hA s) h) (U := gaugeIsometry he h)
    (fun s _ => compactResolvent_diracL hσ he (hA s)) (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun s _ => intertwines_fieldIsometry hσ he (hA s) h
  · refine (jetOp he F F).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    show Continuous fun q : ℝ × M => diracAt he σ (As q.1) q.2
    unfold diracAt halfDivergence
    refine (continuous_finsetSum Finset.univ fun b _ => continuous_finsetSum Finset.univ fun a _ =>
      (hc a b).smul continuous_const).add ((Continuous.const_smul
        (continuous_finsetSum Finset.univ fun b _ => continuous_finsetSum Finset.univ fun a _ =>
          ((hd a b).add (((continuous_frameDivergence he b).comp continuous_snd).mul
            (hc a b))).smul (continuous_const (y := σ a))) (1 / 2 : ℝ)).clm_comp continuous_const)
  · refine continuous_fieldOp_family he (B := fun s => gaugeTermAt σ e (As s) G G') ?_
      fun s f => coeFn_gaugeTerm he (hA s) h f
    exact (h.smooth'.continuous.comp continuous_snd).clm_comp (continuous_finsetSum Finset.univ fun b _ =>
      continuous_finsetSum Finset.univ fun a _ =>
        (hc a b).smul (continuous_const.clm_comp ((continuous_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn he b).continuous h.smooth (by simp)).comp
            continuous_snd)))

/-- A constant change of the values which commutes with the Clifford operators keeps the flow. -/
theorem gaugeFlow_conj (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (h : IsGaugeField (I := I) σ G G') (V : F ≃ₗᵢ[ℝ] F)
    (hV : ∀ a v, V (σ a v) = σ a (V v))
    (hV' : ∀ a v, V.symm (σ a v) = σ a (V.symm v)) :
    gaugeFlow he hA (((isGaugeField_const V hV).comp h).comp (isGaugeField_const V.symm hV')) =
      gaugeFlow he hA h := by
  have hc := isGaugeField_const (I := I) (M := M) V hV
  have hc' := isGaugeField_const (I := I) (M := M) V.symm hV'
  have h1 := gaugeFlow_comp hσ he hA (hc.comp h) hc'
  have h2 := gaugeFlow_comp hσ he hA hc h
  have h3 := gaugeFlow_const hσ he hA hc fun _ _ => rfl
  have h4 := gaugeFlow_const hσ he hA hc' fun _ _ => rfl
  rw [h1, h2, h3, h4]
  simp

end FarTopology.InstantonClosed
