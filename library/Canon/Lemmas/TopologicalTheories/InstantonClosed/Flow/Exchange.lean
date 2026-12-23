/-
Excision of the flow of a field of isometries.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SwapIsometry

/-!
# Excision

Let two closed manifolds have pieces identified frame to frame and let a field of isometries on
each be the identity off a compact part of the piece and correspond on it.  The exchange through
the piece commutes with the pair of operators up to a bounded term and carries one field to the
other, so the two fields have one flow.

## Main results

* `FarTopology.InstantonClosed.exists_intertwines_swap`: the exchange intertwines.
* `FarTopology.InstantonClosed.gaugeFlow_eq_of_piece`: excision.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow.CompactResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Fin 3 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace I y}
  {τ : OpenPartialHomeomorph M N} {σ : Fin 3 → F →L[ℝ] F}

/-- The exchange with its cut-off functions, as maps on pairs. -/
def IsSwap (τ : OpenPartialHomeomorph M N) (χ ψ : M → ℝ) (χ' ψ' : N → ℝ)
    (U : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f))) : Prop :=
  (∀ z, U (U z) = z) ∧
    (∀ z, (U z).ofLp.1 =ᵐ[frameVolume e] fun x =>
      ψ x • z.ofLp.1 x + χ x • z.ofLp.2 (τ x)) ∧
    ∀ z, (U z).ofLp.2 =ᵐ[frameVolume f] fun y =>
      χ' y • z.ofLp.1 (τ.symm y) - ψ' y • z.ofLp.2 y

omit [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- The jet of zero is zero. -/
theorem smoothJet_zero (he : IsLocalFrameOn I E ∞ e univ) :
    smoothJet (F := F) he ⟨fun _ => 0, contMDiff_const⟩ = 0 :=
  SeibergWitten.injective_jetValue he <| by
    rw [map_zero]
    exact Lp.ext ((coeFn_smoothJet he _).trans (Lp.coeFn_zero ..).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The operator of a sum. -/
theorem diracFun_add (he : IsLocalFrameOn I E ∞ e univ) {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    {u v : M → F} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, F) u x)
    (hv : MDifferentiableAt I 𝓘(ℝ, F) v x) :
    diracFun he σ A (fun y => u y + v y) x = diracFun he σ A u x + diracFun he σ A v x := by
  simp only [diracFun, ← map_add, frameDeriv_fun_add e _ hu hv]
  rfl

/-- Pairs of smooth functions are a core of a pair of operators. -/
theorem hasCore_smoothPair (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) :
    HasCore (pairOp (SeibergWitten.jetValue he F) (SeibergWitten.jetValue hf F))
      (pairOp (diracL he σ _ isFrameChange_one) (diracL hf σ _ isFrameChange_one))
      (fun p : SmoothFun F I M × SmoothFun F I N => (smoothJet he p.1, smoothJet hf p.2)) := by
  intro h k hw
  refine hasCore_pairOp (hasCore_smoothJet hσ he isFrameChange_one)
    (hasCore_smoothJet hσ hf isFrameChange_one) h k fun i => ?_
  rcases i with φ | w
  · simpa [smoothJet_zero hf] using hw (φ, ⟨fun _ => 0, contMDiff_const⟩)
  · simpa [smoothJet_zero he] using hw (⟨fun _ => 0, contMDiff_const⟩, w)

/-- The combination `a φ + b w ∘ τ` of smooth functions. -/
def pieceCombine (hτ : IsFrameIdentification e f τ) {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hsub : tsupport b ⊆ τ.source) (φ : SmoothFun F I M)
    (w : SmoothFun F I N) : SmoothFun F I M :=
  ⟨fun x => a x • φ.1 x + b x • w.1 (τ x),
    (ha.smul φ.2).add (contMDiff_piece hτ.contMDiffOn hb hsub w.2)⟩

/-- The value of the jet of a combination. -/
theorem coeFn_pieceCombine (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hτ : IsFrameIdentification e f τ) {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hsub : tsupport b ⊆ τ.source) (φ : SmoothFun F I M)
    (w : SmoothFun F I N) :
    (SeibergWitten.jetValue he F) (smoothJet he (pieceCombine hτ ha hb hsub φ w)) =ᵐ[frameVolume e]
      fun x =>
      a x • (SeibergWitten.jetValue he F) (smoothJet he φ) x + b x • (SeibergWitten.jetValue hf F)
        (smoothJet hf w) (τ x) := by
  filter_upwards [coeFn_smoothJet he (pieceCombine hτ ha hb hsub φ w), coeFn_smoothJet he φ,
    hτ.ae_eq_comp (coeFn_smoothJet hf w)] with x h1 h2 h3
  rw [h1, h2]
  by_cases hs : x ∈ τ.source
  · rw [h3 hs]
    rfl
  · simp [pieceCombine, image_eq_zero_of_notMem_tsupport fun h => hs (hsub h)]

/-- The operator on a combination. -/
theorem coeFn_diracL_pieceCombine (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ) {a b : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hsub : tsupport b ⊆ τ.source)
    (φ : SmoothFun F I M) (w : SmoothFun F I N) :
    (diracL he σ _ isFrameChange_one) (smoothJet he (pieceCombine hτ ha hb hsub φ w))
      =ᵐ[frameVolume e] fun x =>
      a x • (diracL he σ _ isFrameChange_one) (smoothJet he φ) x + b x • (diracL hf σ _
        isFrameChange_one) (smoothJet hf w) (τ x) +
        (symbolTerm σ e a x ((SeibergWitten.jetValue he F) (smoothJet he φ) x) +
          symbolTerm σ e b x ((SeibergWitten.jetValue hf F) (smoothJet hf w) (τ x))) := by
  filter_upwards [coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one
      (pieceCombine hτ ha hb hsub φ w),
    coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one φ, coeFn_smoothJet he φ,
    hτ.ae_eq_comp (coeFn_diracL_smoothJet (σ := σ) hf isFrameChange_one w),
    hτ.ae_eq_comp (coeFn_smoothJet hf w)] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  show diracFun he σ _ (fun y => a y • φ.1 y + b y • w.1 (τ y)) x = _
  have hm : MDifferentiableAt I 𝓘(ℝ, F) (fun y => a y • φ.1 y) x :=
    (ha.smul φ.2).mdifferentiableAt (by simp)
  rw [diracFun_add he hm
      ((contMDiff_piece hτ.contMDiffOn hb hsub w.2).mdifferentiableAt (by simp)),
    diracFun_smul he ha φ.2, diracFun_piece he hf hτ hb hsub w.2]
  by_cases hs : x ∈ τ.source
  · rw [h4 hs, h5 hs]
    abel
  · have h0 : x ∉ tsupport b := fun h => hs (hsub h)
    have h6 : symbolTerm σ e b x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      h0 ((continuous_symbolTerm he σ hb).2 h)
    simp only [image_eq_zero_of_notMem_tsupport h0, h6, zero_smul, _root_.zero_apply]
    abel

omit [T2Space M] [T2Space N] [BoundarylessManifold I N] in
/-- A bounded operator which is a field plus a field read through the piece. -/
theorem exists_blockOp (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hτ : IsFrameIdentification e f τ) {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hsub : tsupport b ⊆ τ.source) (σ : Fin 3 → F →L[ℝ] F) :
    ∃ B : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) →L[ℝ]
        Lp F 2 (frameVolume e),
      ∀ z, B z =ᵐ[frameVolume e] fun x =>
        symbolTerm σ e a x (z.ofLp.1 x) + symbolTerm σ e b x (z.ofLp.2 (τ x)) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have := SeibergWitten.secondCountableTopology_of_compact he
  have sa := continuous_symbolTerm he σ ha
  have sb := continuous_symbolTerm he σ hb
  obtain ⟨T, hT⟩ := exists_pieceOp hτ sb.1 (sb.2.trans hsub)
  refine ⟨(fieldOp (V := F) (W := F) (frameVolume e) ⟨symbolTerm σ e a, sa.1⟩).coprod T ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp F 2 (frameVolume e))
      (Lp F 2 (frameVolume f))).toContinuousLinearMap, fun z => ?_⟩
  filter_upwards [Lp.coeFn_add
      (fieldOp (V := F) (W := F) (frameVolume e) ⟨symbolTerm σ e a, sa.1⟩ z.ofLp.1) (T z.ofLp.2),
    coeFn_fieldOp (V := F) (W := F) (frameVolume e) ⟨symbolTerm σ e a, sa.1⟩ z.ofLp.1,
    hT z.ofLp.2] with x h1 h2 h3
  exact h1.trans (by rw [Pi.add_apply, h2, h3]; rfl)

omit [T2Space M] [T2Space N] [BoundarylessManifold I M] [BoundarylessManifold I N] in
/-- An involution which exchanges a core up to a bounded term intertwines. -/
theorem intertwines_of_involution {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} (hcr : SpectralFlow.CompactResolvent j T) {C : Type*} {c : C → X}
    (hc : HasCore j T c) (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗) (hUU : ∀ z, U (U z) = z) (B : 𝓗 →L[ℝ] 𝓗)
    (key : ∀ p, ∃ q, j (c q) = U (j (c p)) ∧ T (c q) = U (T (c p)) + B (j (c p))) :
    Intertwines j T j T U ((U.toContinuousLinearEquiv : 𝓗 →L[ℝ] 𝓗) ∘L B) := by
  refine intertwines_of_hasCore hcr hcr hc hc U _ (fun i' => ?_) fun i => ?_
  · obtain ⟨q, hq1, -⟩ := key i'
    obtain ⟨r, hr1, hr2⟩ := key q
    rw [hq1, hUU] at hr1
    refine ⟨c q, by rw [hq1, hUU], ?_⟩
    rw [← hcr.injective hr1, hr2]
    simp [map_add, hUU]
  · obtain ⟨q, hq1, hq2⟩ := key i
    refine ⟨c q, hq1, hq2.trans ?_⟩
    simp [map_add, hUU]

omit [BoundarylessManifold I M] [BoundarylessManifold I N] [T2Space M] [T2Space N]
  [CompactSpace M] [CompactSpace N] [FiniteDimensional ℝ F] in
/-- The bounded map of pairs of two maps, the second taking the pair in the other order. -/
theorem exists_crossMap
    (B₁ : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) →L[ℝ] Lp F 2 (frameVolume e))
    (B₂ : WithLp 2 (Lp F 2 (frameVolume f) × Lp F 2 (frameVolume e)) →L[ℝ]
      Lp F 2 (frameVolume f)) :
    ∃ B : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) →L[ℝ]
        WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)),
      ∀ z, (B z).ofLp = (B₁ z, B₂ (WithLp.toLp 2 (z.ofLp.2, z.ofLp.1))) := by
  let sw := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp F 2 (frameVolume e)) (Lp F 2 (frameVolume f))
  let sw' := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp F 2 (frameVolume f)) (Lp F 2 (frameVolume e))
  let flip : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) →L[ℝ]
      WithLp 2 (Lp F 2 (frameVolume f) × Lp F 2 (frameVolume e)) :=
    sw'.symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _) ∘L
      sw.toContinuousLinearMap
  exact ⟨sw.symm.toContinuousLinearMap ∘L B₁.prod (B₂ ∘L flip), fun z => rfl⟩

/-- The exchange of the values of jets of smooth functions. -/
theorem pairOp_jetValue_swap (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ)
    {χ ψ : M → ℝ} {χ' ψ' : N → ℝ} (hp : IsExchangePair I τ χ ψ χ' ψ')
    {U : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f))}
    (hU : IsSwap τ χ ψ χ' ψ' U) (φ : SmoothFun F I M) (w : SmoothFun F I N) :
    WithLp.toLp 2
        ((SeibergWitten.jetValue he F) (smoothJet he
          (pieceCombine hτ hp.smooth_compl hp.smooth hp.tsupport_subset φ w)),
        (SeibergWitten.jetValue hf F) (smoothJet hf
          (pieceCombine hτ.symm hp.smooth_compl'.neg hp.smooth' hp.tsupport_subset' w φ))) =
      U (WithLp.toLp 2 ((SeibergWitten.jetValue he F) (smoothJet he φ), (SeibergWitten.jetValue hf
        F) (smoothJet hf w))) := by
  refine (WithLp.ofLp_injective 2) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [coeFn_pieceCombine he hf hτ hp.smooth_compl hp.smooth hp.tsupport_subset φ w,
      hU.2.1 (WithLp.toLp 2 ((SeibergWitten.jetValue he F) (smoothJet he φ),
        (SeibergWitten.jetValue hf F) (smoothJet hf w)))] with x h1 h2
    exact h1.trans h2.symm
  · filter_upwards [coeFn_pieceCombine hf he hτ.symm hp.smooth_compl'.neg hp.smooth'
        hp.tsupport_subset' w φ,
      hU.2.2 (WithLp.toLp 2 ((SeibergWitten.jetValue he F) (smoothJet he φ),
        (SeibergWitten.jetValue hf F) (smoothJet hf w)))] with y h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [neg_smul, neg_add_eq_sub]

/-- **The exchange intertwines the pair of operators with itself.** -/
theorem exists_intertwines_swap (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ)
    {χ ψ : M → ℝ} {χ' ψ' : N → ℝ} (hp : IsExchangePair I τ χ ψ χ' ψ')
    {U : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f))}
    (hU : IsSwap τ χ ψ χ' ψ' U) :
    ∃ K, Intertwines (pairOp (SeibergWitten.jetValue he F) (SeibergWitten.jetValue hf F)) (pairOp
      (diracL he σ _ isFrameChange_one) (diracL hf σ _ isFrameChange_one))
      (pairOp (SeibergWitten.jetValue he F) (SeibergWitten.jetValue hf F)) (pairOp (diracL he σ _
        isFrameChange_one) (diracL hf σ _ isFrameChange_one)) U K := by
  have := completeSpace_frameSobolevJets (V := F) he
  have := completeSpace_frameSobolevJets (V := F) hf
  obtain ⟨B₁, hB₁⟩ := exists_blockOp hf he hτ hp.smooth_compl hp.smooth hp.tsupport_subset σ
  obtain ⟨B₂, hB₂⟩ :=
    exists_blockOp he hf hτ.symm hp.smooth_compl'.neg hp.smooth' hp.tsupport_subset' σ
  obtain ⟨B, hB⟩ := exists_crossMap B₁ B₂
  refine ⟨_, intertwines_of_involution
    (compactResolvent_pairOp (compactResolvent_diracL hσ he (isFrameChange_one (M := M)))
      (compactResolvent_diracL hσ hf (isFrameChange_one (M := N))))
    (hasCore_smoothPair hσ he hf) U hU.1 B ?_⟩
  rintro ⟨φ, w⟩
  refine ⟨(pieceCombine hτ hp.smooth_compl hp.smooth hp.tsupport_subset φ w,
    pieceCombine hτ.symm hp.smooth_compl'.neg hp.smooth' hp.tsupport_subset' w φ), ?_, ?_⟩
  · simp only [pairOp_apply]
    exact pairOp_jetValue_swap he hf hτ hp hU φ w
  simp only [pairOp_apply]
  generalize hv : (SeibergWitten.jetValue he F) (smoothJet he φ) = v
  generalize hu : (SeibergWitten.jetValue hf F) (smoothJet hf w) = u
  generalize hv' : (diracL he σ _ isFrameChange_one) (smoothJet he φ) = v'
  generalize hu' : (diracL hf σ _ isFrameChange_one) (smoothJet hf w) = u'
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;>
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, hB] <;>
    refine Lp.ext ?_
  · filter_upwards [coeFn_diracL_pieceCombine (σ := σ) he hf hτ hp.smooth_compl hp.smooth
        hp.tsupport_subset φ w, hU.2.1 (WithLp.toLp 2 (v', u')),
      Lp.coeFn_add (U (WithLp.toLp 2 (v', u'))).ofLp.1 (B₁ (WithLp.toLp 2 (v, u))),
      hB₁ (WithLp.toLp 2 (v, u))] with x h1 h2 h3 h4
    rw [hv, hu, hv', hu'] at h1
    rw [h1, h3, Pi.add_apply, h2, h4]
  · filter_upwards [coeFn_diracL_pieceCombine (σ := σ) hf he hτ.symm hp.smooth_compl'.neg
        hp.smooth' hp.tsupport_subset' w φ, hU.2.2 (WithLp.toLp 2 (v', u')),
      Lp.coeFn_add (U (WithLp.toLp 2 (v', u'))).ofLp.2 (B₂ (WithLp.toLp 2 (u, v))),
      hB₂ (WithLp.toLp 2 (u, v))] with y h1 h2 h3 h4
    rw [hv, hu, hv', hu'] at h1
    rw [h1, h3, Pi.add_apply, h2, h4, neg_smul, neg_add_eq_sub]

omit [T2Space M] [T2Space N] in
/-- The exchange carries a pair of fields to a pair of fields. -/
theorem swap_gaugeIsometry (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ)
    {χ ψ : M → ℝ} {χ' ψ' : N → ℝ} (hp : IsExchangePair I τ χ ψ χ' ψ')
    {U : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f)) ≃ₗᵢ[ℝ]
      WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f))}
    (hU : IsSwap τ χ ψ χ' ψ' U) {G G' : M → F →L[ℝ] F} {H₂ H₂' : N → F →L[ℝ] F}
    (hG : IsGaugeField (I := I) σ G G') (hH : IsGaugeField (I := I) σ H₂ H₂')
    (hGψ : ∀ x, ψ x ≠ 0 → ∀ v, G x v = v) (hHψ : ∀ y, ψ' y ≠ 0 → ∀ v, H₂ y v = v)
    (heq : ∀ x ∈ τ.source, ∀ v, H₂ (τ x) v = G x v)
    (z : WithLp 2 (Lp F 2 (frameVolume e) × Lp F 2 (frameVolume f))) :
    U (pairIsometry (gaugeIsometry he hG) (LinearIsometryEquiv.refl ℝ _) (U z)) =
      pairIsometry (LinearIsometryEquiv.refl ℝ _) (gaugeIsometry hf hH) z := by
  set v := z.ofLp.1
  set w := z.ofLp.2
  obtain ⟨a, b, hab⟩ : ∃ a b, U z = WithLp.toLp 2 (a, b) := ⟨_, _, rfl⟩
  have ha := hU.2.1 z
  have hb := hU.2.2 z
  rw [hab] at ha hb ⊢
  rw [pairIsometry_apply, show z = WithLp.toLp 2 (v, w) from rfl, pairIsometry_apply]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]
  have hψsmul : ∀ x u, ψ x • G x u = ψ x • u := fun x u => by
    by_cases h : ψ x = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hGψ x h]
  have hψsmul' : ∀ y u, ψ' y • H₂ y u = ψ' y • u := fun y u => by
    by_cases h : ψ' y = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hHψ y h]
  refine (WithLp.ofLp_injective 2) (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [hU.2.1 (WithLp.toLp 2 (gaugeIsometry he hG a, b)),
      coeFn_gaugeIsometry he hG a, ha, hτ.ae_eq_comp hb] with x h1 h2 h3 h4
    refine h1.trans ?_
    show ψ x • gaugeIsometry he hG a x + χ x • b (τ x) = v x
    rw [h2, hψsmul, h3]
    by_cases hs : x ∈ τ.source
    · rw [h4 hs, hp.apply_eq x hs, hp.apply_compl_eq x hs, τ.left_inv hs]
      linear_combination (norm := module) congrArg (fun r : ℝ => r • v x) (hp.sum_sq x)
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset h)
      have h5 : ψ x * ψ x = 1 := by linear_combination hp.sum_sq x - h0 * χ x
      rw [h0, zero_smul, zero_smul, add_zero, add_zero, smul_smul, h5, one_smul]
  · filter_upwards [hU.2.2 (WithLp.toLp 2 (gaugeIsometry he hG a, b)),
      hτ.symm.ae_eq_comp (coeFn_gaugeIsometry he hG a), hτ.symm.ae_eq_comp ha, hb,
      coeFn_gaugeIsometry hf hH w] with y h1 h2 h3 h4 h5
    refine h1.trans ?_
    show χ' y • gaugeIsometry he hG a (τ.symm y) - ψ' y • b y = gaugeIsometry hf hH w y
    rw [h4, h5]
    show _ - ψ' y • (χ' y • v (τ.symm y) - ψ' y • w y) = _
    by_cases hs : y ∈ τ.target
    · have hx := τ.map_target hs
      have hy := τ.right_inv hs
      have hc : χ (τ.symm y) = χ' y := by rw [← hp.apply_eq _ hx, hy]
      have hd : ψ (τ.symm y) = ψ' y := by rw [← hp.apply_compl_eq _ hx, hy]
      rw [h2 hs, h3 hs, map_add, map_smul, map_smul, hψsmul, hc, hd, ← heq _ hx (w (τ (τ.symm y))),
        hy]
      linear_combination (norm := module) congrArg (fun r : ℝ => r • H₂ y (w y)) (hp.sum_sq' y) +
        ψ' y • (hψsmul' y (w y)).symm
    · have h0 : χ' y = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hp.tsupport_subset' h)
      have h6 : ψ' y * ψ' y = 1 := by linear_combination hp.sum_sq' y - h0 * χ' y
      rw [h0, zero_smul, zero_smul, zero_sub, zero_sub, smul_neg, neg_neg, smul_smul, h6,
        one_smul, hHψ y fun e => by simp [e] at h6]

/-- **Excision**: fields which are the identity off a compact part of the piece and correspond on
it have one flow. -/
theorem gaugeFlow_eq_of_piece (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hτ : IsFrameIdentification e f τ)
    {G G' : M → F →L[ℝ] F} {H₂ H₂' : N → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G')
    (hH : IsGaugeField (I := I) σ H₂ H₂') {K : Set M} (hK : IsCompact K) (hKs : K ⊆ τ.source)
    (hGK : ∀ x ∉ K, ∀ v, G x v = v) (hHK : ∀ y ∉ τ '' K, ∀ v, H₂ y v = v)
    (heq : ∀ x ∈ τ.source, ∀ v, H₂ (τ x) v = G x v) :
    gaugeFlow he isFrameChange_one hG = gaugeFlow hf isFrameChange_one hH := by
  have := completeSpace_frameSobolevJets (V := F) he
  have := completeSpace_frameSobolevJets (V := F) hf
  obtain ⟨χ, ψ, χ', ψ', hp, hψ, hψ'⟩ := exists_cutoffPair hτ hK hKs
  obtain ⟨U, hU⟩ := exists_swapIsometry (F := F) he hf hτ hp
  obtain ⟨K₀, hK₀⟩ := exists_intertwines_swap hσ he hf hτ hp hU
  have hM := compactResolvent_diracL hσ he (isFrameChange_one (M := M))
  have hN := compactResolvent_diracL hσ hf (isFrameChange_one (M := N))
  have hcr := compactResolvent_pairOp hM hN
  have iG := intertwines_fieldIsometry hσ he isFrameChange_one hG
  have iH := intertwines_fieldIsometry hσ hf isFrameChange_one hH
  have hW₁ := iG.pair (Intertwines.refl (SeibergWitten.jetValue hf F) (diracL hf σ _
    isFrameChange_one))
  have hW₂ := (Intertwines.refl (SeibergWitten.jetValue he F) (diracL he σ _
    isFrameChange_one)).pair iH
  have hcomp := (hK₀.symm hcr.injective).trans (hW₁.trans hK₀)
  have heqU := Intertwines.unique hcr hcr (fun z => ?_) hcomp hW₂
  · have h := hW₁.flow_conj hcr hcr hK₀
    rw [heqU, boundedFlow_pair_left hM hN (iG.mem_symmOps hM hM),
      boundedFlow_pair_right hM hN (iH.mem_symmOps hN hN)] at h
    exact h.symm
  · have hz : U.symm z = U z := U.injective (by rw [U.apply_symm_apply, hU.1])
    simp only [LinearIsometryEquiv.trans_apply, hz]
    exact swap_gaugeIsometry he hf hτ hp hU hG hH (fun x hx => hGK x (hψ x hx))
      (fun y hy => hHK y (hψ' y hy)) heq z

end FarTopology.InstantonClosed
