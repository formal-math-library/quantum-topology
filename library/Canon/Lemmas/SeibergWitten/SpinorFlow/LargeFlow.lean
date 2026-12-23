import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.LargeTerm

/-!
# The flow between large terms

Let `B` be a field of symmetric invertible operators which anticommute with the Clifford operators
on a closed framed three-manifold, and `G` a field of isometries which commute with them.  The
spectral flow of the operators of Dirac type between large multiples of `B` and of `G⁻¹ B G` is that
of `G`, whatever bounded terms are added.

## Main result

* `SeibergWitten.SpinorFlow.exists_forall_boundedFlow_eq`
-/

open Set Filter MeasureTheory Manifold AffineMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.SpinorFlow

section Abstract

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j D : X →L[ℝ] 𝓗}
  {T K K' : 𝓗 →L[ℝ] 𝓗} {C t₀ t t' : ℝ}

/-- There is no flow between multiples of a term which have no kernel with any bounded term. -/
theorem boundedFlow_eq_zero_of_injective (hD : SpectralFlow.CompactResolvent j D)
    (hT : T ∈ symmOps 𝓗) (h : ∀ t ≥ t₀, ∀ K : 𝓗 →L[ℝ] 𝓗, ‖K‖ ≤ C →
      Function.Injective (perturbed j D (t • T + K)))
    (ht : t₀ ≤ t) (ht' : t₀ ≤ t') (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) (hC : ‖K‖ ≤ C)
    (hC' : ‖K'‖ ≤ C) : boundedFlow j D (t • T + K) (t' • T + K') = 0 := by
  refine segmentFlow_eq_zero (S := perturbed j D) convex_symmOps
    (continuous_perturbed j D).continuousOn (fun p hp => compactResolvent_perturbed hD hp)
      (add_mem_symmOps (smul_mem_symmOps hT t) hK) (add_mem_symmOps (smul_mem_symmOps hT t') hK')
        fun s hs => ?_
  have h1 : lineMap (t • T + K) (t' • T + K') s = (lineMap t t' s : ℝ) • T + lineMap K K' s := by
    simp only [lineMap_apply_module]
    module
  rw [h1, eigenCount_singleton_zero hD.injective (h _ ((convex_Ici t₀).lineMap_mem ht ht' hs) _ ?_),
    eigenCount_singleton_zero hD.injective (h t ht K hC)]
  simpa using (convex_closedBall (0 : 𝓗 →L[ℝ] 𝓗) C).lineMap_mem (by simpa using hC)
    (by simpa using hC') hs

/-- The flow from a large multiple of a term to one of its conjugate is that of the isometry. -/
theorem boundedFlow_eq_of_intertwines (hD : SpectralFlow.CompactResolvent j D)
    (hT : T ∈ symmOps 𝓗) {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {N : 𝓗 →L[ℝ] 𝓗} (hU : Intertwines j D j D U N)
    (h : ∀ t ≥ t₀, ∀ K : 𝓗 →L[ℝ] 𝓗, ‖K‖ ≤ C + ‖N‖ →
      Function.Injective (perturbed j D (t • T + K)))
    (ht : t₀ ≤ t) (ht' : t₀ ≤ t') (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) (hC : ‖K‖ ≤ C)
    (hC' : ‖K'‖ ≤ C) :
    boundedFlow j D (t • T + K) (t' • conjOp U T + K') = boundedFlow j D 0 N := by
  have hN := hU.mem_symmOps hD hD
  set L := conjOp U.symm (K' - N)
  have hL : L ∈ symmOps 𝓗 := conjOp_mem_symmOps _ fun v w => by
    simp [inner_sub_left, inner_sub_right, hK' v w, hN v w]
  have hLC : ‖L‖ ≤ C + ‖N‖ := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (K' - N)) fun v => ?_).trans
      ((norm_sub_le _ _).trans (by gcongr))
    rw [conjOp_apply, LinearIsometryEquiv.norm_map, ← U.symm.norm_map v]
    exact (K' - N).le_opNorm _
  have h1 := boundedFlow_eq_zero_of_injective hD hT h ht ht' hK hL (hC.trans (by simp)) hLC
  have hA := add_mem_symmOps (smul_mem_symmOps hT t) hK
  have hE := add_mem_symmOps (smul_mem_symmOps hT t') hL
  have hE' := add_mem_symmOps (smul_mem_symmOps (conjOp_mem_symmOps U hT) t') hK'
  have h2 := hU.boundedFlow_map hD hD zero_mem_symmOps hE
  have h3 : N + conjOp U 0 = N := by ext; simp
  have h4 : N + conjOp U (t' • T + L) = t' • conjOp U T + K' := by
    ext v
    simp only [L, conjOp_apply, add_apply, smul_apply, sub_apply, map_add, map_sub, map_smul,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]
    abel
  rw [h3, h4] at h2
  have h5 := boundedFlow_add hD hA zero_mem_symmOps hN
  have h6 := boundedFlow_add hD hA hN hE'
  have h7 := boundedFlow_add hD hA zero_mem_symmOps hE
  omega

end Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous field of injective operators on a compact space is bounded below. -/
theorem exists_forall_mul_norm_le_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {B : X → F →L[ℝ] F} (hB : Continuous B) (hi : ∀ x, Function.Injective (B x)) :
    ∃ c > 0, ∀ x v, c * ‖v‖ ≤ ‖B x v‖ := by
  obtain ⟨c, hc, h⟩ := (isCompact_univ.prod (isCompact_sphere (0 : F) 1)).exists_forall_le'
    (f := fun p : X × F => ‖B p.1 p.2‖) (a := 0) ((hB.comp continuous_fst).clm_apply
      continuous_snd).norm.continuousOn fun p hp => norm_pos_iff.2 <|
        (map_ne_zero_iff _ (hi p.1)).2 (ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩)
  refine ⟨c, hc, fun x v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 := h (x, ‖v‖⁻¹ • v) ⟨mem_univ _, by simp [norm_smul, hv]⟩
  rwa [map_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ (norm_pos_iff.2 hv),
    mul_comm] at h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : Fin 3 → F →L[ℝ] F}
  {B B' : M → F →L[ℝ] F} {T T' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}

/-- **The flow between large terms** which a field of isometries carries to each other is the flow
of the field. -/
theorem exists_forall_boundedFlow_eq (hσ : IsCliffordSystem σ)
    (hB : ContMDiff (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ B) (hs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    (ha : ∀ x k v, B x (σ k v) = -σ k (B x v)) (hi : ∀ x, Function.Injective (B x))
    {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := 𝓡 3) σ G G')
    (hB' : ∀ x v, B' x v = G' x (B x (G x v))) (hT : ∀ f, T f =ᵐ[frameVolume e] fun x => B x (f x))
    (hT' : ∀ f, T' f =ᵐ[frameVolume e] fun x => B' x (f x)) (C : ℝ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ t' ≥ t₀, ∀ K ∈ symmOps (Lp F 2 (frameVolume e)),
      ∀ K' ∈ symmOps (Lp F 2 (frameVolume e)), ‖K‖ ≤ C → ‖K'‖ ≤ C →
        boundedFlow (jetValue he F) (diracL he σ _ isFrameChange_one)
          (t • T + K) (t' • T' + K') = gaugeFlow he isFrameChange_one hG := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he isFrameChange_one
  obtain ⟨c, hc, hn⟩ := exists_forall_mul_norm_le_apply hB.continuous hi
  obtain ⟨t₀, h⟩ := exists_forall_mul_norm_le he hσ hB hs ha hc hn hT
    (C + ‖gaugeTerm he isFrameChange_one hG‖)
  obtain rfl : T' = conjOp (gaugeIsometry he hG) T := by
    refine ContinuousLinearMap.ext fun f => (gaugeIsometry he hG).injective (Lp.ext ?_)
    rw [conjOp_apply, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [coeFn_gaugeIsometry he hG (T' f), hT' f, hT (gaugeIsometry he hG f),
      coeFn_gaugeIsometry he hG f] with x h1 h2 h3 h4
    rw [h1, h2, hB', hG.apply_inv, h3, h4]
  refine ⟨max 1 t₀, fun t ht t' ht' K hK K' hK' hKC hKC' => boundedFlow_eq_of_intertwines hcr
    (mem_symmOps_of_forall_ae_eq hs hT) (intertwines_fieldIsometry hσ he isFrameChange_one hG)
      (fun r hr L hL => (injective_iff_map_eq_zero _).2 fun a h0 => ?_) ht ht' hK hK' hKC hKC'⟩
  have h1 := h r ((le_max_right _ _).trans hr) L hL a
  have h2 : 0 < c * r / 2 := by
    have := (le_max_left _ _).trans hr
    positivity
  rw [h0, norm_zero] at h1
  exact (map_eq_zero_iff _ hcr.injective).1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 h2))

end SeibergWitten.SpinorFlow
