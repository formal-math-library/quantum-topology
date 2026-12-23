/-
Relative spectral flows of isometries which intertwine operators with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence
import Canon.Lemmas.SpectralFlow.CompactResolvent.Excision

/-!
# Relative flows of isometries

Let `T` be self-adjoint with compact resolvent.  An isometry `U` intertwines `T` with `T'` up to
the bounded term `K` if it carries the domain of `T` onto that of `T'` and `U⁻¹ T' U = T + K`.
For `T' = T` the flow from `T` to `T + K` is additive in `U`, is kept by conjugation and by
homotopies of either, and is not changed by a further summand on which `U` is the identity.
These rules contain the excision of spectral flows of gauge transformations.

## Main results

* `FarTopology.InstantonClosed.Intertwines.trans`: intertwining maps compose.
* `FarTopology.InstantonClosed.Intertwines.flow_trans`: additivity.
* `FarTopology.InstantonClosed.Intertwines.flow_conj`: invariance under conjugation.
* `FarTopology.InstantonClosed.Intertwines.flow_eq_of_homotopy`: homotopy invariance.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

variable {X X' X'' 𝓗 𝓗' 𝓗'' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup X''] [NormedSpace ℝ X'']
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']
  [NormedAddCommGroup 𝓗''] [InnerProductSpace ℝ 𝓗'']

/-- The symmetric bounded operators. -/
def symmOps (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] : Set (𝓗 →L[ℝ] 𝓗) :=
  {K | ∀ v w, ⟪K v, w⟫ = ⟪v, K w⟫}

/-- The symmetric bounded operators form a convex set. -/
theorem convex_symmOps : Convex ℝ (symmOps 𝓗) := by
  intro K hK L hL a b _ _ _ v w
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hK v w, hL v w]

/-- Zero is symmetric. -/
theorem zero_mem_symmOps : (0 : 𝓗 →L[ℝ] 𝓗) ∈ symmOps 𝓗 := fun v w => by simp

/-- Multiples of symmetric operators are symmetric. -/
theorem smul_mem_symmOps {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (c : ℝ) :
    c • K ∈ symmOps 𝓗 := fun v w => by
  simp only [_root_.smul_apply, real_inner_smul_left, real_inner_smul_right, hK v w]

/-- Sums of symmetric operators are symmetric. -/
theorem add_mem_symmOps {K L : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) :
    K + L ∈ symmOps 𝓗 := fun v w => by
  simp only [_root_.add_apply, inner_add_left, inner_add_right, hK v w, hL v w]

/-- The operator `T + K` for a bounded `K`. -/
def perturbed (j T : X →L[ℝ] 𝓗) (K : 𝓗 →L[ℝ] 𝓗) : X →L[ℝ] 𝓗 := T + K ∘L j

/-- The value of the perturbed operator. -/
theorem perturbed_apply (j T : X →L[ℝ] 𝓗) (K : 𝓗 →L[ℝ] 𝓗) (a : X) :
    perturbed j T K a = T a + K (j a) := rfl

/-- The unperturbed operator. -/
@[simp]
theorem perturbed_zero (j T : X →L[ℝ] 𝓗) : perturbed j T 0 = T := by
  ext a; simp [perturbed_apply]

/-- The perturbed operator depends continuously on the perturbation. -/
theorem continuous_perturbed (j T : X →L[ℝ] 𝓗) : Continuous (perturbed j T) :=
  continuous_const.add (continuous_id.clm_comp continuous_const)

/-- A bounded symmetric perturbation keeps compact resolvent. -/
theorem compactResolvent_perturbed [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
    (h : CompactResolvent j T) {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) :
    CompactResolvent j (perturbed j T K) :=
  h.add (h.isCompactOperator.clm_comp K) fun a b => hK (j a) (j b)

/-- The flow from `T + K` to `T + K'`. -/
def boundedFlow (j T : X →L[ℝ] 𝓗) (K K' : 𝓗 →L[ℝ] 𝓗) : ℤ :=
  segmentFlow j (perturbed j T) K K'

/-- The flows of bounded perturbations form a cocycle. -/
theorem boundedFlow_add [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
    (h : CompactResolvent j T) {K K' K'' : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (hK'' : K'' ∈ symmOps 𝓗) :
    boundedFlow j T K K' + boundedFlow j T K' K'' = boundedFlow j T K K'' := by
  unfold boundedFlow
  exact segmentFlow_add (S := perturbed j T) (C := symmOps 𝓗) convex_symmOps
    (continuous_perturbed j T).continuousOn
    (fun p hp => compactResolvent_perturbed h hp) hK hK' hK''

/-- A constant segment has no flow. -/
theorem boundedFlow_self [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
    (h : CompactResolvent j T) {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) :
    boundedFlow j T K K = 0 := by
  have := boundedFlow_add h hK hK hK
  omega

/-- The conjugate `U⁻¹ L U` of a bounded operator by an isometry. -/
def conjOp (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (L : 𝓗' →L[ℝ] 𝓗') : 𝓗 →L[ℝ] 𝓗 :=
  (U.symm.toContinuousLinearEquiv : 𝓗' →L[ℝ] 𝓗) ∘L L ∘L
    (U.toContinuousLinearEquiv : 𝓗 →L[ℝ] 𝓗')

/-- The value of a conjugate operator. -/
@[simp]
theorem conjOp_apply (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (L : 𝓗' →L[ℝ] 𝓗') (v : 𝓗) :
    conjOp U L v = U.symm (L (U v)) := rfl

/-- Conjugation keeps symmetry. -/
theorem conjOp_mem_symmOps (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') {L : 𝓗' →L[ℝ] 𝓗'} (hL : L ∈ symmOps 𝓗') :
    conjOp U L ∈ symmOps 𝓗 := fun v w => by
  rw [conjOp_apply, conjOp_apply, ← U.inner_map_map, U.apply_symm_apply, hL, ← U.inner_map_map v,
    U.apply_symm_apply]

/-- The isometry `U` carries the domain of `T` onto that of `T'` and `U⁻¹ T' U = T + K`. -/
structure Intertwines (j T : X →L[ℝ] 𝓗) (j' T' : X' →L[ℝ] 𝓗') (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗')
    (K : 𝓗 →L[ℝ] 𝓗) : Prop where
  /-- The domain is carried into the domain and the operator to the operator. -/
  map : ∀ a, ∃ a', j' a' = U (j a) ∧ T' a' = U (T a + K (j a))
  /-- The domain is carried onto the domain. -/
  inv : ∀ a', ∃ a, j' a' = U (j a)

namespace Intertwines

variable {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {j'' T'' : X'' →L[ℝ] 𝓗''}
  {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'} {K : 𝓗 →L[ℝ] 𝓗}

/-- The identity intertwines an operator with its perturbation. -/
theorem refl_perturbed (j T : X →L[ℝ] 𝓗) (K : 𝓗 →L[ℝ] 𝓗) :
    Intertwines j T j (perturbed j T K) (LinearIsometryEquiv.refl ℝ 𝓗) K :=
  ⟨fun a => ⟨a, rfl, rfl⟩, fun a => ⟨a, rfl⟩⟩

/-- The identity intertwines an operator with itself. -/
theorem refl (j T : X →L[ℝ] 𝓗) : Intertwines j T j T (LinearIsometryEquiv.refl ℝ 𝓗) 0 := by
  simpa using refl_perturbed j T 0

/-- Intertwining maps compose, the terms adding up. -/
theorem trans {V : 𝓗' ≃ₗᵢ[ℝ] 𝓗''} {L : 𝓗' →L[ℝ] 𝓗'} (h : Intertwines j T j' T' U K)
    (h' : Intertwines j' T' j'' T'' V L) :
    Intertwines j T j'' T'' (U.trans V) (K + conjOp U L) := by
  refine ⟨fun a => ?_, fun a'' => ?_⟩
  · obtain ⟨a', h1, h2⟩ := h.map a
    obtain ⟨a'', h3, h4⟩ := h'.map a'
    refine ⟨a'', by rw [h3, h1]; rfl, ?_⟩
    rw [h4, h2, h1]
    simp [map_add, add_assoc]
  · obtain ⟨a', h1⟩ := h'.inv a''
    obtain ⟨a, h2⟩ := h.inv a'
    exact ⟨a, by rw [h1, h2]; rfl⟩

/-- Perturbations of the second operator are carried back. -/
theorem add (h : Intertwines j T j' T' U K) (L : 𝓗' →L[ℝ] 𝓗') :
    Intertwines j T j' (perturbed j' T' L) U (K + conjOp U L) :=
  h.trans (refl_perturbed j' T' L)

/-- The inverse intertwines. -/
theorem symm (hj' : Function.Injective j') (h : Intertwines j T j' T' U K) :
    Intertwines j' T' j T U.symm (-conjOp U.symm K) := by
  refine ⟨fun a' => ?_, fun a => ?_⟩
  · obtain ⟨a, ha⟩ := h.inv a'
    obtain ⟨b', h1, h2⟩ := h.map a
    obtain rfl := hj' (ha.trans h1.symm)
    refine ⟨a, by rw [ha, U.symm_apply_apply], ?_⟩
    rw [ha, h2]
    simp [map_add]
  · obtain ⟨a', h1, -⟩ := h.map a
    exact ⟨a', by rw [h1, U.symm_apply_apply]⟩

/-- The eigenspaces of `T'` are the images of those of `T + K`. -/
theorem eigenspace_eq_map (hj : Function.Injective j) (hj' : Function.Injective j')
    (h : Intertwines j T j' T' U K) (μ : ℝ) :
    SpectralFlow.eigenspace (toPMap j' T') μ =
      (SpectralFlow.eigenspace (toPMap j (perturbed j T K)) μ).map
        (U.toLinearEquiv : 𝓗 →ₗ[ℝ] 𝓗') := by
  choose f hf1 hf2 using h.map
  let L : X →ₗ[ℝ] X' :=
    { toFun := f
      map_add' := fun a b => hj' (by simp [hf1])
      map_smul' := fun c a => hj' (by simp [hf1]) }
  have hL : Function.Bijective L := by
    refine ⟨fun a b hab => hj (U.injective ?_), fun a' => ?_⟩
    · have := congrArg j' hab
      rwa [show j' (L a) = _ from hf1 a, show j' (L b) = _ from hf1 b] at this
    · obtain ⟨a, ha⟩ := h.inv a'
      exact ⟨a, hj' ((hf1 a).trans ha.symm)⟩
  exact eigenspace_toPMap_map hj hj' (LinearEquiv.ofBijective L hL) _
    (fun a => hf1 a) (fun a => hf2 a) U.injective μ

/-- The kernel of `T + K` has the dimension of that of `T'`. -/
theorem eigenCount_zero (hj : Function.Injective j) (hj' : Function.Injective j')
    (h : Intertwines j T j' T' U K) :
    eigenCount (toPMap j' T') {0} = eigenCount (toPMap j (perturbed j T K)) {0} := by
  unfold eigenCount
  rw [← Icc_self (0 : ℝ), spectralSubspace_Icc_self, spectralSubspace_Icc_self,
    h.eigenspace_eq_map hj hj' 0]
  exact LinearEquiv.finrank_map_eq U.toLinearEquiv _

variable [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗']

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- The term of an intertwining map between symmetric operators is symmetric. -/
theorem mem_symmOps (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (h : Intertwines j T j' T' U K) : K ∈ symmOps 𝓗 := by
  have h0 : ∀ a b, ⟪K (j a), j b⟫ = ⟪j a, K (j b)⟫ := fun a b => by
    obtain ⟨a', h1, h2⟩ := h.map a
    obtain ⟨b', h3, h4⟩ := h.map b
    have h5 := hT'.symm a' b'
    rw [h1, h2, h3, h4, U.inner_map_map, U.inner_map_map, inner_add_left, inner_add_right,
      hT.symm] at h5
    exact add_left_cancel h5
  have h1 : ∀ b, adjoint K (j b) = K (j b) := fun b => by
    rw [← sub_eq_zero]
    refine hT.eq_zero_of_forall_inner_incl fun a => ?_
    rw [inner_sub_left, adjoint_inner_left, sub_eq_zero, h0 b a]
  have h2 : ∀ v, adjoint K v = K v := fun v => by
    rw [← sub_eq_zero]
    refine hT.eq_zero_of_forall_inner_incl fun b => ?_
    rw [inner_sub_left, adjoint_inner_left, ← adjoint_inner_right, h1, sub_self]
  exact fun v w => by rw [← adjoint_inner_left, h2]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An intertwining map carries the flows along. -/
theorem boundedFlow_map (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (h : Intertwines j T j' T' U K) {L L' : 𝓗' →L[ℝ] 𝓗'} (hL : L ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') :
    boundedFlow j T (K + conjOp U L) (K + conjOp U L') = boundedFlow j' T' L L' := by
  have hflow := isSpectralFlow_segmentFlow (S := perturbed j' T') (C := symmOps 𝓗')
    convex_symmOps (continuous_perturbed j' T').continuousOn
    (fun p hp => compactResolvent_perturbed hT' hp) hL hL'
  unfold boundedFlow
  refine segmentFlow_eq ?_
  refine IsSpectralFlow.of_eigenspace_eq_map (V := 𝓗') (V' := 𝓗) U.toLinearEquiv.symm
    (fun t μ => ?_) hflow
  have hl : lineMap (K + conjOp U L) (K + conjOp U L') t = K + conjOp U (lineMap L L' t) := by
    ext v
    simp [lineMap_apply_module', map_add, map_smul, map_sub, smul_sub]
    abel
  rw [hl, (h.add (lineMap L L' t)).eigenspace_eq_map hT.injective hT'.injective μ,
    ← Submodule.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
  exact (Submodule.map_id _).symm

/-- **The relative flow is additive.** -/
theorem flow_trans (hT : CompactResolvent j T) {U V : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {K L : 𝓗 →L[ℝ] 𝓗}
    (h : Intertwines j T j T U K) (h' : Intertwines j T j T V L) :
    boundedFlow j T 0 (K + conjOp U L) = boundedFlow j T 0 K + boundedFlow j T 0 L := by
  have hK := h.mem_symmOps hT hT
  have hL := h'.mem_symmOps hT hT
  have hKL := add_mem_symmOps hK (conjOp_mem_symmOps U hL)
  rw [← boundedFlow_add hT zero_mem_symmOps hK hKL,
    ← h.boundedFlow_map hT hT zero_mem_symmOps hL]
  congr 2
  ext v
  simp

omit [CompleteSpace X'] in
/-- **The relative flow is kept by conjugation.** -/
theorem flow_conj (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    {W : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {N : 𝓗 →L[ℝ] 𝓗} (hW : Intertwines j T j T W N)
    (h : Intertwines j T j' T' U K) :
    boundedFlow j' T' 0 (-conjOp U.symm K + conjOp U.symm (N + conjOp W K)) =
      boundedFlow j T 0 N := by
  have hN := hW.mem_symmOps hT hT
  have hK := h.mem_symmOps hT hT'
  set P := N + conjOp W K
  have hP : P ∈ symmOps 𝓗 := add_mem_symmOps hN (conjOp_mem_symmOps W hK)
  have hs := h.symm hT'.injective
  have hK' := hs.mem_symmOps hT' hT
  have h1 := hs.boundedFlow_map hT' hT hK hP
  rw [show -conjOp U.symm K + conjOp U.symm K = 0 from neg_add_cancel _] at h1
  rw [h1, ← boundedFlow_add hT hK zero_mem_symmOps hP, ← boundedFlow_add hT zero_mem_symmOps hN hP]
  have h2 := hW.boundedFlow_map hT hT zero_mem_symmOps hK
  rw [show N + conjOp W 0 = N by ext v; simp] at h2
  rw [h2]
  have h3 := boundedFlow_add hT hK zero_mem_symmOps hK
  rw [boundedFlow_self hT hK] at h3
  omega

omit [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- **A homotopy of intertwining maps keeps the flow** when the terms vary continuously. -/
theorem flow_eq_of_homotopy {Us : ℝ → 𝓗 ≃ₗᵢ[ℝ] 𝓗} {Ks : ℝ → 𝓗 →L[ℝ] 𝓗}
    (hT : CompactResolvent j T) (hKs : ContinuousOn Ks (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Intertwines j T j T (Us s) (Ks s)) :
    boundedFlow j T 0 (Ks 0) = boundedFlow j T 0 (Ks 1) := by
  have hflow : ∀ s, boundedFlow j T 0 (Ks s) =
      segmentFlow j (fun z : ℝ => perturbed j T (z • Ks s)) 0 1 := fun s =>
    segmentFlow_congr j fun t => by simp [lineMap_apply_module']
  rw [hflow, hflow]
  refine segmentFlow_eq_of_homotopy (G := fun q : ℝ × ℝ => perturbed j T (q.2 • Ks q.1))
    (C := Icc 0 1) (convex_Icc 0 1) ?_
    (fun q hq => compactResolvent_perturbed hT
      (smul_mem_symmOps ((h q.1 hq.1).mem_symmOps hT hT) q.2))
    (by simp) (by simp) fun z hz θ hθ => ?_
  · exact (continuous_perturbed j T).comp_continuousOn
      (continuous_snd.continuousOn.smul (hKs.comp continuous_fst.continuousOn fun q hq => hq.1))
  · rcases hz with rfl | rfl
    · simp
    · simp only [one_smul]
      rw [← (h θ hθ).eigenCount_zero hT.injective hT.injective,
        ← (h 0 (by simp)).eigenCount_zero hT.injective hT.injective]

omit [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- **A homotopy of the operator keeps the flow** of a fixed isometry. -/
theorem flow_eq_of_operator_homotopy {Ts : ℝ → X →L[ℝ] 𝓗} {Ks : ℝ → 𝓗 →L[ℝ] 𝓗}
    {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hTs : ∀ s ∈ Icc (0 : ℝ) 1, CompactResolvent j (Ts s))
    (hc : ContinuousOn Ts (Icc 0 1)) (hKs : ContinuousOn Ks (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Intertwines j (Ts s) j (Ts s) U (Ks s)) :
    boundedFlow j (Ts 0) 0 (Ks 0) = boundedFlow j (Ts 1) 0 (Ks 1) := by
  set C : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  set G : ℝ × ℝ → X →L[ℝ] 𝓗 := fun q => perturbed j (Ts q.1) (q.2 • Ks q.1) with hG
  have hC : Convex ℝ C := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hcont : ContinuousOn G C := by
    refine (hc.comp continuous_fst.continuousOn fun q hq => hq.1).add ?_
    exact ((continuous_snd.continuousOn.smul
      (hKs.comp continuous_fst.continuousOn fun q hq => hq.1))).clm_comp continuousOn_const
  have hcr : ∀ q ∈ C, CompactResolvent j (G q) := fun q hq =>
    compactResolvent_perturbed (hTs _ hq.1)
      (smul_mem_symmOps ((h q.1 hq.1).mem_symmOps (hTs _ hq.1) (hTs _ hq.1)) q.2)
  have hside : ∀ s, boundedFlow j (Ts s) 0 (Ks s) = segmentFlow j G (s, 0) (s, 1) := fun s =>
    segmentFlow_congr j fun t => by simp [hG, lineMap_apply_module']
  have hedge : segmentFlow j G (0, 1) (1, 1) = segmentFlow j G (0, 0) (1, 0) := by
    refine segmentFlow_map hC hcont hcr (by simp [C]) (by simp [C]) U.toLinearEquiv.symm
      fun t ht μ => ?_
    have h01 : lineMap ((0 : ℝ), (1 : ℝ)) (1, 1) t = (t, 1) := by simp [lineMap_apply_module']
    have h00 : lineMap ((0 : ℝ), (0 : ℝ)) (1, 0) t = (t, 0) := by simp [lineMap_apply_module']
    rw [h01, h00]
    simp only [hG, one_smul, zero_smul, perturbed_zero]
    rw [(h t ht).eigenspace_eq_map (hTs t ht).injective (hTs t ht).injective μ,
      ← Submodule.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    exact (Submodule.map_id _).symm
  have h1 := segmentFlow_add hC hcont hcr (x := (0, 0)) (y := (0, 1)) (z := (1, 1))
    (by simp [C]) (by simp [C]) (by simp [C])
  have h2 := segmentFlow_add hC hcont hcr (x := (0, 0)) (y := (1, 0)) (z := (1, 1))
    (by simp [C]) (by simp [C]) (by simp [C])
  rw [hside, hside]
  omega

end Intertwines

/-- The isometry of a pair of isometries. -/
def pairIsometry {𝓚 𝓚' : Type*} [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚]
    [NormedAddCommGroup 𝓚'] [InnerProductSpace ℝ 𝓚'] (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (V : 𝓚 ≃ₗᵢ[ℝ] 𝓚') :
    WithLp 2 (𝓗 × 𝓚) ≃ₗᵢ[ℝ] WithLp 2 (𝓗' × 𝓚') where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (𝓗 × 𝓚)).trans
    ((U.toLinearEquiv.prodCongr V.toLinearEquiv).trans
      (WithLp.linearEquiv 2 ℝ (𝓗' × 𝓚')).symm)
  norm_map' z := by
    simp [WithLp.prod_norm_eq_of_L2]

/-- The value of the isometry of a pair. -/
@[simp]
theorem pairIsometry_apply {𝓚 𝓚' : Type*} [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚]
    [NormedAddCommGroup 𝓚'] [InnerProductSpace ℝ 𝓚'] (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (V : 𝓚 ≃ₗᵢ[ℝ] 𝓚')
    (v : 𝓗) (w : 𝓚) :
    pairIsometry U V (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (U v, V w) := rfl

/-- The bounded operator of a pair of bounded operators. -/
def pairBounded (K : 𝓗 →L[ℝ] 𝓗) (L : 𝓗' →L[ℝ] 𝓗') :
    WithLp 2 (𝓗 × 𝓗') →L[ℝ] WithLp 2 (𝓗 × 𝓗') :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗 𝓗').symm :
      𝓗 × 𝓗' →L[ℝ] WithLp 2 (𝓗 × 𝓗')) ∘L K.prodMap L ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗 𝓗' : WithLp 2 (𝓗 × 𝓗') →L[ℝ] 𝓗 × 𝓗')

/-- The value of the bounded operator of a pair. -/
@[simp]
theorem pairBounded_apply (K : 𝓗 →L[ℝ] 𝓗) (L : 𝓗' →L[ℝ] 𝓗') (v : 𝓗) (w : 𝓗') :
    pairBounded K L (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (K v, L w) := rfl

/-- Pairs of intertwining maps intertwine the pairs. -/
theorem Intertwines.pair {Z Z' 𝓚 𝓚' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚]
    [NormedAddCommGroup 𝓚'] [InnerProductSpace ℝ 𝓚'] {j T : X →L[ℝ] 𝓗}
    {j' T' : X' →L[ℝ] 𝓗'} {i S : Z →L[ℝ] 𝓚} {i' S' : Z' →L[ℝ] 𝓚'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'}
    {V : 𝓚 ≃ₗᵢ[ℝ] 𝓚'} {K : 𝓗 →L[ℝ] 𝓗} {L : 𝓚 →L[ℝ] 𝓚}
    (h : Intertwines j T j' T' U K) (h' : Intertwines i S i' S' V L) :
    Intertwines (pairOp j i) (pairOp T S) (pairOp j' i') (pairOp T' S') (pairIsometry U V)
      (pairBounded K L) := by
  refine ⟨fun a => ?_, fun a' => ?_⟩
  · obtain ⟨a', h1, h2⟩ := h.map a.1
    obtain ⟨b', h3, h4⟩ := h'.map a.2
    exact ⟨(a', b'), by simp [pairOp_apply, h1, h3],
      by simp [pairOp_apply, h2, h4, ← WithLp.toLp_add]⟩
  · obtain ⟨a, h1⟩ := h.inv a'.1
    obtain ⟨b, h2⟩ := h'.inv a'.2
    exact ⟨(a, b), by simp [pairOp_apply, h1, h2]⟩

variable [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗']

/-- A pair with the identity has the flow of the first member. -/
theorem boundedFlow_pair_left {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}
    (hT : CompactResolvent j T) (hT' : CompactResolvent j' T') {K : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) :
    boundedFlow (pairOp j j') (pairOp T T') 0 (pairBounded K 0) = boundedFlow j T 0 K := by
  have hS : Continuous fun z : ℝ => perturbed j T (z • K) :=
    (continuous_perturbed j T).comp (continuous_id.smul continuous_const)
  have h := segmentFlow_pairOp_left (j₂ := j') (T := T') (S := fun z : ℝ => perturbed j T (z • K))
    (convex_univ) hS.continuousOn
    (fun z _ => compactResolvent_perturbed hT (smul_mem_symmOps hK z)) hT'
    (x := 0) (y := 1) trivial trivial
  refine (segmentFlow_congr _ fun t => ?_).trans (h.trans (segmentFlow_congr j fun t => ?_))
  · refine ContinuousLinearMap.ext fun a => ?_
    simp [lineMap_apply_module', perturbed_apply, pairOp_apply, ← WithLp.toLp_add,
      ← WithLp.toLp_smul]
  · simp [lineMap_apply_module']

/-- A pair with the identity has the flow of the second member. -/
theorem boundedFlow_pair_right {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}
    (hT : CompactResolvent j T) (hT' : CompactResolvent j' T') {K : 𝓗' →L[ℝ] 𝓗'}
    (hK : K ∈ symmOps 𝓗') :
    boundedFlow (pairOp j j') (pairOp T T') 0 (pairBounded 0 K) = boundedFlow j' T' 0 K := by
  have hS : Continuous fun z : ℝ => perturbed j' T' (z • K) :=
    (continuous_perturbed j' T').comp (continuous_id.smul continuous_const)
  have h := segmentFlow_pairOp_right (j₁ := j) (T := T)
    (S := fun z : ℝ => perturbed j' T' (z • K))
    (convex_univ) hS.continuousOn hT
    (fun z _ => compactResolvent_perturbed hT' (smul_mem_symmOps hK z))
    (x := 0) (y := 1) trivial trivial
  refine (segmentFlow_congr _ fun t => ?_).trans (h.trans (segmentFlow_congr j' fun t => ?_))
  · refine ContinuousLinearMap.ext fun a => ?_
    simp [lineMap_apply_module', perturbed_apply, pairOp_apply, ← WithLp.toLp_add,
      ← WithLp.toLp_smul]
  · simp [lineMap_apply_module']

end FarTopology.InstantonClosed
