/-
A relative flow which is carried by the kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.OrthogonalGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow

/-!
# A flow carried by the kernel

Let `C` be in the kernel of `T`, let `T - 1` be bounded below by two on the complement of `C` and
let an isometry carry `T` to `T + K` where `K` keeps `C` and `‖(K - 1) v‖ = 2 ‖v‖`.  The flow from
`T` to `T + K` is that from `T - 1` to `T - 1 + K`.  Up to `s = 5 / 12` the operators
`T - 1 + s K` have small eigenvalues on `C` only, where the vectors with `K v = 3 v` cross, and
the isometry carries the rest of the path to operators near `T - 1`, which have no kernel.

## Main results

* `FarTopology.InstantonClosed.KernelModel.boundedFlow_eq`: the flow is the dimension of the
  eigenspace of `K` for three in `C`.
-/

open Set Filter Module AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- If the eigenvalues with an eigenvector orthogonal to a space of kernel vectors have distance
two from one, the operator less one is bounded below by two there. -/
theorem two_mul_norm_le_of_gap {j T : X →L[ℝ] 𝓗} (hcr : CompactResolvent j T) (C : Submodule ℝ 𝓗)
    [C.HasOrthogonalProjection] (hC : ∀ v ∈ C, ∃ b, j b = v ∧ T b = 0)
    (hgap : ∀ b, ∀ μ : ℝ, b ≠ 0 → T b = μ • j b → j b ∈ Cᗮ → 2 ≤ |μ - 1|) {a : X}
    (ha : j a ∈ Cᗮ) : 2 * ‖j a‖ ≤ ‖T a - j a‖ := by
  have hinj : Function.Injective (T - (1 : ℝ) • j) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    rw [_root_.sub_apply, _root_.smul_apply, sub_eq_zero] at hb
    by_contra hb0
    have hm : j b ∈ Cᗮ := fun v hv => by
      obtain ⟨b₀, rfl, hb₀⟩ := hC v hv
      rw [← one_smul ℝ (j b), ← hb, ← hcr.symm, hb₀, inner_zero_left]
    exact absurd (hgap b 1 hb0 hb hm) (by norm_num)
  have h := le_norm_sub_of_orthogonal hcr C (κ := 0) two_pos zero_ne_one hinj
    (fun v hv => (hC v hv).imp fun b hb => ⟨hb.1, by rw [hb.2, zero_smul]⟩) hgap a ha
  rwa [one_smul] at h

/-- The hypotheses on a kernel `C` and a term `K`. -/
structure KernelModel (j T : X →L[ℝ] 𝓗) (C : Submodule ℝ 𝓗) (K : 𝓗 →L[ℝ] 𝓗) : Prop where
  /-- The operator has compact resolvent. -/
  compactResolvent : CompactResolvent j T
  /-- The space consists of kernel vectors. -/
  mem_kernel : ∀ v ∈ C, ∃ b, j b = v ∧ T b = 0
  /-- The operator less one is bounded below off the space. -/
  two_mul_norm_le : ∀ a, j a ∈ Cᗮ → 2 * ‖j a‖ ≤ ‖T a - j a‖
  /-- The term is symmetric. -/
  symmOps : K ∈ symmOps 𝓗
  /-- The term keeps the space. -/
  map_mem : ∀ v ∈ C, K v ∈ C
  /-- The term less one doubles the norm. -/
  norm_sub : ∀ v, ‖K v - v‖ = 2 * ‖v‖

namespace KernelModel

variable {j T : X →L[ℝ] 𝓗} {C : Submodule ℝ 𝓗} {K : 𝓗 →L[ℝ] 𝓗} (h : KernelModel j T C K)

include h

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The operator takes values orthogonal to the space. -/
theorem apply_mem_orthogonal (a : X) : T a ∈ Cᗮ := fun v hv => by
  obtain ⟨b, rfl, hb⟩ := h.mem_kernel v hv
  rw [← h.compactResolvent.symm, hb, inner_zero_left]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The term keeps the orthogonal complement. -/
theorem map_mem_orthogonal {v : 𝓗} (hv : v ∈ Cᗮ) : K v ∈ Cᗮ := fun w hw => by
  rw [← h.symmOps]
  exact hv _ (h.map_mem w hw)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An eigenvalue of the term has distance two from one. -/
theorem eigenvalue {v : 𝓗} {κ : ℝ} (hv : K v = κ • v) (hv0 : v ≠ 0) : κ = -1 ∨ κ = 3 := by
  have h1 := h.norm_sub v
  rw [hv, show κ • v - v = (κ - 1) • v by module, norm_smul, Real.norm_eq_abs] at h1
  have h2 := mul_right_cancel₀ (norm_ne_zero_iff.2 hv0) h1
  rcases abs_eq (two_pos.le : (0 : ℝ) ≤ 2) |>.1 h2 with h3 | h3
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

variable [C.HasOrthogonalProjection]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A small eigenvalue of `T - 1 + s K` before `s = 1 / 2` has its eigenvectors in the space. -/
theorem mem_of_eigen {s μ : ℝ} (h1 : |μ - s| + 2 * |s| < 2) {a : X}
    (ha : perturbed j T (-1 + s • K) a = μ • j a) :
    j a ∈ C ∧ T a = 0 ∧ s • K (j a) = (μ + 1) • j a := by
  obtain ⟨b, hb, hTb⟩ := h.mem_kernel _ (C.starProjection_apply_mem (j a))
  set P := C.starProjection (j a)
  set w := j (a - b) with hw
  have hP : P ∈ C := C.starProjection_apply_mem _
  have hwo : w ∈ Cᗮ := by
    rw [hw, map_sub, hb]
    exact C.sub_starProjection_mem_orthogonal _
  have hsum : j a = w + P := by rw [hw, map_sub, hb, sub_add_cancel]
  have hT : T a = T (a - b) := by rw [map_sub, hTb, sub_zero]
  rw [perturbed_apply] at ha
  simp only [_root_.add_apply, _root_.neg_apply, one_apply_eq_self,
    _root_.smul_apply, hsum, hT, map_add] at ha
  set x := T (a - b) - w + s • K w - μ • w with hx
  have hxy : x = μ • P + P - s • K P := by
    rw [hx]
    linear_combination (norm := module) ha
  have hx0 : x = 0 := (Submodule.mem_bot ℝ).1 (C.inf_orthogonal_eq_bot ▸
    Submodule.mem_inf.2 ⟨hxy ▸ sub_mem (add_mem (C.smul_mem μ hP) hP)
      (C.smul_mem s (h.map_mem P hP)),
      sub_mem (add_mem (sub_mem (h.apply_mem_orthogonal _) hwo)
        (Cᗮ.smul_mem s (h.map_mem_orthogonal hwo))) (Cᗮ.smul_mem μ hwo)⟩)
  have hw0 : w = 0 := by
    by_contra h0
    have h2 : T (a - b) - w = (μ - s) • w - s • (K w - w) := by
      rw [hx] at hx0
      linear_combination (norm := module) hx0
    have h3 := h.two_mul_norm_le _ hwo
    rw [← hw, h2] at h3
    have h4 := h3.trans (norm_sub_le _ _)
    rw [norm_smul, norm_smul, h.norm_sub, Real.norm_eq_abs, Real.norm_eq_abs] at h4
    nlinarith [norm_pos_iff.2 h0]
  have hab : a - b = 0 := h.compactResolvent.injective (hw0.trans (map_zero j).symm)
  rw [hw0, zero_add] at hsum
  rw [hxy, sub_eq_zero] at hx0
  refine ⟨hsum ▸ hP, by rw [sub_eq_zero.1 hab, hTb], ?_⟩
  rw [hsum, add_smul, one_smul]
  exact hx0.symm

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A small number other than the two values on the space is no eigenvalue. -/
theorem injective {s μ : ℝ} (h1 : |μ - s| + 2 * |s| < 2) (h2 : μ + 1 ≠ 3 * s)
    (h3 : μ + 1 ≠ -s) : Function.Injective (perturbed j T (-1 + s • K) - μ • j) := by
  refine injective_sub_smul_iff.2 fun ⟨a, ha0, ha⟩ => ?_
  obtain ⟨-, -, heq⟩ := h.mem_of_eigen h1 ha
  have hj : j a ≠ 0 := fun h0 => ha0 (h.compactResolvent.injective (h0.trans (map_zero j).symm))
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_smul] at heq
    exact h3 (by simpa using (smul_eq_zero.1 heq.symm).resolve_right hj)
  · have h4 : K (j a) = ((μ + 1) / s) • j a := by
      rw [div_eq_inv_mul, mul_smul, ← heq, inv_smul_smul₀ hs]
    rcases h.eigenvalue h4 hj with h5 | h5
    · exact h3 (by rw [div_eq_iff hs] at h5; linarith)
    · exact h2 (by rw [div_eq_iff hs] at h5; linarith)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- At a small value `μ` with `μ + 1 = 3 s` the eigenspace is that of the term for three. -/
theorem eigenspace_eq {s μ : ℝ} (h1 : |μ - s| + 2 * |s| < 2) (hs : s ≠ 0)
    (h2 : μ + 1 = 3 * s) :
    SpectralFlow.eigenspace (toPMap j (perturbed j T (-1 + s • K))) μ =
      C ⊓ End.eigenspace (K : End ℝ 𝓗) 3 := by
  rw [eigenspace_toPMap h.compactResolvent.injective]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, sub_eq_zero, Submodule.mem_inf, End.mem_eigenspace_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hmem, -, hR⟩ := h.mem_of_eigen h1 ha
    refine ⟨hmem, ?_⟩
    rw [← inv_smul_smul₀ hs (K (j a)), hR, h2, smul_smul]
    congr 1
    field_simp
  · rintro ⟨hv, hK⟩
    obtain ⟨b, hb, hTb⟩ := h.mem_kernel v hv
    refine ⟨b, ?_, hb⟩
    rw [perturbed_apply, hTb, hb, zero_add]
    simp only [_root_.add_apply, _root_.neg_apply, one_apply_eq_self,
      _root_.smul_apply, hK, smul_smul, show μ = 3 * s - 1 by linarith]
    module

omit [C.HasOrthogonalProjection] [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The shifted terms are symmetric. -/
theorem shifted_mem_symmOps (s : ℝ) : -1 + s • K ∈ FarTopology.InstantonClosed.symmOps 𝓗 :=
  add_mem_symmOps (fun v w => by simp) (smul_mem_symmOps h.symmOps s)

/-- Up to `s = 1 / 4` there is no flow. -/
theorem boundedFlow_start : boundedFlow j T (-1) (-1 + (1 / 4 : ℝ) • K) = 0 := by
  have hcr := h.compactResolvent
  have hone : (-1 : 𝓗 →L[ℝ] 𝓗) ∈ FarTopology.InstantonClosed.symmOps 𝓗 := fun v w => by simp
  have hq := h.shifted_mem_symmOps (1 / 4)
  have hi : ∀ s ∈ Icc (0 : ℝ) (1 / 4), Function.Injective (perturbed j T (-1 + s • K)) :=
    fun s hs => by
      have hi := h.injective (s := s) (μ := 0)
        (by rw [zero_sub, abs_neg, abs_of_nonneg hs.1]; linarith [hs.2])
        (fun e => by linarith [hs.2]) (fun e => by linarith [hs.1])
      rwa [zero_smul, sub_zero] at hi
  have h0 : Function.Injective (perturbed j T (-1)) := by simpa using hi 0 (by simp)
  unfold boundedFlow
  refine segmentFlow_eq_zero (S := perturbed j T) (C := FarTopology.InstantonClosed.symmOps 𝓗)
    convex_symmOps (continuous_perturbed j T).continuousOn
    (fun p hp => compactResolvent_perturbed hcr hp) hone hq fun t ht => ?_
  have hl : lineMap (-1 : 𝓗 →L[ℝ] 𝓗) (-1 + (1 / 4 : ℝ) • K) t = -1 + (t * (1 / 4)) • K := by
    rw [lineMap_apply_module]
    module
  rw [hl, eigenCount_singleton_zero hcr.injective
    (hi _ ⟨by linarith [ht.1], by linarith [ht.2]⟩), eigenCount_singleton_zero hcr.injective h0]

/-- Up to `s = 5 / 12` the eigenspace of the term for three crosses. -/
theorem boundedFlow_left :
    boundedFlow j T (-1) (-1 + (5 / 12 : ℝ) • K) =
      finrank ℝ ↥(C ⊓ End.eigenspace (K : End ℝ 𝓗) 3) := by
  have hcr := h.compactResolvent
  have hone : (-1 : 𝓗 →L[ℝ] 𝓗) ∈ FarTopology.InstantonClosed.symmOps 𝓗 := fun v w => by simp
  have hmem := h.shifted_mem_symmOps
  rw [← boundedFlow_add hcr hone (hmem (1 / 4)) (hmem _), h.boundedFlow_start, zero_add]
  -- the crossing
  set S : ℝ → ℝ := fun t => 1 / 4 + t / 6 with hS
  set F : ℝ → X →L[ℝ] 𝓗 := fun t => perturbed j T (-1 + S t • K) with hF
  have hgap : IsGapLevel (fun t => toPMap j (F t)) 0 1 (1 / 2) := by
    refine isGapLevel (by norm_num) ((continuous_perturbed j T).comp
      (continuous_const.add ((by fun_prop : Continuous S).smul continuous_const))).continuousOn
      (fun t _ => compactResolvent_perturbed hcr (hmem _)) fun t ht => ?_
    have h0 : (1 / 4 : ℝ) ≤ S t ∧ S t ≤ 5 / 12 :=
      ⟨by simp only [hS]; linarith [ht.1], by simp only [hS]; linarith [ht.2]⟩
    constructor <;> refine h.injective ?_ (fun e => by linarith) (fun e => by linarith)
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 - S t by linarith), abs_of_pos
        (show 0 < S t by linarith)]
      linarith
    · rw [abs_of_nonpos (show -(1 / 2 : ℝ) - S t ≤ 0 by linarith), abs_of_pos
        (show 0 < S t by linarith)]
      linarith
  have hwin : ∀ s : ℝ, 1 / 4 ≤ s → s ≤ 5 / 12 → ∀ μ ∈ Icc (0 : ℝ) (1 / 2), μ + 1 ≠ 3 * s →
      SpectralFlow.eigenspace (toPMap j (perturbed j T (-1 + s • K))) μ = ⊥ := by
    intro s hs hs' μ hμ hne
    refine (eigenspace_toPMap_eq_bot_iff hcr.injective).2 (h.injective ?_ hne fun e => by
      linarith [hμ.1])
    rw [abs_of_pos (show 0 < s by linarith)]
    rcases abs_cases (μ - s) with e | e <;> linarith [hμ.1, hμ.2]
  have hlo : eigenCount (toPMap j (F 0)) (Icc 0 (1 / 2)) = 0 := by
    have hb : spectralSubspace (toPMap j (F 0)) (Icc 0 (1 / 2)) = ⊥ :=
      iSup₂_eq_bot.2 fun μ hμ => by
        simp only [hF, hS, zero_div, add_zero]
        exact hwin _ le_rfl (by norm_num) μ hμ fun e => by linarith [hμ.1]
    rw [eigenCount, hb, finrank_bot]
  have hhi : eigenCount (toPMap j (F 1)) (Icc 0 (1 / 2)) =
      finrank ℝ ↥(C ⊓ End.eigenspace (K : End ℝ 𝓗) 3) := by
    have hS1 : S 1 = 5 / 12 := by norm_num [hS]
    have hb : spectralSubspace (toPMap j (F 1)) (Icc 0 (1 / 2)) =
        spectralSubspace (toPMap j (F 1)) (Icc (1 / 4) (1 / 4)) := by
      refine spectralSubspace_eq_of_subset _ (Icc_subset_Icc (by norm_num) (by norm_num))
        fun μ hμ hμ' => ?_
      exact hwin _ (by norm_num [hS1]) (by norm_num [hS1]) μ hμ fun e =>
        hμ' ⟨by rw [hS1] at e; linarith, by rw [hS1] at e; linarith⟩
    rw [eigenCount, hb, spectralSubspace_Icc_self]
    show finrank ℝ ↥(SpectralFlow.eigenspace
      (toPMap j (perturbed j T (-1 + S 1 • K))) (1 / 4)) = _
    rw [hS1, h.eigenspace_eq (by norm_num) (by norm_num) (by norm_num)]
  have hflow := hgap.isSpectralFlow zero_le_one
  rw [hlo, hhi, Nat.cast_zero, sub_zero] at hflow
  unfold boundedFlow
  refine segmentFlow_eq (IsSpectralFlow.congr_family (fun t _ => ?_) hflow)
  simp only [hF, hS, lineMap_apply_module]
  congr 2
  module

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The transformed operators near `T - 1` have no kernel. -/
theorem injective_conj (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 7 / 12) :
    Function.Injective (perturbed j T (-1 - r • conjOp U.symm K)) := by
  have hcr := h.compactResolvent
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  set K' := conjOp U.symm K
  have hKn : ‖K' (j a) - j a‖ = 2 * ‖j a‖ := by
    rw [show K' (j a) - j a = U (K (U.symm (j a)) - U.symm (j a)) by simp [K', map_sub],
      LinearIsometryEquiv.norm_map, h.norm_sub, LinearIsometryEquiv.norm_map]
  have heq : T a - (1 + r) • j a = r • (K' (j a) - j a) := by
    rw [perturbed_apply] at ha
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.neg_apply, one_apply_eq_self] at ha
    linear_combination (norm := module) ha
  obtain ⟨b, hb, hTb⟩ := h.mem_kernel _ (C.starProjection_apply_mem (j a))
  set P := C.starProjection (j a)
  have hwo : j (a - b) ∈ Cᗮ := by
    rw [map_sub, hb]
    exact C.sub_starProjection_mem_orthogonal _
  set w := j (a - b) with hw
  set u := T a - (1 + r) • w
  have horth : ∀ y ∈ Cᗮ, ⟪P, y⟫ = 0 := fun y hy => hy _ (C.starProjection_apply_mem _)
  have hu : (2 - r) * ‖w‖ ≤ ‖u‖ := by
    have h1 := h.two_mul_norm_le _ hwo
    rw [map_sub T, hTb, sub_zero, ← hw] at h1
    rw [show T a - w = u + r • w by simp only [u]; module] at h1
    have h2 := h1.trans (norm_add_le _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] at h2
    linarith
  have hja : j a = w + P := by rw [hw, map_sub, hb, sub_add_cancel]
  have hdec : T a - (1 + r) • j a = u + (-(1 + r)) • P := by
    simp only [u, hja]
    module
  have hn : ‖j a‖ ^ 2 = ‖w‖ ^ 2 + ‖P‖ ^ 2 := by
    rw [hja, norm_add_sq_real, real_inner_comm P w, horth w hwo]
    ring
  have hsq : (2 * r * ‖j a‖) ^ 2 = ‖u‖ ^ 2 + ((1 + r) * ‖P‖) ^ 2 := by
    have h1 := congrArg (fun z => ‖z‖ ^ 2) (heq.symm.trans hdec)
    simp only [norm_add_sq_real, norm_smul, hKn, Real.norm_eq_abs, real_inner_smul_right,
      abs_of_nonneg hr0, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 + r by linarith)] at h1
    rw [real_inner_comm P u, horth u (sub_mem (h.apply_mem_orthogonal a)
      (Cᗮ.smul_mem _ hwo))] at h1
    linarith
  have hmul : ((2 - r) * ‖w‖) ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hu 2
  have c1 : 0 < (2 - r) ^ 2 - (2 * r) ^ 2 := by nlinarith
  have c2 : 0 < (1 + r) ^ 2 - (2 * r) ^ 2 := by nlinarith
  rw [mul_pow, hn] at hsq
  have hsum : ((2 - r) ^ 2 - (2 * r) ^ 2) * ‖w‖ ^ 2 +
      ((1 + r) ^ 2 - (2 * r) ^ 2) * ‖P‖ ^ 2 ≤ 0 := by linear_combination hmul - hsq
  have d1 := mul_nonneg c1.le (sq_nonneg ‖w‖)
  have d2 := mul_nonneg c2.le (sq_nonneg ‖P‖)
  have hw2 : ‖w‖ ^ 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left c1.ne'
  have hP2 : ‖P‖ ^ 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left c2.ne'
  have h0 : ‖j a‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (by rw [hn, hw2, hP2, add_zero])
  exact hcr.injective ((norm_eq_zero.1 h0).trans (map_zero j).symm)

/-- After `s = 5 / 12` there is no flow. -/
theorem boundedFlow_right {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hU : Intertwines j T j T U K) :
    boundedFlow j T (-1 + (5 / 12 : ℝ) • K) (-1 + K) = 0 := by
  have hcr := h.compactResolvent
  set K' := conjOp U.symm K
  set L : 𝓗 →L[ℝ] 𝓗 := -1 - (7 / 12 : ℝ) • K' with hL
  have hone : (-1 : 𝓗 →L[ℝ] 𝓗) ∈ FarTopology.InstantonClosed.symmOps 𝓗 := fun v w => by simp
  have hLs : L ∈ FarTopology.InstantonClosed.symmOps 𝓗 := by
    rw [hL, sub_eq_add_neg, ← neg_smul]
    exact add_mem_symmOps hone (smul_mem_symmOps (conjOp_mem_symmOps _ h.symmOps) _)
  have e1 : K + conjOp U L = -1 + (5 / 12 : ℝ) • K := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hL, K', _root_.add_apply, conjOp_apply, _root_.sub_apply, _root_.neg_apply,
      one_apply_eq_self, _root_.smul_apply, map_sub, map_neg, map_smul,
      LinearIsometryEquiv.symm_symm, U.symm_apply_apply]
    module
  have e2 : K + conjOp U (-1 : 𝓗 →L[ℝ] 𝓗) = -1 + K := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.add_apply, conjOp_apply, _root_.neg_apply, one_apply_eq_self,
      map_neg, U.symm_apply_apply]
    abel
  rw [← e1, ← e2, hU.boundedFlow_map hcr hcr hLs hone]
  -- no operator on the way has a kernel
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (perturbed j T (lineMap L (-1) t)) := by
    intro t ht
    rw [show lineMap L (-1) t = -1 - ((1 - t) * (7 / 12)) • K' by
      rw [hL, lineMap_apply_module]; module]
    exact h.injective_conj U (mul_nonneg (by linarith [ht.2]) (by norm_num)) (by nlinarith [ht.1])
  unfold boundedFlow
  refine segmentFlow_eq_zero (S := perturbed j T) (C := FarTopology.InstantonClosed.symmOps 𝓗)
    convex_symmOps (continuous_perturbed j T).continuousOn
    (fun p hp => compactResolvent_perturbed hcr hp) hLs hone fun t ht => ?_
  rw [eigenCount_singleton_zero hcr.injective (hlow t ht),
    eigenCount_singleton_zero hcr.injective (by simpa using hlow 0 (by simp))]

/-- **The flow is the dimension of the eigenspace of the term for three.** -/
theorem boundedFlow_eq {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hU : Intertwines j T j T U K) :
    boundedFlow j T 0 K = finrank ℝ ↥(C ⊓ End.eigenspace (K : End ℝ 𝓗) 3) := by
  have hcr := h.compactResolvent
  have hone : (-1 : 𝓗 →L[ℝ] 𝓗) ∈ FarTopology.InstantonClosed.symmOps 𝓗 := fun v w => by simp
  have hK := h.symmOps
  have h1 := hU.boundedFlow_map hcr hcr hone zero_mem_symmOps
  rw [show K + conjOp U (-1 : 𝓗 →L[ℝ] 𝓗) = -1 + K by ext1 v; simp [conjOp_apply]; abel,
    show K + conjOp U (0 : 𝓗 →L[ℝ] 𝓗) = K by ext1 v; simp [conjOp_apply]] at h1
  have h2 := boundedFlow_add hcr (zero_mem_symmOps (𝓗 := 𝓗)) hone (add_mem_symmOps hone hK)
  have h3 := boundedFlow_add hcr (zero_mem_symmOps (𝓗 := 𝓗)) (add_mem_symmOps hone hK) hK
  have h4 := boundedFlow_add hcr (zero_mem_symmOps (𝓗 := 𝓗)) hone (zero_mem_symmOps (𝓗 := 𝓗))
  rw [boundedFlow_self hcr zero_mem_symmOps] at h4
  have h5 := boundedFlow_add hcr hone (h.shifted_mem_symmOps (5 / 12)) (add_mem_symmOps hone hK)
  rw [h.boundedFlow_left, h.boundedFlow_right hU] at h5
  omega

end KernelModel

end FarTopology.InstantonClosed
