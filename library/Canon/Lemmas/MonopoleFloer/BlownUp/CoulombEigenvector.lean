/-
Eigenvectors of the linearised flow on the blow-up in Coulomb gauge are smooth.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative

/-!
# Eigenvectors of the linearised Coulomb flow

At a smooth triple the linearised flow in a Hilbert space acts in every order.  So a complex
eigenvector gains orders and consists of smooth triples, for which the eigenvalue equation holds
point by point.

## Main results

* `MonopoleFloer.IsCoulombFlow.fderiv_inclusion_pow`: the derivative in the orders.
* `MonopoleFloer.IsCoulombFlow.exists_smooth_eigenvector`: eigenvectors are smooth.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (linearTerm)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt eq_of_forall_inner_basis)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)

include h

/-- The value of the diagonal operator at a smooth section. -/
theorem IsCoulombFlow.isDiagonal_embed (n : ℕ) (v : FrameFields e.isFrame SpinorPair) :
    IsDiagonal b lam (hT.embed n v) (-hT.embed n (freeOperator hn v)) := fun k => by
  obtain ⟨w, hw, h1⟩ := h.exists_eigenvector k
  rw [hw, hT.embed_apply, hT.embed_apply, ← hT.apply_shiftEquiv_pow, inner_neg_right,
    Completion.inner_coe, Completion.inner_coe, ← hT.isSymmetric, h1, real_inner_smul_left]
  ring

/-- The inclusion of the orders in the eigenbasis. -/
private theorem sub_mul_inner_inclusion (k : ι)
    (z : Completion (FrameFields e.isFrame SpinorPair)) :
    (-lam k - hT.shiftConst) * ⟪b k, hT.inclusion z⟫ = ⟪b k, z⟫ := by
  obtain ⟨v, hv, h1⟩ := h.exists_eigenvector k
  refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := 1)
    (f := (-lam k - hT.shiftConst) • innerSL ℝ (b k) ∘L hT.inclusion) (f' := innerSL ℝ (b k))
      fun w => ?_) z
  have h2 : hT.shiftEquiv v = (-lam k - hT.shiftConst) • v := by
    rw [hT.shiftEquiv_apply, h1, sub_smul]
  have h3 : ⟪b k, hT.embed 1 w⟫ = ⟪hT.shiftEquiv v, w⟫ := by
    rw [hv, hT.embed_apply, pow_one, Completion.inner_coe, hT.inner_shiftEquiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    hT.inclusion_embed 0 w]
  rw [h3, h2, real_inner_smul_left, hT.embed_zero, hv, Completion.inner_coe]

/-- Vectors in the domain of the diagonal operator gain an order. -/
private theorem mem_range_inclusion {n : ℕ} {z p : Completion (FrameFields e.isFrame SpinorPair)}
    (hd : IsDiagonal b lam z p) (hz : z ∈ (hT.inclusion ^ n).range)
    (hp : p ∈ (hT.inclusion ^ n).range) : z ∈ (hT.inclusion ^ (n + 1)).range := by
  have h1 (k : ι) : -lam k - hT.shiftConst ≠ 0 := fun h0 => by
    have h2 := sub_mul_inner_inclusion h k (b k)
    rw [h0, zero_mul, real_inner_self_eq_norm_sq, b.orthonormal.1 k] at h2
    norm_num at h2
  have h2 : hT.inclusion (-(p + hT.shiftConst • z)) = z :=
    eq_of_forall_inner_basis (b := b) fun k => mul_left_cancel₀ (h1 k) (by
      rw [sub_mul_inner_inclusion h, inner_neg_right, inner_add_right, real_inner_smul_right, hd k]
      ring)
  obtain ⟨z', hz'⟩ := hz
  obtain ⟨p', hp'⟩ := hp
  have h3 : (hT.inclusion ^ n) (-(p' + hT.shiftConst • z')) = -(p + hT.shiftConst • z) := by
    rw [map_neg, map_add, map_smul, ← hz', ← hp']
    rfl
  exact ⟨-(p' + hT.shiftConst • z'), by rw [pow_succ']; exact (congrArg hT.inclusion h3).trans h2⟩

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {ε : P}
  (hq : IsTame e.isFrame u (q ε)) {x : FrameFields e.isFrame SpinorPair}
  (hx : (extendedSection.symm ⇑x).2.2 ≠ 0)

include hu hu0 hq hx

/-- **The derivative of the maps of a flow** at a smooth triple commutes with the inclusions of the
orders. -/
theorem IsCoulombFlow.fderiv_inclusion_pow (n : ℕ)
    (z : Completion (FrameFields e.isFrame SpinorPair)) :
    fderiv ℝ (N 0 ε) (hT.embed 2 x) ((hT.inclusion ^ n) z) =
      (hT.inclusion ^ n) (fderiv ℝ (N n ε) (hT.embed (n + 2) x) z) := by
  refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n + 2)
    (f := fderiv ℝ (N 0 ε) (hT.embed 2 x) ∘L (hT.inclusion ^ n))
    (f' := (hT.inclusion ^ n) ∘L fderiv ℝ (N n ε) (hT.embed (n + 2) x)) fun v => ?_) z
  obtain ⟨w, -, hw⟩ := h.exists_fderiv hu hu0 hx ε hq v
  have h1 (v : FrameFields e.isFrame SpinorPair) :
      (hT.inclusion ^ n) (hT.embed (n + 2) v) = hT.embed 2 v := by
    rw [add_comm, hT.inclusion_pow_embed]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, hw n, h1]
  exact hw 0

/-- The linearised flow at a smooth triple acts in the orders. -/
theorem IsCoulombFlow.linearTerm_mem_range {n : ℕ}
    {z : Completion (FrameFields e.isFrame SpinorPair)} (hz : z ∈ (hT.inclusion ^ n).range) :
    linearTerm J (N 0 ε) (hT.embed 2 x) z ∈ (hT.inclusion ^ n).range := by
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨w, -, hw⟩ := h.exists_phase x
  refine ⟨fderiv ℝ (N n ε) (hT.embed (n + 2) x) z + ⟪J (hT.embed 2 x), (hT.inclusion ^ n) z⟫ •
    hT.embed (n + 2) w, ?_⟩
  have h1 := h.fderiv_inclusion_pow hu hu0 hq hx n z
  have h2 : (hT.inclusion ^ n) (hT.embed (n + 2) w) = J (hT.embed 2 x) := by
    rw [add_comm, hT.inclusion_pow_embed, hw]
  refine ((hT.inclusion ^ n).map_add _ _).trans ?_
  rw [map_smul, h2, ← h1]
  rfl

/-- **Eigenvectors of the linearised flow** at a smooth triple are smooth, and the equation holds
for the triples. -/
theorem IsCoulombFlow.exists_smooth_eigenvector {m τ : ℝ}
    (he : IsEigenvalueAt b lam (linearTerm J (N 0 ε) (hT.embed 2 x)) m τ) :
    ∃ v w : FrameFields e.isFrame SpinorPair, ¬ (v = 0 ∧ w = 0) ∧
      coulombDerivative e.isFrame u s (q ε) (extendedSection.symm ⇑x) (extendedSection.symm ⇑v) +
          ⟪J (hT.embed 2 x), hT.embed 2 v⟫ •
            (0, orbitDirection e.isFrame u (extendedSection.symm ⇑x).2 1) =
        m • extendedSection.symm ⇑v - τ • extendedSection.symm ⇑w ∧
      coulombDerivative e.isFrame u s (q ε) (extendedSection.symm ⇑x) (extendedSection.symm ⇑w) +
          ⟪J (hT.embed 2 x), hT.embed 2 w⟫ •
            (0, orbitDirection e.isFrame u (extendedSection.symm ⇑x).2 1) =
        m • extendedSection.symm ⇑w + τ • extendedSection.symm ⇑v := by
  obtain ⟨x₁, y₁, p₁, p₂, h0, hd₁, hd₂, h1, h2⟩ := he
  have hB {n : ℕ} {z : Completion (FrameFields e.isFrame SpinorPair)}
      (hz : z ∈ (hT.inclusion ^ n).range) := h.linearTerm_mem_range hu hu0 hq hx hz
  have h3 (n : ℕ) : x₁ ∈ (hT.inclusion ^ n).range ∧ y₁ ∈ (hT.inclusion ^ n).range := by
    induction n with
    | zero => exact ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩
    | succ n ih =>
      refine ⟨mem_range_inclusion h hd₁ ih.1 ?_, mem_range_inclusion h hd₂ ih.2 ?_⟩
      · rw [eq_sub_of_add_eq h1]
        exact sub_mem (sub_mem (Submodule.smul_mem _ _ ih.1) (Submodule.smul_mem _ _ ih.2))
          (hB ih.1)
      · rw [eq_sub_of_add_eq h2]
        exact sub_mem (add_mem (Submodule.smul_mem _ _ ih.2) (Submodule.smul_mem _ _ ih.1))
          (hB ih.2)
  have h4 {z : Completion (FrameFields e.isFrame SpinorPair)}
      (hz : ∀ n, z ∈ (hT.inclusion ^ n).range) : ∃ v, hT.embed 2 v = z := by
    obtain ⟨v, hv⟩ := hasSmoothCore_freeOperator hu hu0 hn hT z hz
    exact ⟨(hT.shiftEquiv ^ 2).symm v, by rw [hT.embed_apply, LinearEquiv.apply_symm_apply, hv]⟩
  obtain ⟨v, rfl⟩ := h4 fun n => (h3 n).1
  obtain ⟨w, rfl⟩ := h4 fun n => (h3 n).2
  have key {v w : FrameFields e.isFrame SpinorPair}
      {p : Completion (FrameFields e.isFrame SpinorPair)} (hd : IsDiagonal b lam (hT.embed 2 v) p)
      (h1 : p + linearTerm J (N 0 ε) (hT.embed 2 x) (hT.embed 2 v) = hT.embed 2 w) :
      coulombDerivative e.isFrame u s (q ε) (extendedSection.symm ⇑x) (extendedSection.symm ⇑v) +
          ⟪J (hT.embed 2 x), hT.embed 2 v⟫ •
            (0, orbitDirection e.isFrame u (extendedSection.symm ⇑x).2 1) =
        extendedSection.symm ⇑w := by
    obtain ⟨d, hd', hdv⟩ := h.exists_fderiv hu hu0 hx ε hq v
    obtain ⟨j, hj, hJ⟩ := h.exists_phase x
    have h5 : p = -hT.embed 2 (freeOperator hn v) :=
      eq_of_forall_inner_basis (b := b) fun k => (hd k).trans (h.isDiagonal_embed 2 v k).symm
    have h6 : linearTerm J (N 0 ε) (hT.embed 2 x) (hT.embed 2 v) =
        hT.embed 2 (d + freeOperator hn v) +
          ⟪J (hT.embed 2 x), hT.embed 2 v⟫ • hT.embed 2 j := by
      rw [← hJ, ← hdv 0]
      rfl
    have h7 : d + ⟪J (hT.embed 2 x), hT.embed 2 v⟫ • j = w := hT.embed_injective 2 (by
      rw [← h1, h5, h6, map_add, map_add, map_smul]
      abel)
    rw [← h7, FrameFields.coe_add, FrameFields.coe_smul, hd', hj, map_add, map_smul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨v, w, fun h5 => h0 (by simp [h5]), ?_, ?_⟩
  · refine (key hd₁ (w := m • v - τ • w) (by rw [h1, map_sub, map_smul, map_smul])).trans ?_
    rw [FrameFields.coe_sub, FrameFields.coe_smul, FrameFields.coe_smul, map_sub, map_smul,
      map_smul]
  · refine (key hd₂ (w := m • w + τ • v) (by rw [h2, map_add, map_smul, map_smul])).trans ?_
    rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, map_add, map_smul,
      map_smul]

end MonopoleFloer
