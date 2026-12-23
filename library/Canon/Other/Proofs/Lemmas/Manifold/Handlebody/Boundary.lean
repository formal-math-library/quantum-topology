import Canon.Other.Proofs.Lemmas.Manifold.Collar.ModelManifold
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The boundary of a handlebody is connected

The manifold boundary of a closed subset of Euclidean space of the same dimension is its frontier,
so the boundary of the standard handlebody consists of the two discs with holes and the segments
that join their rims, and is connected. A bordism whose underlying space is a handlebody and which
has no incoming boundary therefore ends at a connected surface.

## Main results

* `Canon.image_manifoldBoundary_eq_frontier`
* `Canon.IsHandlebody.isConnected_manifoldBoundary`
* `Canon.Bordism.connectedSpace_of_isHandlebody`
-/

noncomputable section

open Set Module Metric Topology
open scoped Manifold

namespace Canon

/-- The manifold boundary of a closed subset of an `n`-dimensional space is its frontier. -/
theorem image_manifoldBoundary_eq_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) {C : Set E} (hC : IsClosed C) :
    Subtype.val '' manifoldBoundary n C = frontier C := by
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)⟩
  have hiff : ∀ x : C, x ∈ manifoldInterior n C ↔ (x : E) ∈ interior C := by
    intro x
    refine ⟨fun ⟨c, hc⟩ => ?_, fun hx => ?_⟩
    · let f : E → E := fun v => c.symm (L v)
      have hU : IsOpen (L ⁻¹' c.target) := c.open_target.preimage L.continuous
      have ho : IsOpen (f '' (L ⁻¹' c.target)) := isOpen_image_of_continuousOn_injOn hU
        (continuous_subtype_val.comp_continuousOn
          (c.continuousOn_symm.comp L.continuous.continuousOn fun v hv => hv))
        fun v hv w hw e => L.injective (c.symm.injOn hv hw (Subtype.ext e))
      refine mem_interior.2 ⟨_, ?_, ho, ⟨L.symm (c x), ?_, ?_⟩⟩
      · rintro _ ⟨v, -, rfl⟩
        exact (c.symm (L v)).2
      · simpa using c.map_source hc
      · simp [f, c.left_inv hc]
    · let U : TopologicalSpace.Opens E := ⟨interior C, isOpen_interior⟩
      have hne : Nonempty C := ⟨x⟩
      have hv : IsOpenEmbedding (Subtype.val : (Subtype.val ⁻¹' interior C : Set C) → C) :=
        (isOpen_interior.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
      have hi : IsOpenEmbedding fun z : (Subtype.val ⁻¹' interior C : Set C) => L (z.1 : E) := by
        refine ⟨L.toHomeomorph.isEmbedding.comp (IsEmbedding.subtypeVal.comp .subtypeVal), ?_⟩
        convert L.toHomeomorph.isOpenMap _ (isOpen_interior (s := C)) using 1
        ext w
        exact ⟨fun ⟨z, hz⟩ => ⟨_, z.2, hz⟩,
          fun ⟨v, hv, hw⟩ => ⟨⟨⟨v, interior_subset hv⟩, hv⟩, hw⟩⟩
      have : Nonempty (Subtype.val ⁻¹' interior C : Set C) := ⟨⟨x, hx⟩⟩
      exact ⟨(hv.toOpenPartialHomeomorph _).symm.trans (hi.toOpenPartialHomeomorph _),
        by simpa using hx⟩
  rw [hC.frontier_eq]
  ext v
  exact ⟨fun ⟨x, hx, hv⟩ => hv ▸ ⟨x.2, fun h => hx ((hiff x).2 h)⟩,
    fun hv => ⟨⟨v, hv.1⟩, fun h => hv.2 ((hiff ⟨v, hv.1⟩).1 h), rfl⟩⟩

/-- The disc with holes is connected; its frontier is not empty. -/
theorem frontier_discWithHoles_nonempty (g : ℕ) : (frontier (discWithHoles g)).Nonempty := by
  refine nonempty_frontier_iff.2
    ⟨⟨((3 * g + 2 : ℝ) : ℂ), ?_, ?_⟩, ne_univ_iff_exists_notMem _ |>.2 ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt]
    intro i
    rw [show (3 * ((i : ℂ) + 1)) = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) by simp, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨((3 * g + 3 : ℝ) : ℂ), fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 h.1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith

theorem isClosed_discWithHoles (g : ℕ) : IsClosed (discWithHoles g) :=
  Metric.isClosed_closedBall.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)

/-- The region with holes is connected: from any point one reaches the outer circle by going
straight away from the line of the centres. -/
theorem isConnected_discWithHoles (g : ℕ) : IsConnected (discWithHoles g) := by
  set R : ℝ := 3 * g + 2 with hR
  have hR2 : (2 : ℝ) ≤ R := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hmem : ∀ {w : ℂ}, w ∈ discWithHoles g ↔
      ‖w‖ ≤ R ∧ ∀ i : Fin g, 1 ≤ ‖w - 3 * ((i : ℂ) + 1)‖ := by
    intro w
    simp [discWithHoles, dist_eq_norm, hR]
  have hc : ∀ i : Fin g, (3 * ((i : ℂ) + 1)) = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) := fun i => by simp
  have hcirc : sphere (0 : ℂ) R ⊆ discWithHoles g := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    refine hmem.2 ⟨hw.le, fun i => ?_⟩
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have h := norm_sub_norm_le w (3 * ((i : ℂ) + 1))
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [hc]
    linarith
  have hS : IsConnected (sphere (0 : ℂ) R) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by linarith)
  obtain ⟨a, ha⟩ := hS.nonempty
  refine ⟨⟨a, hcirc ha⟩, isPreconnected_of_forall a fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hmem.1 hz
  let σ : ℝ := if 0 ≤ z.im then 1 else -1
  have hσ : 0 ≤ z.im * σ ∧ σ ^ 2 = 1 := by
    simp only [σ]; split_ifs with h <;> constructor <;> nlinarith
  let γ : ℝ → ℂ := fun t => z + (σ * t : ℝ) * Complex.I
  have hre : ∀ t, (γ t).re = z.re ∧ (γ t).im = z.im + σ * t := fun t => by simp [γ]
  have hmono : ∀ (c : ℂ), c.im = 0 → ∀ t, 0 ≤ t → ‖z - c‖ ≤ ‖γ t - c‖ := fun c hc t ht => by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, (hre t).1, (hre t).2, hc]
    nlinarith [mul_nonneg hσ.1 ht, sq_nonneg (σ * t)]
  have hcont : Continuous γ := by fun_prop
  have hfar : R ≤ ‖γ (R + ‖z‖)‖ := by
    have h := norm_sub_norm_le ((σ * (R + ‖z‖) : ℝ) * Complex.I) (-z)
    have hs : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, Real.norm_eq_abs,
      abs_mul, hs, one_mul, abs_of_nonneg (by positivity), sub_neg_eq_add,
      add_comm _ z] at h
    linarith
  have hγ0 : γ 0 = z := by simp [γ]
  obtain ⟨T, hT, hTR⟩ : ∃ T ∈ Icc 0 (R + ‖z‖), ‖γ T‖ = R := by
    refine intermediate_value_Icc (by linarith [norm_nonneg z]) hcont.norm.continuousOn
      ⟨?_, hfar⟩
    simpa [hγ0] using hz1
  have hle : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ R := fun t ht => by
    rw [← hTR, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, (hre t).1,
      (hre t).2, (hre T).1, (hre T).2]
    nlinarith [mul_nonneg hσ.1 (sub_nonneg.2 ht.2), mul_nonneg ht.1 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg σ)]
  refine ⟨sphere (0 : ℂ) R ∪ γ '' Icc 0 T, union_subset hcirc ?_, Or.inl ha,
    Or.inr ⟨0, left_mem_Icc.2 hT.1, hγ0⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine hmem.2 ⟨hle t ht, fun i => (hz2 i).trans (hmono _ ?_ t ht.1)⟩
    rw [hc, Complex.ofReal_im]
  · exact hS.isPreconnected.union (γ T) (mem_sphere_zero_iff_norm.2 hTR)
      (mem_image_of_mem γ (right_mem_Icc.2 hT.1)) (isPreconnected_Icc.image γ hcont.continuousOn)

/-- The frontier of the standard handlebody is connected. -/
theorem isConnected_frontier_standardHandlebody (g : ℕ) :
    IsConnected (frontier (standardHandlebody g)) := by
  have hD := isConnected_discWithHoles g
  obtain ⟨z, hz⟩ := frontier_discWithHoles_nonempty g
  have hzD : z ∈ discWithHoles g := (isClosed_discWithHoles g).frontier_subset hz
  set D := discWithHoles g
  rw [standardHandlebody, frontier_prod_eq, frontier_Icc zero_le_one,
    (isClosed_discWithHoles g).closure_eq, closure_Icc]
  have hlevel : ∀ t : ℝ, IsConnected (D ×ˢ ({t} : Set ℝ)) := fun t => hD.prod isConnected_singleton
  have hsplit : D ×ˢ ({0, 1} : Set ℝ) = D ×ˢ {0} ∪ D ×ˢ {1} := by
    rw [← prod_union, singleton_union]
  refine ⟨⟨(z, 0), .inl ⟨hzD, .inl rfl⟩⟩, isPreconnected_of_forall ((z, 0) : ℂ × ℝ) ?_⟩
  rintro ⟨w, t⟩ hwt
  let V : ℂ → Set (ℂ × ℝ) := fun u => {u} ×ˢ Icc (0 : ℝ) 1
  have hV : ∀ u, IsPreconnected (V u) := fun u => isPreconnected_singleton.prod isPreconnected_Icc
  have hVs : ∀ u ∈ frontier D, V u ⊆ D ×ˢ {0, 1} ∪ frontier D ×ˢ Icc (0 : ℝ) 1 :=
    fun u hu q hq => .inr ⟨hq.1.symm ▸ hu, hq.2⟩
  have hbase : IsPreconnected (D ×ˢ ({0} : Set ℝ) ∪ V z ∪ D ×ˢ {1}) :=
    IsPreconnected.union (z, 1) (.inr ⟨rfl, right_mem_Icc.2 zero_le_one⟩) ⟨hzD, rfl⟩
      (IsPreconnected.union (z, 0) (s := D ×ˢ ({0} : Set ℝ)) (t := V z) ⟨hzD, rfl⟩
        ⟨rfl, left_mem_Icc.2 zero_le_one⟩ (hlevel 0).isPreconnected (hV z))
      (hlevel 1).isPreconnected
  have hbase' : D ×ˢ ({0} : Set ℝ) ∪ V z ∪ D ×ˢ {1} ⊆
      D ×ˢ {0, 1} ∪ frontier D ×ˢ Icc (0 : ℝ) 1 := by
    rw [hsplit]
    exact union_subset (union_subset (subset_union_left.trans subset_union_left)
      (hsplit ▸ hVs z hz)) (subset_union_right.trans subset_union_left)
  rcases hwt with ⟨hw, ht⟩ | ⟨hw, ht⟩
  · refine ⟨_, hbase', .inl (.inl ⟨hzD, rfl⟩), ?_, hbase⟩
    rcases ht with rfl | rfl
    exacts [.inl (.inl ⟨hw, rfl⟩), .inr ⟨hw, rfl⟩]
  · exact ⟨_, union_subset hbase' (hVs w hw), .inl (.inl (.inl ⟨hzD, rfl⟩)),
      (.inr ⟨rfl, ht⟩ : (w, t) ∈ D ×ˢ ({0} : Set ℝ) ∪ V z ∪ D ×ˢ {1} ∪ V w),
      hbase.union (w, 0) (.inl (.inl ⟨(isClosed_discWithHoles g).frontier_subset hw, rfl⟩))
        ⟨rfl, left_mem_Icc.2 zero_le_one⟩ (hV w)⟩

theorem isClosed_standardHandlebody (g : ℕ) : IsClosed (standardHandlebody g) :=
  (isClosed_discWithHoles g).prod isClosed_Icc

/-- A handlebody has a connected boundary. -/
theorem IsHandlebody.isConnected_manifoldBoundary {g : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsHandlebody g X) : IsConnected (manifoldBoundary 3 X) := by
  obtain ⟨e⟩ := h
  have hb : IsConnected (manifoldBoundary 3 (standardHandlebody g)) := by
    refine ⟨?_, IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_⟩
    · rw [← image_nonempty (f := Subtype.val), image_manifoldBoundary_eq_frontier (by simp)
        (isClosed_standardHandlebody g)]
      exact (isConnected_frontier_standardHandlebody g).1
    rw [image_manifoldBoundary_eq_frontier (by simp) (isClosed_standardHandlebody g)]
    exact (isConnected_frontier_standardHandlebody g).2
  rw [← image_manifoldBoundary e.symm]
  exact hb.image _ e.symm.continuous.continuousOn

/-- A handlebody is connected. -/
theorem IsHandlebody.connectedSpace {g : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsHandlebody g X) : ConnectedSpace X :=
  let ⟨e⟩ := h
  have : ConnectedSpace (standardHandlebody g) := Subtype.connectedSpace
    ((isConnected_discWithHoles g).prod (isConnected_Icc zero_le_one))
  e.symm.surjective.connectedSpace e.symm.continuous

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The boundary of a bordism is that of its underlying topological manifold. -/
theorem manifoldBoundary_eq :
    manifoldBoundary (d + 1) W.carrier = (collarModel d).boundary W.carrier := by
  ext x
  refine ⟨fun h => ((collarModel d).isInteriorPoint_or_isBoundaryPoint x).resolve_left fun hi =>
    notMem_manifoldBoundary_of_isInteriorPoint hi h, fun h => ?_⟩
  let c := (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x).transHomeomorph
    (collarModelHomeomorph d)
  set q := chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x x with hq
  have h₀ : (collarModel d).IsBoundaryPoint q := by
    have h₁ : (collarModel d).IsBoundaryPoint x := h
    rw [ModelWithCorners.isBoundaryPoint_iff] at h₁ ⊢
    simpa [extChartAt, chartAt_self_eq, hq] using h₁
  have h' : q ∈ (collarModel d).boundary (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1) := by
    rw [chartedSpaceSelf_prod]
    exact h₀
  rw [Manifold.boundary_prod_halfLine] at h'
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff c (mem_chart_source _ x),
    mem_manifoldBoundary_halfSpace_iff]
  exact h'

/-- A bordism that is a handlebody without incoming boundary ends at a connected surface. -/
theorem connectedSpace_of_isHandlebody {X Y : ClosedOrientedManifold 2} [IsEmpty X.carrier]
    (W : Bordism X Y) {g : ℕ} (h : IsHandlebody g W.carrier) : ConnectedSpace Y.carrier := by
  let f : Y.carrier → W.carrier := fun y => W.outCollar (y, 0)
  have hf : IsEmbedding f :=
    W.isOpenEmbedding_outCollar.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : range f = manifoldBoundary 3 W.carrier := by
    refine Eq.trans ?_ W.manifoldBoundary_eq.symm
    rw [W.boundary_eq]
    ext w
    exact ⟨fun ⟨y, hy⟩ => .inr ⟨(y, 0), rfl, hy⟩, fun hw => hw.elim
      (fun ⟨p, _⟩ => isEmptyElim p.1)
      fun ⟨⟨y, t⟩, (ht : t = 0), hy⟩ => ⟨y, by rw [← hy, ht]⟩⟩
  have : ConnectedSpace (range f) :=
    Subtype.connectedSpace (hr.symm ▸ h.isConnected_manifoldBoundary)
  exact hf.toHomeomorph.symm.surjective.connectedSpace hf.toHomeomorph.symm.continuous

end Bordism

end Canon

end
