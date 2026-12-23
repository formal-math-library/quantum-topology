/-
Discs with few ends in exceptional surfaces.
-/
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.OverlapCount
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification

/-!
# Discs with few ends in exceptional surfaces

If a disc with at most two ends or an annulus without ends is cut into strips and discs, then one of
the discs has at most two ends. This follows from the number of the seams.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.mem_endsAt_iff`: the open boundaries of a component.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_ncard_endsAt_le_two`.
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

section Ends

variable {X : SurfaceFamily α β n} {x : X.carrier} {e : Fin α.numOpen ⊕ Fin β.numOpen}

variable (X e) in
/-- The collars of an open boundary lie in one component. -/
theorem mk_collarStrip_eq (b b' : ExtendedSimplex n) (z z' : halfAnnulus) :
    ConnectedComponents.mk ((X.collarStrip b e).toFun z) = .mk ((X.collarStrip b' e).toFun z') :=
  mk_eq_mk_of_continuous (f := fun q : ExtendedSimplex n × halfAnnulus =>
    (X.collarStrip q.1 e).toFun q.2)
    (isEmbeddingFamily_collarStrip e).contMDiff_uncurry.continuous (b, z) (b', z')

/-- An open boundary belongs to a component if a point of its collar does so. -/
theorem mem_endsAt_iff (b : ExtendedSimplex n) (z : halfAnnulus) :
    e ∈ X.endsAt x ↔ (X.collarStrip b e).toFun z ∈ connectedComponent x := by
  have hends : ∀ b z, ∃ w, (X.collarStrip b e).toFun w = X.ends b e z := fun b z => by
    rcases e with k | k <;> exact ⟨_, rfl⟩
  rw [← ConnectedComponents.coe_eq_coe']
  constructor
  · rintro ⟨b', z', -, h⟩
    obtain ⟨w, hw⟩ := hends b' z'
    rw [← hw, ← ConnectedComponents.coe_eq_coe'] at h
    exact (X.mk_collarStrip_eq e b b' z w).trans h
  · intro h
    obtain ⟨w, hw⟩ := hends b (middlePoint 0)
    refine ⟨b, _, (middlePoint 0).2, ?_⟩
    rw [← hw, ← ConnectedComponents.coe_eq_coe', ← h]
    exact X.mk_collarStrip_eq e b b w z

/-- The next open boundary belongs to the same component. -/
theorem next_mem_endsAt (h : e ∈ X.endsAt x) : X.next e ∈ X.endsAt x := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨z, y, hy, -, h1⟩ := X.exists_mk_eq_side b e e.isRight
  obtain ⟨z', y', hy', -, h2⟩ := X.exists_mk_eq_side b (X.next e) (X.next e).isLeft
  rw [mem_endsAt_iff b z, hy, ← ConnectedComponents.coe_eq_coe'] at h
  rw [mem_endsAt_iff b z', hy', ← ConnectedComponents.coe_eq_coe', ← h]
  rw [side_next, ← h1] at h2
  exact congrArg (Continuous.connectedComponentsMap continuous_subtype_val) h2

/-- Compact components have no open boundaries. -/
theorem endsAt_eq_empty (h : IsCompact (connectedComponent x)) : X.endsAt x = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have h1 := ((isEnds ho).tendsto e).eventually h.compl_mem_cocompact
  obtain ⟨r, h2, hr⟩ := ((eventually_comap.1 h1).and (Ioo_mem_nhdsGT one_lt_two)).exists
  obtain ⟨w, hw⟩ : ∃ w, (X.collarStrip b e).toFun w = X.ends b e (edgePoint r) := by
    rcases e with k | k <;> exact ⟨_, rfl⟩
  exact h2 _ ((norm_edgePoint r).trans (abs_of_pos (one_pos.trans hr.1)))
    (hw ▸ (mem_endsAt_iff b w).1 he)

/-- Components with at least `m` open boundaries each have at least `m` times as many open
boundaries as there are components. -/
theorem mul_card_range_le (b : ExtendedSimplex n) (w : halfAnnulus) {C : Set X.carrier}
    (hC : IsClopen C) {m : ℕ} (hm : ∀ x ∈ C, (X.endsAt x).Nonempty → m ≤ (X.endsAt x).ncard) :
    m * Nat.card (range fun e : {e // (X.collarStrip b e).toFun w ∈ C} =>
      ConnectedComponents.mk ((X.collarStrip b e).toFun w)) ≤
      Nat.card {e // (X.collarStrip b e).toFun w ∈ C} := by
  classical
  set f := fun e : {e // (X.collarStrip b e).toFun w ∈ C} =>
    ConnectedComponents.mk ((X.collarStrip b e).toFun w)
  have h1 := Finset.mul_card_image_le_card (f := f) Finset.univ m fun a ha => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 ha
    refine (hm _ e.2 ⟨e, (mem_endsAt_iff b w).2 mem_connectedComponent⟩).trans_eq ?_
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext e'
    rw [mem_endsAt_iff b w]
    constructor
    · exact fun h => ⟨⟨e', hC.connectedComponent_subset e.2 h⟩, Finset.mem_coe.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ConnectedComponents.coe_eq_coe'.2 h⟩), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ConnectedComponents.coe_eq_coe'.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
  rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, ← image_univ,
    ← Finset.coe_univ, ← Finset.coe_image, ncard_coe_finset]

end Ends

/-- Points of one component of a piece of a surface are joined in it. -/
theorem joinedIn_range {M N : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    [TopologicalSpace N] {f : M → N} (hf : Continuous f) {z : N} {x y : M}
    (hx : f x ∈ connectedComponent z) (hy : f y ∈ connectedComponent z)
    (h : ConnectedComponents.mk x = .mk y) :
    JoinedIn (Subtype.val ⁻¹' range f) (⟨f x, hx⟩ : connectedComponent z) ⟨f y, hy⟩ := by
  rw [eq_comm, ConnectedComponents.coe_eq_coe', ← pathComponent_eq_connectedComponent] at h
  obtain ⟨p⟩ := h
  exact ⟨(p.map hf).subtypeMk fun t => (connectedComponent_eq hx).ge
    ((isPreconnected_range (p.map hf).continuous).subset_connectedComponent
      ⟨0, (p.map hf).source⟩ ⟨t, rfl⟩), fun t => ⟨p t, rfl⟩⟩

/-- The fundamental group of a disc has no generators, that of an annulus has one. -/
theorem exists_closure_eq_top {X : SurfaceFamily α β n} {x : X.carrier}
    (h : SimplyConnectedSpace (connectedComponent x) ∧ (X.endsAt x).ncard ≤ 2 ∨
      Nonempty (connectedComponent x ≃ₜ Circle × unitInterval)) :
    PathConnectedSpace (connectedComponent x) ∧
      ∃ T : Set (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩),
        T.Finite ∧ Subgroup.closure T = ⊤ ∧ (X.endsAt x).ncard + 2 * T.ncard ≤ 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨⟨φ⟩⟩
  · exact ⟨inferInstance, ∅, finite_empty, (Subgroup.eq_top_iff' _).2 fun g =>
      Subsingleton.elim 1 g ▸ one_mem _, by simpa using h2⟩
  · have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have : CompactSpace (connectedComponent x) := φ.symm.compactSpace
    let E := FundamentalGroup.homeoCircleProdEquiv φ ⟨x, mem_connectedComponent⟩
    refine ⟨FundamentalGroup.pathConnectedSpace_of_circleProd φ, {E.symm (.ofAdd 1)},
      finite_singleton _, (Subgroup.eq_top_iff' _).2 fun g => ?_,
        by simp [endsAt_eq_empty (isCompact_iff_compactSpace.2 this)]⟩
    rw [← Subgroup.zpowers_eq_closure]
    exact ⟨(E g).toAdd, E.injective (by simp [← ofAdd_zsmul])⟩

/-- **Discs with few ends**: if a disc with at most two ends or an annulus without ends is cut into
strips and discs, one of the discs has at most two ends. -/
theorem IsComposite.exists_ncard_endsAt_le_two {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0}
    {Z : SurfaceFamily α β 0} {i j} (h : IsComposite B D Z i j)
    (hB : ∀ x : B.carrier, (B.endsAt x).Nonempty) (hne : ∀ e, B.next e ≠ e)
    (hr : ∀ k, (B.next (.inl k)).isRight) (b : ExtendedSimplex 0) (z : Z.carrier)
    (hz : SimplyConnectedSpace (connectedComponent z) ∧ (Z.endsAt z).ncard ≤ 2 ∨
      Nonempty (connectedComponent z ≃ₜ Circle × unitInterval)) :
    ∃ x : D.carrier, j b x ∈ connectedComponent z ∧ (D.endsAt x).ncard ≤ 2 := by
  by_contra! H
  have : LocallyConnectedSpace Z.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Z.carrier
  have : LocallyPathConnectedSpace B.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) B.carrier
  have : LocallyPathConnectedSpace D.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) D.carrier
  have hi := h.left.isEmbeddingFamily.isOpenEmbedding b
  have hj := h.right.isEmbeddingFamily.isOpenEmbedding b
  have hV : IsClopen (connectedComponent z) := isClopen_connectedComponent
  let w := middlePoint 0
  -- the surface contains a disc
  obtain ⟨x₀, hx₀⟩ : ∃ x, j b x ∈ connectedComponent z := by
    rcases h.mem_range b z with ⟨y, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨k, hk⟩ : ∃ k, .inr k ∈ B.endsAt y := by
        obtain ⟨k | k, he⟩ := hB y
        · obtain ⟨l, hl⟩ := Sum.isRight_iff.1 (hr k)
          exact ⟨l, hl ▸ next_mem_endsAt he⟩
        · exact ⟨k, he⟩
      refine ⟨D.incoming k b w, ?_⟩
      rw [← h.glue]
      exact hi.continuous.mapsTo_connectedComponent y ((mem_endsAt_iff b w).1 hk)
    · exact ⟨x, mem_connectedComponent⟩
  -- the number of open boundaries
  let f := fun e : {e // (B.collarStrip b e).toFun w ∈ i b ⁻¹' connectedComponent z} =>
    ConnectedComponents.mk ((B.collarStrip b e).toFun w)
  let g := fun e : {e // (D.collarStrip b e).toFun w ∈ j b ⁻¹' connectedComponent z} =>
    ConnectedComponents.mk ((D.collarStrip b e).toFun w)
  have h1 : 2 * Nat.card (range f) ≤ _ :=
    mul_card_range_le b w (hV.preimage hi.continuous) fun x _ ⟨e, he⟩ =>
      (one_lt_ncard (toFinite _)).2 ⟨e, he, _, next_mem_endsAt he, (hne e).symm⟩
  have h2 : 3 * Nat.card (range g) ≤ _ :=
    mul_card_range_le b w (hV.preimage hj.continuous) fun x hx _ => H x hx
  let K := {k // i b (B.outgoing k b w) ∈ connectedComponent z}
  let n₀ := Nat.card {k // i b (B.incoming k b w) ∈ connectedComponent z}
  let n₁ := Nat.card {k // j b (D.outgoing k b w) ∈ connectedComponent z}
  have h3 : Nat.card {e // (B.collarStrip b e).toFun w ∈ i b ⁻¹' connectedComponent z} =
    n₀ + Nat.card K := (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum
  have h4 : Nat.card {e // (D.collarStrip b e).toFun w ∈ j b ⁻¹' connectedComponent z} =
      Nat.card K + n₁ := by
    refine (Nat.card_congr Equiv.subtypeSum).trans (Nat.card_sum.trans (congrArg (· + n₁) ?_))
    exact Nat.card_congr (Equiv.subtypeEquivRight fun k => by rw [h.glue]; rfl)
  have h5 : (Z.endsAt z).ncard = n₀ + n₁ := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun e => mem_endsAt_iff b w)).trans
      ((Nat.card_congr Equiv.subtypeSum).trans (Nat.card_sum.trans (congrArg₂ _ ?_ ?_)))
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun k => by rw [← h.incoming]; rfl)
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun k => by rw [← h.outgoing]; rfl)
  obtain ⟨hp, T, hTf, hT, h6⟩ := exists_closure_eq_top hz
  have h7 : 0 < Nat.card (range g) := by
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (pos_of_gt (H x₀ hx₀)).ne'
    exact Nat.card_pos_iff.2 ⟨⟨_, ⟨e, (hV.preimage hj.continuous).connectedComponent_subset hx₀
      ((mem_endsAt_iff b w).1 he)⟩, rfl⟩, inferInstance⟩
  rcases isEmpty_or_nonempty K with hK | hK
  · have h8 := Nat.card_of_isEmpty (α := K)
    omega
  -- the overlaps of the strips and the discs
  have hK' : ∀ k : K, (D.collarStrip b (.inl k.1)).toFun w ∈ j b ⁻¹' connectedComponent z :=
    fun k => show j b (D.incoming k b w) ∈ _ from h.glue k.1 b w ▸ k.2
  have h8 := VanKampen.card_lt_card_add_card_add_ncard hTf hT
    (hi.isOpen_range.preimage continuous_subtype_val)
    (hj.isOpen_range.preimage continuous_subtype_val) (eq_univ_of_forall fun v => h.mem_range b v)
    (W := fun k : K => Subtype.val ⁻¹' range fun w => i b (B.outgoing k b w))
    (fun k => ?_) (fun k => ⟨⟨_, k.2⟩, w, rfl⟩) (fun k l hkl => ?_) ?_
    (p := fun k : K => rangeFactorization f ⟨.inr k.1, k.2⟩)
    (q := fun k : K => rangeFactorization g ⟨.inl k.1, hK' k⟩) ?_ ?_
  · change Nat.card K < Nat.card (range f) + Nat.card (range g) + T.ncard at h8
    have h9 := Nat.card_pos (α := K)
    omega
  · exact ((hi.comp ((B.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding b)).isOpen_range
      ).preimage continuous_subtype_val
  · refine disjoint_left.2 ?_
    rintro v ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    exact B.outgoing_ne k l (fun h => hkl (Subtype.ext h)) b w₁ w₂ (hi.injective (h₁.trans h₂.symm))
  · rintro ⟨v, hv⟩ ⟨⟨x, hx : i b x = v⟩, y, hy : j b y = v⟩
    obtain ⟨k, w₁, rfl, -⟩ := (h.eq_iff b x y).1 (hx.trans hy.symm)
    refine mem_iUnion.2 ⟨⟨k, (hV.preimage hi.continuous).connectedComponent_subset
      (show i b _ ∈ _ from hx ▸ hv) (ConnectedComponents.coe_eq_coe'.1
        (B.mk_collarStrip_eq (.inr k) b b w w₁))⟩, w₁, hx⟩
  · rintro k l hkl ⟨_, hx⟩ ⟨w₁, rfl⟩ ⟨_, hy⟩ ⟨w₂, rfl⟩
    exact joinedIn_range hi.continuous hx hy ((B.mk_collarStrip_eq (.inr k.1) b b w₁ w).trans
      ((congrArg Subtype.val hkl).trans (B.mk_collarStrip_eq (.inr l.1) b b w w₂)))
  · rintro k l hkl ⟨v₁, hx⟩ ⟨w₁, h₁⟩ ⟨v₂, hy⟩ ⟨w₂, h₂⟩
    obtain rfl : j b (D.incoming k b w₁) = v₁ := (h.glue k.1 b w₁).symm.trans h₁
    obtain rfl : j b (D.incoming l b w₂) = v₂ := (h.glue l.1 b w₂).symm.trans h₂
    exact joinedIn_range hj.continuous hx hy ((D.mk_collarStrip_eq (.inl k.1) b b w₁ w).trans
      ((congrArg Subtype.val hkl).trans (D.mk_collarStrip_eq (.inl l.1) b b w w₂)))

end StatementNotions.OpenModuli.SurfaceFamily
