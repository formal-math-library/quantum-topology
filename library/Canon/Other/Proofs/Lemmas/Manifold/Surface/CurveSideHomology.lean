import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets

/-!
# The first homology of the two sides of a separating curve

When a simple closed curve separates a closed connected oriented surface, its complement has two
sides. Collapsing all but one side to a point gives a closed surface with that side as the
complement of the point, so the first homology of a side injects into that of the surface, and the
images of the two sides meet in zero. A loop near a side is pushed into it, so the two images also
span.

## Main definitions

* `Canon.SimpleClosedCurve.AreSides`: two sets are the sides of a curve, told apart by a band.

## Main results

* `Canon.SimpleClosedCurve.exists_areSides`: a separating curve has two sides.
* `Canon.SimpleClosedCurve.AreSides.exists_collapse`: the map which keeps one side.
* `Canon.SimpleClosedCurve.AreSides.isCompl_range`: homology is the sum of that of the sides.
* `Canon.SimpleClosedCurve.AreSides.mem_commutator_of_abelianizedClass_eq_zero`: the homology of
  a side injects.
-/

noncomputable section

open Set Function Filter Topology Module TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- An open collar may be pushed along itself by a continuous amount with compact support, by a map
homotopic to the identity. -/
theorem exists_collarPush_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space X] {b : Y × ℝ → X} (hb : IsOpenEmbedding b) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ s, 2 ≤ |s| → g s = 0) :
    ∃ r : C(X, X), r.Homotopic (ContinuousMap.id X) ∧ (∀ y s, r (b (y, s)) = b (y, s + g s)) ∧
      ∀ x ∉ range b, r x = x := by
  let H : ℝ → X → X := fun τ => extend b (fun z => b (z.1, z.2 + τ * g z.2)) id
  have hH : ∀ τ q, H τ (b q) = b (q.1, q.2 + τ * g q.2) := fun τ q =>
    hb.injective.extend_apply _ _ q
  set K : Set X := b '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
  have hout : ∀ τ, ∀ x ∉ K, H τ x = x := fun τ x hx => by
    by_cases h : x ∈ range b
    · obtain ⟨q, rfl⟩ := h
      rw [hH, hg0 q.2 (le_of_not_gt fun hq => hx ⟨q, ⟨trivial, (abs_lt.1 hq).1.le,
        (abs_lt.1 hq).2.le⟩, rfl⟩), mul_zero, add_zero]
    · exact extend_apply' _ _ _ h
  have hc : Continuous fun p : ℝ × X => H p.1 p.2 := continuous_iff_continuousAt.2 fun ⟨τ, x⟩ => by
    by_cases h : x ∈ range b
    · obtain ⟨q, rfl⟩ := h
      show ContinuousAt (fun p : ℝ × X => H p.1 p.2) (Prod.map id b (τ, q))
      rw [← ((IsOpenEmbedding.id (X := ℝ)).prodMap hb).continuousAt_iff]
      refine Continuous.continuousAt ?_
      show Continuous fun z : ℝ × Y × ℝ => H z.1 (b z.2)
      simp only [hH]
      exact hb.continuous.comp (by fun_prop)
    · exact continuousAt_snd.congr (Filter.eventuallyEq_of_mem
        ((hK.isOpen_compl.preimage continuous_snd).mem_nhds fun hx => h (image_subset_range _ _ hx))
        fun p hp => (hout p.1 p.2 hp).symm)
  refine ⟨⟨H 1, hc.comp (continuous_const.prodMk continuous_id)⟩, ?_,
    fun y s => by show H 1 _ = _; rw [hH, one_mul],
    fun x hx => show H 1 x = x from extend_apply' _ _ _ hx⟩
  refine ContinuousMap.Homotopic.symm ⟨
    { toFun := fun p => H p.1 p.2
      continuous_toFun := hc.comp (continuous_subtype_val.prodMap continuous_id)
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }⟩
  show H 0 x = x
  by_cases h : x ∈ range b
  · obtain ⟨q, rfl⟩ := h
    rw [hH, zero_mul, add_zero]
  · exact extend_apply' _ _ _ h

namespace SimpleClosedCurve

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {γ : SimpleClosedCurve (𝓡 2) M} {e : ℝ × ℝ → M} {U V : Set M}

/-- The open connected sets `U` and `V` are the two sides of the curve, on the positive and the
negative side of the band `e`. -/
structure AreSides (γ : SimpleClosedCurve (𝓡 2) M) (e : ℝ × ℝ → M) (U V : Set M) : Prop where
  isAnnularBand : IsAnnularBand (𝓡 2) e
  core : ∀ t, e (t, 0) = γ t
  isOpen_left : IsOpen U
  isOpen_right : IsOpen V
  isConnected_left : IsConnected U
  isConnected_right : IsConnected V
  disjoint : Disjoint U V
  union_eq : U ∪ V = γ.rangeᶜ
  pos_subset : e '' (univ ×ˢ Ioi 0) ⊆ U
  neg_subset : e '' (univ ×ˢ Iio 0) ⊆ V

omit [CompactSpace M] in
/-- A curve which separates a connected surface has two sides. -/
theorem exists_areSides [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    (hγ : ¬ IsPreconnected γ.rangeᶜ) : ∃ e U V, γ.AreSides e U V := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band_subset o isOpen_univ (subset_univ _)
  have hpos := he.image_prod_subset_compl hcore (self_notMem_Ioi (a := (0 : ℝ)))
  have hneg := he.image_prod_subset_compl hcore (self_notMem_Iio (a := (0 : ℝ)))
  have hnot : ∀ z, ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range :=
    fun z h => hγ <| by
      rw [PreconnectedSpace.connectedComponent_eq_univ] at h
      rw [show γ.rangeᶜ = connectedComponentIn γ.rangeᶜ z from
        Subset.antisymm (fun y hy => (h (mem_univ y)).resolve_right hy)
          (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
  have hside := fun z hz => he.side_subset_connectedComponentIn hcore hz (hnot z)
  have hp₁ : e (0, 1) ∈ e '' (univ ×ˢ Ioi (0 : ℝ)) := ⟨_, ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩
  have hn₁ : e (0, -1) ∈ e '' (univ ×ˢ Iio (0 : ℝ)) :=
    ⟨_, ⟨trivial, mem_Iio.2 neg_one_lt_zero⟩, rfl⟩
  set U := connectedComponentIn γ.rangeᶜ (e (0, 1))
  set V := connectedComponentIn γ.rangeᶜ (e (0, -1))
  have hU : e '' (univ ×ˢ Ioi 0) ⊆ U :=
    ((he.isConnected_image_prod isConnected_Ioi).isPreconnected).subset_connectedComponentIn hp₁
      hpos
  have hV : e '' (univ ×ˢ Iio 0) ⊆ V :=
    ((he.isConnected_image_prod isConnected_Iio).isPreconnected).subset_connectedComponentIn hn₁
      hneg
  have hdisj : Disjoint U V := disjoint_left.2 fun y hyU hyV => by
    have e₁ : U = connectedComponentIn γ.rangeᶜ y := connectedComponentIn_eq hyU
    have e₂ : V = connectedComponentIn γ.rangeᶜ y := connectedComponentIn_eq hyV
    rcases hside y (connectedComponentIn_subset _ _ hyU) with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact disjoint_left.1 hd (e₂ ▸ hV hn₁) hn₁
    · exact disjoint_left.1 hd (e₁ ▸ hU hp₁) hp₁
  refine ⟨e, U, V, he, hcore, γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn,
    γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 (hpos hp₁),
    isConnected_connectedComponentIn_iff.2 (hneg hn₁), hdisj, ?_, hU, hV⟩
  refine Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
    (connectedComponentIn_subset _ _)) fun y hy => ?_
  rcases hside y hy with ⟨hs, -⟩ | ⟨hs, -⟩
  · exact .inl ((connectedComponentIn_eq (hs hp₁)) ▸ mem_connectedComponentIn hy :)
  · exact .inr ((connectedComponentIn_eq (hs hn₁)) ▸ mem_connectedComponentIn hy :)

namespace AreSides

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- Turning the band over exchanges the sides. -/
theorem symm (h : γ.AreSides e U V) : γ.AreSides (fun q => e (q.1, -q.2)) V U where
  isAnnularBand := h.isAnnularBand.flip
  core t := by simp [h.core]
  isOpen_left := h.isOpen_right
  isOpen_right := h.isOpen_left
  isConnected_left := h.isConnected_right
  isConnected_right := h.isConnected_left
  disjoint := h.disjoint.symm
  union_eq := by rw [union_comm, h.union_eq]
  pos_subset := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact h.neg_subset ⟨(q.1, -q.2), ⟨trivial, neg_neg_of_pos (show 0 < q.2 from hq)⟩, rfl⟩
  neg_subset := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact h.pos_subset ⟨(q.1, -q.2), ⟨trivial, neg_pos.2 (show q.2 < 0 from hq)⟩, rfl⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A side lies off the curve. -/
theorem left_subset (h : γ.AreSides e U V) : U ⊆ γ.rangeᶜ :=
  subset_union_left.trans h.union_eq.subset

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A side is path connected. -/
theorem pathConnectedSpace (h : γ.AreSides e U V) : PathConnectedSpace U := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact isPathConnected_iff_pathConnectedSpace.1
    (h.isOpen_left.isConnected_iff_isPathConnected.1 h.isConnected_left)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A side is a component of the complement of the curve. -/
theorem eq_connectedComponentIn (h : γ.AreSides e U V) {z : M} (hz : z ∈ U) :
    U = connectedComponentIn γ.rangeᶜ z := by
  refine Subset.antisymm (h.isConnected_left.isPreconnected.subset_connectedComponentIn hz
    h.left_subset) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union h.isOpen_left
    h.isOpen_right h.disjoint ?_ ⟨z, mem_connectedComponentIn (h.left_subset hz), hz⟩
  rw [h.union_eq]
  exact connectedComponentIn_subset _ _

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- The closure of a side is the side with the curve. -/
theorem closure_eq (h : γ.AreSides e U V) : closure U = U ∪ γ.range := by
  refine Subset.antisymm (fun y hy => ?_) (union_subset subset_closure ?_)
  · by_contra hy'
    simp only [mem_union, not_or] at hy'
    have : y ∈ V := (h.union_eq.symm.subset hy'.2).resolve_left hy'.1
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.1 hy V h.isOpen_right this
    exact disjoint_left.1 h.disjoint hwU hwV
  · exact (h.isAnnularBand.range_core_subset_closure h.core
      (S := Ioi (0 : ℝ)) (by simp)).trans (closure_mono h.pos_subset)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A homeomorphism which keeps the curve and carries a point of a side into that side keeps both
sides. -/
theorem image_eq (h : γ.AreSides e U V) (g : M ≃ₜ M) (hg : g '' γ.range = γ.range) {p : M}
    (hp : p ∈ U) (hgp : g p ∈ U) : g '' U = U ∧ g '' V = V := by
  have hcompl : g '' γ.rangeᶜ = γ.rangeᶜ := by
    rw [image_compl_eq g.bijective, hg]
  have hsub : ∀ k : M ≃ₜ M, k '' γ.rangeᶜ = γ.rangeᶜ → ∀ x ∈ U, k x ∈ U → k '' U ⊆ U :=
    fun k hk x hx hkx => (h.isConnected_left.isPreconnected.image k k.continuous.continuousOn
      ).subset_left_of_subset_union h.isOpen_left h.isOpen_right h.disjoint
        (h.union_eq.symm ▸ hk ▸ image_mono h.left_subset) ⟨k x, ⟨x, hx, rfl⟩, hkx⟩
  have hsymm : g.symm '' γ.rangeᶜ = γ.rangeᶜ := by
    conv_lhs => rw [← hcompl]
    exact g.toEquiv.symm_image_image _
  have hU : g '' U = U := Subset.antisymm (hsub g hcompl p hp hgp) fun y hy =>
    ⟨g.symm y, hsub g.symm hsymm (g p) hgp (by rwa [g.symm_apply_apply]) ⟨y, hy, rfl⟩,
      g.apply_symm_apply y⟩
  refine ⟨hU, ?_⟩
  have hV : V = γ.rangeᶜ \ U := by
    rw [← h.union_eq, union_sdiff_left, h.disjoint.symm.sdiff_eq_left]
  rw [hV, image_sdiff g.injective, hcompl, hU]

/-- A map which is the identity on one side and collapses the rest of the surface to a point: its
target is a closed connected oriented surface. -/
theorem exists_collapse (o : ManifoldOrientation (𝓡 2) M) (h : γ.AreSides e U V) :
    ∃ (T : ClosedOrientedManifold 2) (_ : ConnectedSpace T.carrier) (q : T.carrier)
      (κ : C(M, T.carrier)) (φ : U ≃ₜ ({q}ᶜ : Set T.carrier)),
      (∀ x : U, κ x = φ x) ∧ ∀ x ∉ U, κ x = q := by
  classical
  let S : ClosedOrientedManifold 2 := { carrier := M, orientation := o }
  let γ' : SimpleClosedCurve (𝓡 2) S.carrier := γ
  obtain ⟨c, hc⟩ := γ'.exists_cutAndCap_band (e := e) h.isAnnularBand h.core
  obtain ⟨z, hz⟩ := h.isConnected_left.nonempty
  have hUQ := h.eq_connectedComponentIn hz
  have hzγ : z ∉ γ.range := h.left_subset hz
  have hnot : ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range := fun hsub => by
    obtain ⟨v, hv⟩ := h.isConnected_right.nonempty
    have : v ∈ connectedComponent z := by
      have hγz : γ 0 ∈ connectedComponent z :=
        isClosed_connectedComponent.closure_subset_iff.2
          (hUQ.subset.trans ((isPreconnected_connectedComponentIn.subset_connectedComponent
            (mem_connectedComponentIn hzγ)))) (h.closure_eq.symm.subset (.inr ⟨0, rfl⟩))
      rw [connectedComponent_eq hγz]
      exact isClosed_connectedComponent.closure_subset_iff.2
        (h.isConnected_right.isPreconnected.closure.subset_connectedComponent
          (h.symm.closure_eq.symm.subset (.inr ⟨0, rfl⟩))) (subset_closure (subset_closure hv))
    rcases hsub this with h' | h'
    · exact disjoint_left.1 h.disjoint (hUQ.symm.subset h') hv
    · exact h.symm.left_subset hv h'
  obtain ⟨p, hpU, hp⟩ := c.exists_capped_component hzγ hnot
  rw [← hUQ] at hpU hp
  have hpos : ∀ t s : ℝ, 0 < s → c.band (t, s) ∈ U := fun t s hs =>
    hc.symm ▸ h.pos_subset ⟨(t, s), ⟨trivial, hs⟩, rfl⟩
  have hd₁ : c.disc₁ 0 = p := by
    have h1 : c.disc₁ 0 ∈ connectedComponent p := by
      have : (comap (Prod.snd : ℝ × ℝ → ℝ) (𝓝[>] (0 : ℝ))).NeBot := comap_neBot fun t ht => by
        obtain ⟨s, hs⟩ := Filter.nonempty_of_mem ht
        exact ⟨(0, s), hs⟩
      refine isClosed_connectedComponent.mem_of_tendsto c.tendsto_band_pos ?_
      filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with w hw
      exact hp.symm.subset (.inr ⟨_, hpos w.1 w.2 hw, rfl⟩)
    refine (hp.subset h1).resolve_right ?_
    rintro ⟨x, hx, hxe⟩
    exact c.mapsTo_toFun (h.left_subset hx) (.inl hxe)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) c.surface.carrier
  let O : Opens c.surface.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let T := c.surface.part O isClosed_connectedComponent
  have hT : ConnectedSpace T.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  have hmem : ∀ x : M, (if x ∈ U then c.toFun x else p) ∈ connectedComponent p := fun x => by
    split_ifs with hx
    exacts [hp.symm.subset (.inr ⟨x, hx, rfl⟩), mem_connectedComponent]
  have hκc : Continuous fun x : M => if x ∈ U then c.toFun x else p :=
    continuous_iff_continuousAt.2 fun x => by
    by_cases hxγ : x ∈ γ.range
    · obtain ⟨t, rfl⟩ := hxγ
      have ht : γ t ∉ U := fun hU => h.left_subset hU ⟨t, rfl⟩
      intro W hW
      beta_reduce at hW
      rw [if_neg ht] at hW
      obtain ⟨A, hA, hAW⟩ := c.tendsto_band_pos (hd₁.symm ▸ hW)
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhdsWithin_iff.1 hA
      have hO : IsOpen (e '' (univ ×ˢ Ioo (-ε) ε)) :=
        h.isAnnularBand.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      refine Filter.mem_map.2 (Filter.mem_of_superset
        (hO.mem_nhds ⟨(t, 0), ⟨trivial, neg_neg_of_pos hε, hε⟩,
        h.core t⟩) ?_)
      rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      show (if e (u, s) ∈ U then c.toFun (e (u, s)) else p) ∈ W
      split_ifs with hU
      · have hs0 : 0 < s := by
          by_contra hs0
          rcases (not_lt.1 hs0).lt_or_eq with hlt | rfl
          · exact disjoint_left.1 h.disjoint hU (h.neg_subset ⟨(u, s), ⟨trivial, hlt⟩, rfl⟩)
          · exact h.left_subset hU ⟨u, (h.core u).symm⟩
        rw [← hc]
        exact hAW (show ((u, s) : ℝ × ℝ).2 ∈ A from
          hεA ⟨by simpa [Real.dist_eq, abs_of_pos hs0] using hs.2, hs0⟩)
      · exact mem_of_mem_nhds hW
    · rcases (h.union_eq.symm.subset hxγ) with hx | hx
      · exact ((c.contMDiffOn_toFun.continuousOn.continuousAt
          (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hxγ))).congr
          (Filter.eventuallyEq_of_mem (h.isOpen_left.mem_nhds hx) fun y hy => (if_pos hy).symm)
      · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (h.isOpen_right.mem_nhds hx)
          fun y hy => (if_neg (disjoint_right.1 h.disjoint hy)).symm)
  let κ : C(M, T.carrier) :=
    ⟨fun x => ⟨if x ∈ U then c.toFun x else p, hmem x⟩, hκc.subtype_mk _⟩
  let q : T.carrier := ⟨p, mem_connectedComponent⟩
  have hq : ∀ y : ({q}ᶜ : Set T.carrier), y.1.1 ∈ c.toFun '' U := fun y =>
    (hp.subset y.1.2).resolve_left fun h' => y.2 (Subtype.ext h')
  have hback : ∀ y : ({q}ᶜ : Set T.carrier), c.invFun y.1.1 ∈ U := fun y => by
    obtain ⟨x, hx, hxy⟩ := hq y
    rwa [← hxy, c.leftInvOn (h.left_subset hx)]
  have hfwd : ∀ x : U, κ x ∈ ({q}ᶜ : Set T.carrier) := fun x hx => hpU ⟨x, x.2, by
    have := congrArg Subtype.val (mem_singleton_iff.1 hx)
    simpa [κ, q, x.2] using this⟩
  refine ⟨T, hT, q, κ,
    { toFun := fun x => ⟨κ x, hfwd x⟩
      invFun := fun y => ⟨c.invFun y.1.1, hback y⟩
      left_inv := fun x => Subtype.ext (by
        show c.invFun (if (x : M) ∈ U then c.toFun x else p) = x
        rw [if_pos x.2]
        exact c.leftInvOn (h.left_subset x.2))
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        show (if c.invFun y.1.1 ∈ U then c.toFun (c.invFun y.1.1) else p) = y.1.1
        rw [if_pos (hback y)]
        obtain ⟨x, hx, hxy⟩ := hq y
        rw [← hxy, c.leftInvOn (h.left_subset hx)]))
      continuous_toFun := (κ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (c.contMDiffOn_invFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun y => by
          obtain ⟨x, hx, hxy⟩ := hq y
          rw [comp_apply, ← hxy]
          exact c.mapsTo_toFun (h.left_subset hx)) _ },
    fun x => rfl, fun x hx => Subtype.ext (if_neg hx)⟩

/-- The first homology of a side injects into that of the surface. -/
theorem injective_reducedMap (o : ManifoldOrientation (𝓡 2) M) (h : γ.AreSides e U V) :
    Injective (reducedMap (subtypeInclusion U) (0 + 1)) ∧
      ∀ u v, reducedMap (subtypeInclusion U) (0 + 1) u = reducedMap (subtypeInclusion V) (0 + 1) v →
        u = 0 := by
  obtain ⟨T, hT, q, κ, φ, hκ, hκq⟩ := h.exists_collapse o
  have hU := h.pathConnectedSpace
  obtain ⟨z, hz⟩ := h.isConnected_left.nonempty
  have := T.pathConnectedSpace_compl_point q
  have hj : Injective (reducedMap (subtypeInclusion ({q}ᶜ : Set T.carrier)) (0 + 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨c, rfl⟩ := (bijective_toReducedHomology (φ ⟨z, hz⟩)).2 a
    rw [reducedMap_toReducedHomology] at ha
    have : PathConnectedSpace T.carrier := by
      have : LocallyPathConnectedSpace T.carrier :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
      exact pathConnectedSpace_iff_connectedSpace.2 hT
    have h0 : AbelianizedFundamentalGroup.map (subtypeInclusion ({q}ᶜ : Set T.carrier))
        (φ ⟨z, hz⟩) c = 0 := (bijective_toReducedHomology _).1 (ha.trans (map_zero _).symm)
    rw [(injective_iff_map_eq_zero _).1 (T.injective_map_compl_point (φ ⟨z, hz⟩)) c h0, map_zero]
  let φ' : C(U, ({q}ᶜ : Set T.carrier)) := φ
  have hcomp : κ.comp (subtypeInclusion U) = (subtypeInclusion _).comp φ' :=
    ContinuousMap.ext hκ
  have key : ∀ u, reducedMap κ (0 + 1) (reducedMap (subtypeInclusion U) (0 + 1) u) = 0 → u = 0 :=
    fun u hu => by
    rw [← reducedMap_comp, hcomp, reducedMap_comp] at hu
    have h1 : reducedMap φ' (0 + 1) u = 0 := hj (hu.trans (map_zero _).symm)
    have h2 := congrArg (reducedMap (φ.symm : C(({q}ᶜ : Set T.carrier), U)) (0 + 1)) h1
    rwa [map_zero, ← reducedMap_comp, show (φ.symm : C(_, U)).comp φ' = ContinuousMap.id _ from
      ContinuousMap.ext φ.symm_apply_apply, reducedMap_id] at h2
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => key u (by rw [hu, map_zero]),
    fun u v huv => key u ?_⟩
  rw [huv, ← reducedMap_comp, show κ.comp (subtypeInclusion V) = ContinuousMap.const V q from
    ContinuousMap.ext fun x => hκq x (disjoint_right.1 h.disjoint x.2), reducedMap_const]

omit [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A class of the surface is a sum of classes of the two sides. -/
theorem exists_eq_add [ConnectedSpace M] (h : γ.AreSides e U V)
    (x : ReducedHomology M (0 + 1)) :
    ∃ u v, reducedMap (subtypeInclusion U) (0 + 1) u +
      reducedMap (subtypeInclusion V) (0 + 1) v = x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨b, hb, hbe⟩ := h.isAnnularBand.exists_isOpenEmbedding_circle
  have hb' : ∀ y : Circle, ∃ t, ∀ s, b (y, s) = e (t, s) := fun y => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi y
    exact ⟨t.1, hbe t.1⟩
  set N : Set M := b '' (univ ×ˢ Ioo (-(1 / 4)) (1 / 4)) with hN
  have hNo : IsOpen N := hb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hcirc : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hNp : IsPathConnected N :=
    ((pathConnectedSpace_iff_univ.1 hcirc).prod
      ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num)))).image hb.continuous
  let g : ℝ → ℝ := fun s => max 0 (1 - |s| / 2) / 2
  have hg : Continuous g := by fun_prop
  have hg0 : ∀ s, 2 ≤ |s| → g s = 0 := fun s hs => by
    show max 0 _ / 2 = 0
    rw [max_eq_left (by linarith), zero_div]
  have hgs : ∀ s, |s| < 1 / 4 → 1 / 4 < g s := fun s hs => by
    show _ < max 0 _ / 2
    linarith [le_max_right (0 : ℝ) (1 - |s| / 2)]
  have hgn : ∀ s, 0 ≤ g s := fun s => div_nonneg (le_max_left _ _) zero_le_two
  -- the two pushes
  obtain ⟨rU, hrU, hrUb, hrU'⟩ := exists_collarPush_homotopic hb hg hg0
  obtain ⟨rV, hrV, hrVb, hrV'⟩ := exists_collarPush_homotopic hb hg.neg
    fun s hs => by rw [Pi.neg_apply, hg0 s hs, neg_zero]
  have hmU : MapsTo rU (U ∪ N) U := fun y hy => by
    by_cases hyb : y ∈ Set.range b
    · obtain ⟨⟨w, s⟩, rfl⟩ := hyb
      obtain ⟨t, ht⟩ := hb' w
      rw [hrUb, ht]
      refine h.pos_subset ⟨(t, s + g s), ⟨trivial, show 0 < s + g s from ?_⟩, rfl⟩
      rcases hy with hy | ⟨r, hr, hre⟩
      · by_contra hle
        rcases ((not_lt.1 hle).trans' (le_add_of_nonneg_right (hgn s))).lt_or_eq with hlt | heq
        · exact disjoint_left.1 h.disjoint hy
            (ht s ▸ h.neg_subset ⟨(t, s), ⟨trivial, hlt⟩, rfl⟩)
        · exact h.left_subset hy ⟨t, by rw [ht, heq, h.core]⟩
      · obtain rfl := congrArg Prod.snd (hb.injective hre)
        linarith [hgs r.2 (abs_lt.2 hr.2), hr.2.1]
    · rw [hrU' y hyb]
      exact hy.resolve_right fun hy => hyb (image_subset_range _ _ hy)
  have hmV : MapsTo rV (V ∪ N) V := fun y hy => by
    by_cases hyb : y ∈ Set.range b
    · obtain ⟨⟨w, s⟩, rfl⟩ := hyb
      obtain ⟨t, ht⟩ := hb' w
      rw [hrVb, ht]
      refine h.neg_subset ⟨(t, s + -g s), ⟨trivial, show s + -g s < 0 from ?_⟩, rfl⟩
      rcases hy with hy | ⟨r, hr, hre⟩
      · by_contra hle
        rcases ((not_lt.1 hle).trans (by linarith [hgn s] : s + -g s ≤ s)).lt_or_eq with hlt | heq
        · exact disjoint_right.1 h.disjoint hy
            (ht s ▸ h.pos_subset ⟨(t, s), ⟨trivial, hlt⟩, rfl⟩)
        · exact h.symm.left_subset hy ⟨t, by rw [ht, ← heq, h.core]⟩
      · obtain rfl := congrArg Prod.snd (hb.injective hre)
        linarith [hgs r.2 (abs_lt.2 hr.2), hr.2.2]
    · rw [hrV' y hyb]
      exact hy.resolve_right fun hy => hyb (image_subset_range _ _ hy)
  -- loops near a side come from it
  set R := (reducedMap (subtypeInclusion U) (0 + 1)).range ⊔
    (reducedMap (subtypeInclusion V) (0 + 1)).range
  have hnear : ∀ {W A : Set M} (r : C(M, M)), r.Homotopic (ContinuousMap.id M) → MapsTo r A W →
      ∀ a, reducedMap (subtypeInclusion A) (0 + 1) a ∈
        (reducedMap (subtypeInclusion W) (0 + 1)).range := fun {W A} r hr hm a => by
    refine ⟨reducedMap ⟨hm.restrict, r.continuous.restrict hm⟩ (0 + 1) a, ?_⟩
    rw [← reducedMap_comp, show (subtypeInclusion W).comp ⟨hm.restrict, r.continuous.restrict hm⟩ =
      r.comp (subtypeInclusion A) from rfl, reducedMap_comp, reducedMap_eq_of_homotopic hr,
      reducedMap_id]
  obtain ⟨x₀, hx₀⟩ := hNp.nonempty
  obtain ⟨c, rfl⟩ := (bijective_toReducedHomology x₀).2 x
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective c.toMul
  obtain rfl : abelianizedClass w = c := congrArg Additive.ofMul hw
  let f : FundamentalGroup M x₀ →* Multiplicative (ReducedHomology M (0 + 1)) :=
    (toReducedHomology x₀).toMultiplicative.comp Abelianization.of
  have hAc : IsPathConnected (U ∪ N) := by
    refine (h.isOpen_left.union hNo).isConnected_iff_isPathConnected.1
      (h.isConnected_left.union ?_ hNp.isConnected)
    exact ⟨b (1, 1 / 8), by
      obtain ⟨t, ht⟩ := hb' 1
      exact ⟨ht (1 / 8) ▸ h.pos_subset ⟨(t, 1 / 8), ⟨trivial, by norm_num⟩, rfl⟩,
        ⟨(1, 1 / 8), ⟨trivial, by norm_num⟩, rfl⟩⟩⟩
  have hBc : IsPathConnected (V ∪ N) := by
    refine (h.isOpen_right.union hNo).isConnected_iff_isPathConnected.1
      (h.isConnected_right.union ?_ hNp.isConnected)
    exact ⟨b (1, -(1 / 8)), by
      obtain ⟨t, ht⟩ := hb' 1
      exact ⟨ht (-(1 / 8)) ▸ h.neg_subset ⟨(t, -(1 / 8)), ⟨trivial, by norm_num⟩, rfl⟩,
        ⟨(1, -(1 / 8)), ⟨trivial, by norm_num⟩, rfl⟩⟩⟩
  have hinter : (U ∪ N) ∩ (V ∪ N) = N := by
    rw [← inter_union_distrib_right, h.disjoint.inter_eq, empty_union]
  have hcov : ∀ y, y ∈ U ∪ N ∨ y ∈ V ∪ N := fun y => by
    by_cases hy : y ∈ γ.range
    · obtain ⟨t, rfl⟩ := hy
      exact .inl (.inr ⟨(Circle.exp (2 * Real.pi * t), 0), ⟨trivial, by norm_num⟩,
        (hbe t 0).trans (h.core t)⟩)
    · exact (h.union_eq.symm.subset hy).imp .inl .inl
  have hmem := mem_subgroup_of_two_open (h.isOpen_left.union hNo) (h.isOpen_right.union hNo) hcov
    hAc hBc (hinter.symm ▸ hNp :) (hinter.symm ▸ hx₀ :)
    (R.toSubgroup.comap f) (fun p hp => ?_) w
  · obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := AddSubgroup.mem_sup.1 (show
      toReducedHomology x₀ (abelianizedClass w) ∈ R from hmem)
    exact ⟨u, v, huv⟩
  · show toReducedHomology x₀ (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk p))) ∈ R
    have hloop : ∀ {A : Set M}, Set.range p ⊆ A → toReducedHomology x₀ (abelianizedClass
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) ∈
          (reducedMap (subtypeInclusion A) (0 + 1)).range := fun {A} hA => by
      let p' : Path (⟨x₀, p.source ▸ hA (mem_range_self 0)⟩ : A)
          ⟨x₀, p.source ▸ hA (mem_range_self 0)⟩ :=
        { toFun := fun t => ⟨p t, hA (mem_range_self t)⟩
          source' := Subtype.ext p.source
          target' := Subtype.ext p.target }
      refine ⟨toReducedHomology _ (abelianizedClass
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'))), ?_⟩
      rw [reducedMap_toReducedHomology]
      rfl
    rcases hp with hp | hp
    · obtain ⟨a, ha⟩ := hloop hp
      exact AddSubgroup.mem_sup_left (ha ▸ hnear rU hrU hmU a)
    · obtain ⟨a, ha⟩ := hloop hp
      exact AddSubgroup.mem_sup_right (ha ▸ hnear rV hrV hmV a)

/-- A loop of a side which is zero in the homology of the surface is a product of commutators of
loops of the side. -/
theorem mem_commutator_of_abelianizedClass_eq_zero (o : ManifoldOrientation (𝓡 2) M)
    (h : γ.AreSides e U V) {p : U} {g : FundamentalGroup U p}
    (hg : abelianizedClass (FundamentalGroup.map (subtypeInclusion U) p g) = 0) :
    g ∈ commutator (FundamentalGroup U p) := by
  have := h.pathConnectedSpace
  have h0 : toReducedHomology p (abelianizedClass g) = 0 := by
    refine (h.injective_reducedMap o).1 (Eq.trans ?_ (map_zero _).symm)
    rw [reducedMap_toReducedHomology]
    exact (congrArg (toReducedHomology (subtypeInclusion U p)) hg).trans (map_zero _)
  have h1 : Abelianization.of g = 1 :=
    congrArg Additive.toMul ((bijective_toReducedHomology p).1 (h0.trans (map_zero _).symm))
  exact (QuotientGroup.eq_one_iff g).1 h1

/-- In the fundamental group of the surface the loops of a side with trivial class are products
of commutators of loops of the side. -/
theorem mem_commutator_range (o : ManifoldOrientation (𝓡 2) M) (h : γ.AreSides e U V) {p : U}
    {g : FundamentalGroup M p} (hg : g ∈ (FundamentalGroup.map (subtypeInclusion U) p).range)
    (h0 : abelianizedClass g = 0) :
    g ∈ ⁅(FundamentalGroup.map (subtypeInclusion U) p).range,
      (FundamentalGroup.map (subtypeInclusion U) p).range⁆ := by
  obtain ⟨a, rfl⟩ := hg
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def]
  exact Subgroup.mem_map_of_mem _ (h.mem_commutator_of_abelianizedClass_eq_zero o h0)

/-- In the abelianised fundamental group at a point of one side the classes of the loops of the two
sides are complementary. -/
theorem isCompl_range [ConnectedSpace M] (o : ManifoldOrientation (𝓡 2) M)
    (h : γ.AreSides e U V) {p : U} {q : V} (δ : Path (q : M) p) :
    IsCompl (AbelianizedFundamentalGroup.map (subtypeInclusion U) p).range
      ((AbelianizedFundamentalGroup.conj δ).toAddMonoidHom.comp
        (AbelianizedFundamentalGroup.map (subtypeInclusion V) q)).range := by
  have := h.pathConnectedSpace
  have := h.symm.pathConnectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hu : ∀ a, toReducedHomology (p : M) (AbelianizedFundamentalGroup.map
    (subtypeInclusion U) p a)
      = reducedMap (subtypeInclusion U) (0 + 1) (toReducedHomology p a) := fun a =>
    (reducedMap_toReducedHomology (subtypeInclusion U) p a).symm
  have hv : ∀ a, toReducedHomology (p : M) (AbelianizedFundamentalGroup.conj δ
      (AbelianizedFundamentalGroup.map (subtypeInclusion V) q a))
      = reducedMap (subtypeInclusion V) (0 + 1) (toReducedHomology q a) := fun a =>
    (toReducedHomology_conj δ _).trans (reducedMap_toReducedHomology (subtypeInclusion V) q a).symm
  refine ⟨AddSubgroup.disjoint_def.2 ?_, codisjoint_iff.2
    ((AddSubgroup.eq_top_iff' _).2 fun c => ?_)⟩
  · rintro _ ⟨a, rfl⟩ ⟨a', ha'⟩
    have h0 : toReducedHomology p a = 0 := (h.injective_reducedMap o).2 _ (toReducedHomology q a')
      (by rw [← hu, ← hv]; exact congrArg _ ha'.symm)
    rw [(bijective_toReducedHomology p).1 (h0.trans (map_zero _).symm), map_zero]
  · obtain ⟨u, v, huv⟩ := h.exists_eq_add (toReducedHomology (p : M) c)
    obtain ⟨a, rfl⟩ := (bijective_toReducedHomology p).2 u
    obtain ⟨a', rfl⟩ := (bijective_toReducedHomology q).2 v
    rw [← hu, ← hv] at huv
    have huv' := (bijective_toReducedHomology (p : M)).1 ((map_add _ _ _).trans huv)
    exact huv' ▸ AddSubgroup.add_mem_sup ⟨a, rfl⟩ ⟨a', rfl⟩

end AreSides

end SimpleClosedCurve

end Canon

end
