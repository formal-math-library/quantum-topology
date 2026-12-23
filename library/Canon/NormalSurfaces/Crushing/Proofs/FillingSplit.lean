/-
Fillings split along a partition of their cores.
-/
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.CoveringBasic
import Canon.NormalSurfaces.Crushing.Proofs.FibredBalls

/-!
# Fillings split along their cores

When the core of a filling is a disjoint union of finitely many closed parts, every strip inside
one of them, the space falls into as many open and closed parts: a part of the core with the
handles on it and the regions whose rims it meets.  Each of these is filled in the same way.
Strips are connected, so a bijection of cores which carries their union onto the union of the
strips of another filling matches them.

## Main definitions

* `NormalSurfaces.Filling.CoreSplit`: a partition of the core.
* `NormalSurfaces.Filling.CoreSplit.partSet`, `NormalSurfaces.Filling.CoreSplit.piece`: the parts
  of the space and their fillings.

## Main results

* `NormalSurfaces.Filling.CoreSplit.isClopen_partSet`,
  `NormalSurfaces.Filling.CoreSplit.iUnion_partSet`,
  `NormalSurfaces.Filling.CoreSplit.isSphereUnion_iff`,
  `NormalSurfaces.Filling.CoreSplit.hasPotentials_partSet`.
* `NormalSurfaces.Filling.exists_equiv_strip`: strips are matched.
-/

open Set Metric Topology

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- A ball in an open or closed part is a ball of the part. -/
theorem isBallPair_preimage_val {E : Type*} [NormedAddCommGroup E] {A T U : Set X}
    (h : BallCut.IsBallPair E A T) (hA : A ⊆ U) :
    BallCut.IsBallPair E ((↑) ⁻¹' A : Set U) ((↑) ⁻¹' T) := by
  obtain ⟨a, ha⟩ := h
  let j : ((↑) ⁻¹' A : Set U) ≃ₜ A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hA y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨j.trans a, fun x => ha (j x)⟩

/-- Over a covering by open and closed parts all components are spheres exactly when this holds
in each part. -/
theorem isSphereUnion_iff_of_isClopen_cover {μ : Type*} {U : μ → Set X}
    (hU : ∀ m, IsClopen (U m)) (hcover : ⋃ m, U m = univ) :
    IsSphereUnion X ↔ ∀ m, IsSphereUnion (U m) := by
  have key : ∀ m (z : U m), Nonempty (connectedComponent z ≃ₜ connectedComponent (z : X)) := by
    intro m z
    have h : connectedComponent (z : X) = Subtype.val '' connectedComponent z := by
      refine Subset.antisymm (fun w hw => ?_)
        ((isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
          ).subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent))
      have hC := (hU m).connectedComponent_subset z.2
      refine ⟨⟨w, hC hw⟩, IsPreconnected.subset_connectedComponent
        (s := Subtype.val ⁻¹' connectedComponent (z : X)) ?_ mem_connectedComponent hw, rfl⟩
      exact isPreconnected_connectedComponent.preimage_of_isOpenMap Subtype.val_injective
        (hU m).isOpen.isOpenMap_subtype_val (by rw [Subtype.range_coe]; exact hC)
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h.symm)⟩
  constructor
  · intro h m z
    exact ⟨(key m z).some.trans (h z).some⟩
  · intro h x
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
    exact ⟨(key m ⟨x, hm⟩).some.symm.trans (h m ⟨x, hm⟩).some⟩

namespace Filling

variable [T2Space X] {ι κ : Type*} (F : Filling X ι κ)

/-- A strip is closed. -/
theorem isClosed_strip (i : ι) : IsClosed (F.strip i) := by
  rw [← F.handle_inter_core]
  exact (F.handle_ball i).isClosed.inter F.isClosed_core

/-- A strip is compact. -/
theorem isCompact_strip (i : ι) : IsCompact (F.strip i) :=
  F.isCompact_core.of_isClosed_subset (F.isClosed_strip i) (F.strip_subset_core i)

/-- A strip is connected: the sphere of its handle is, and each end disc has its circle. -/
theorem isConnected_strip (i : ι) : IsConnected (F.strip i) := by
  classical
  refine ⟨(F.isConnected_circle i false).nonempty.mono inter_subset_right,
    isPreconnected_iff_subset_of_disjoint_closed.2 fun u v hu hv hsub huv => ?_⟩
  have hsphere : IsPreconnected (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true) := by
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (F.handle_ball i)
    have : ConnectedSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
        isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
    have : ConnectedSpace ↥(F.handle i ∩ (F.strip i ∪ F.endDisc i false ∪ F.endDisc i true)) :=
      e.symm.surjective.connectedSpace e.symm.continuous
    rw [← F.handle_inter_sphere i]
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hor : ∀ b, F.circle i b ⊆ u ∨ F.circle i b ⊆ v := fun b =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (F.isConnected_circle i b).isPreconnected u v
      hu hv (inter_subset_right.trans hsub)
      (subset_empty_iff.1 fun z hz => huv.subset ⟨hz.1.2, hz.2⟩)
  let U : Set X := F.strip i ∩ u ∪ ⋃ b : {b // F.circle i b ⊆ u}, F.endDisc i b
  let V : Set X := F.strip i ∩ v ∪ ⋃ b : {b // ¬F.circle i b ⊆ u}, F.endDisc i b
  have hd : ∀ b, IsClosed (F.endDisc i b) := fun b => (F.endDisc_disc i b).isClosed
  have hnot : ∀ z ∈ F.strip i, ¬(z ∈ u ∧ z ∈ v) := fun z hz h => huv.subset ⟨hz, h⟩
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro z (⟨hs, hzu⟩ | hzU) (⟨hs', hzv⟩ | hzV)
    · exact hnot z hs ⟨hzu, hzv⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hzV
      exact hnot z hs ⟨hzu, (hor b).resolve_left b.2 ⟨hb, hs⟩⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hzU
      exact hnot z hs' ⟨b.2 ⟨hb, hs'⟩, hzv⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hzU
      obtain ⟨c, hc⟩ := mem_iUnion.1 hzV
      have hbc : (i, (b : Bool)) ≠ (i, (c : Bool)) := fun e => c.2 <| by
        rw [← show (b : Bool) = c from (Prod.ext_iff.1 e).2]
        exact b.2
      exact disjoint_left.1 (F.disjoint_endDiscs hbc) hb hc
  have hcov : F.strip i ∪ F.endDisc i false ∪ F.endDisc i true ⊆ U ∪ V := by
    have hdisc : ∀ b, F.endDisc i b ⊆ U ∪ V := fun b z hz =>
      (em (F.circle i b ⊆ u)).elim (fun h => .inl (.inr (mem_iUnion.2 ⟨⟨b, h⟩, hz⟩)))
        fun h => .inr (.inr (mem_iUnion.2 ⟨⟨b, h⟩, hz⟩))
    refine union_subset (union_subset (fun z hz => ?_) (hdisc false)) (hdisc true)
    exact (hsub hz).imp (fun h => Or.inl ⟨hz, h⟩) fun h => Or.inl ⟨hz, h⟩
  have hstrip : F.strip i ⊆ F.strip i ∪ F.endDisc i false ∪ F.endDisc i true :=
    subset_union_left.trans subset_union_left
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hsphere U V
      (((F.isClosed_strip i).inter hu).union (isClosed_iUnion_of_finite fun b => hd b.1))
      (((F.isClosed_strip i).inter hv).union (isClosed_iUnion_of_finite fun b => hd b.1)) hcov
      (by rw [hUV.inter_eq, inter_empty]) with h | h
  · refine .inl fun z hz => ?_
    rcases h (hstrip hz) with h' | h'
    · exact h'.2
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h'
      exact b.2 ⟨hb, hz⟩
  · refine .inr fun z hz => ?_
    rcases h (hstrip hz) with h' | h'
    · exact h'.2
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h'
      exact (hor b).resolve_left b.2 ⟨hb, hz⟩

/-- **Strips are matched** by a map, continuous and injective on the core, which carries their
union onto the union of the strips of another filling. -/
theorem exists_equiv_strip {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι' κ' : Type*}
    (F' : Filling Y ι' κ') [Finite ι] [Finite ι'] {h : X → Y} (hc : ContinuousOn h F.core)
    (hi : InjOn h F.core) (himg : h '' (⋃ i, F.strip i) = ⋃ i, F'.strip i) :
    ∃ e : ι ≃ ι', ∀ i, h '' F.strip i = F'.strip (e i) :=
  NormalSurface.exists_equiv_image_eq F.isCompact_strip F.isConnected_strip F'.isCompact_strip
    F'.isConnected_strip
    (fun i j hij => (F.disjoint_handle hij).mono (F.strip_subset_handle i)
        (F.strip_subset_handle j))
    (fun i j hij => (F'.disjoint_handle hij).mono (F'.strip_subset_handle i)
      (F'.strip_subset_handle j))
    (hc.mono (iUnion_subset F.strip_subset_core)) (hi.mono (iUnion_subset F.strip_subset_core)) himg

/-- The core as a union of disjoint closed parts, every strip inside one of them. -/
structure CoreSplit {μ : Type*} (K : μ → Set X) : Prop where
  /-- The parts are closed. -/
  isClosed : ∀ m, IsClosed (K m)
  /-- The parts are disjoint. -/
  disjoint : Pairwise fun m n => Disjoint (K m) (K n)
  /-- The parts make the core. -/
  iUnion_eq : ⋃ m, K m = F.core
  /-- Every strip lies in a part. -/
  exists_strip_subset : ∀ i, ∃ m, F.strip i ⊆ K m

namespace CoreSplit

variable {F} {μ : Type*} {K : μ → Set X} (hK : F.CoreSplit K)
include hK

omit [T2Space X] in
/-- A part lies in the core. -/
theorem subset_core (m : μ) : K m ⊆ F.core := hK.iUnion_eq ▸ subset_iUnion K m

omit [T2Space X] in
/-- A handle meets a part only when its strip lies in that part. -/
theorem strip_subset_of_mem (m : μ) {i : ι} {x : X} (hx : x ∈ K m) (hi : x ∈ F.handle i) :
    F.strip i ⊆ K m := by
  obtain ⟨m', hm'⟩ := hK.exists_strip_subset i
  obtain rfl : m' = m := by
    by_contra hne
    exact disjoint_left.1 (hK.disjoint hne)
      (hm' ((F.handle_inter_core i).subset ⟨hi, hK.subset_core m hx⟩)) hx
  exact hm'

/-- A part of the core with the handles on it. -/
def partBody (_ : F.CoreSplit K) (m : μ) : Set X :=
  K m ∪ ⋃ i : {i // F.strip i ⊆ K m}, F.handle i

/-- A part of the space: a part of the body with the regions whose rims meet it. -/
def partSet (hK : F.CoreSplit K) (m : μ) : Set X :=
  hK.partBody m ∪ ⋃ k : {k // (F.region k ∩ hK.partBody m).Nonempty}, F.region k

omit [T2Space X] in
/-- A part with its handles lies in the body. -/
theorem partBody_subset_body (m : μ) : hK.partBody m ⊆ F.body := by
  rintro x (hx | hx)
  · exact .inl (hK.subset_core m hx)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact .inr (mem_iUnion.2 ⟨i, hi⟩)

omit [T2Space X] in
/-- The parts with their handles cover the body. -/
theorem iUnion_partBody : ⋃ m, hK.partBody m = F.body := by
  refine Subset.antisymm (iUnion_subset hK.partBody_subset_body) ?_
  rintro x (hx | hx)
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hK.iUnion_eq.symm.subset hx)
    exact mem_iUnion.2 ⟨m, .inl hm⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := hK.exists_strip_subset i
    exact mem_iUnion.2 ⟨m, .inr (mem_iUnion.2 ⟨⟨i, hm⟩, hi⟩)⟩

omit [T2Space X] in
/-- The parts with their handles are disjoint. -/
theorem disjoint_partBody :
    Pairwise fun m n => Disjoint (hK.partBody m) (hK.partBody n) := by
  intro m n hmn
  have hne : ∀ i, ¬(F.strip i ⊆ K m ∧ F.strip i ⊆ K n) := fun i h => by
    obtain ⟨z, hz⟩ := (F.isConnected_circle i false).nonempty
    exact disjoint_left.1 (hK.disjoint hmn) (h.1 hz.2) (h.2 hz.2)
  rw [Set.disjoint_left]
  rintro x (hx | hx) (hx' | hx')
  · exact disjoint_left.1 (hK.disjoint hmn) hx hx'
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact hne j ⟨hK.strip_subset_of_mem m hx hj, j.2⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hne i ⟨i.2, hK.strip_subset_of_mem n hx' hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    have hij : (i : ι) = j := by
      by_contra hne'
      exact disjoint_left.1 (F.disjoint_handle hne') hi hj
    exact hne j ⟨hij ▸ i.2, j.2⟩

variable [Finite ι]

/-- A part with its handles is closed. -/
theorem isClosed_partBody (m : μ) : IsClosed (hK.partBody m) :=
  (hK.isClosed m).union (isClosed_iUnion_of_finite fun i => (F.handle_ball i.1).isClosed)

variable [Finite μ]

/-- The rim of a region lies in one part of the body. -/
theorem rim_subset (m : μ) {k : κ} (h : (F.region k ∩ hK.partBody m).Nonempty) :
    F.rim k ⊆ hK.partBody m := by
  obtain ⟨n, hn⟩ := exists_subset_of_isClosed (F.isConnected_rim k) hK.isClosed_partBody
    hK.disjoint_partBody (hK.iUnion_partBody ▸ inter_subset_right)
  obtain ⟨x, hx, hx'⟩ := h
  obtain rfl : n = m := by
    by_contra hne
    exact disjoint_left.1 (hK.disjoint_partBody hne) (hn ⟨hx, hK.partBody_subset_body m hx'⟩) hx'
  exact hn

/-- The parts of the space are disjoint. -/
theorem disjoint_partSet : Pairwise fun m n => Disjoint (hK.partSet m) (hK.partSet n) := by
  intro m n hmn
  have hb := hK.disjoint_partBody hmn
  rw [Set.disjoint_left]
  rintro x (hx | hx) (hx' | hx')
  · exact disjoint_left.1 hb hx hx'
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 hb hx (hK.rim_subset n l.2 ⟨hl, hK.partBody_subset_body m hx⟩)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 hb (hK.rim_subset m k.2 ⟨hk, hK.partBody_subset_body n hx'⟩) hx'
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    have hkl : (k : κ) = l := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_region hne) hk hl
    obtain ⟨z, hz⟩ := (F.isConnected_rim k).nonempty
    exact disjoint_left.1 hb (hK.rim_subset m k.2 hz) (hK.rim_subset n l.2 (hkl ▸ hz))

omit [T2Space X] [Finite ι] [Finite μ] in
/-- **The parts cover the space.** -/
theorem iUnion_partSet : ⋃ m, hK.partSet m = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases F.cover.symm.subset (mem_univ x) with hx | hx
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hK.iUnion_partBody.symm.subset hx)
    exact mem_iUnion.2 ⟨m, .inl hm⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨z, hz⟩ := (F.isConnected_rim k).nonempty
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hK.iUnion_partBody.symm.subset hz.2)
    exact mem_iUnion.2 ⟨m, .inr (mem_iUnion.2 ⟨⟨k, z, hz.1, hm⟩, hk⟩)⟩

variable [Finite κ]

omit [Finite μ] in
/-- A part of the space is closed. -/
theorem isClosed_partSet (m : μ) : IsClosed (hK.partSet m) :=
  (hK.isClosed_partBody m).union (isClosed_iUnion_of_finite fun k => F.isClosed_region k.1)

/-- **The parts are open and closed.** -/
theorem isClopen_partSet (m : μ) : IsClopen (hK.partSet m) := by
  refine ⟨hK.isClosed_partSet m, ?_⟩
  have h : hK.partSet m = (⋃ n : {n // n ≠ m}, hK.partSet n)ᶜ := by
    refine Subset.antisymm (fun x hx hx' => ?_) fun x hx => ?_
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hK.disjoint_partSet n.2) hn hx
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hK.iUnion_partSet.symm.subset (mem_univ x))
      by_cases hnm : n = m
      · exact hnm ▸ hn
      · exact absurd (mem_iUnion.2 ⟨⟨n, hnm⟩, hn⟩) hx
  rw [h]
  exact (isClosed_iUnion_of_finite fun n : {n // n ≠ m} => hK.isClosed_partSet n.1).isOpen_compl

/-- **All components of the space are spheres exactly when this holds in every part.** -/
theorem isSphereUnion_iff : IsSphereUnion X ↔ ∀ m, IsSphereUnion (hK.partSet m) :=
  isSphereUnion_iff_of_isClopen_cover hK.isClopen_partSet hK.iUnion_partSet

/-- **The parts inherit potentials.** -/
theorem hasPotentials_partSet (m : μ) {G : Type*} [Group G] (h : HasPotentials G X) :
    HasPotentials G (hK.partSet m) :=
  h.of_clopen (hK.isClopen_partSet m).isOpen.isOpenEmbedding_subtypeVal
    (by rw [Subtype.range_coe]; exact hK.isClosed_partSet m)

omit [T2Space X] [Finite ι] [Finite μ] [Finite κ] in
/-- A part of the core lies in its part of the space. -/
theorem subset_partSet (m : μ) : K m ⊆ hK.partSet m := subset_union_left.trans subset_union_left

omit [T2Space X] [Finite ι] [Finite μ] [Finite κ] in
/-- A handle on a part lies in its part of the space. -/
theorem handle_subset (m : μ) (i : {i // F.strip i ⊆ K m}) : F.handle i ⊆ hK.partSet m :=
    fun _ hx =>
  .inl (.inr (mem_iUnion.2 ⟨i, hx⟩))

omit [T2Space X] [Finite ι] [Finite μ] [Finite κ] in
/-- A region at a part lies in its part of the space. -/
theorem region_subset (m : μ) (k : {k // (F.region k ∩ hK.partBody m).Nonempty}) :
    F.region k ⊆ hK.partSet m := fun _ hx => .inr (mem_iUnion.2 ⟨k, hx⟩)

omit [Finite κ] in
/-- The body of a part, in the part. -/
theorem preimage_rim (m : μ) (k : {k // (F.region k ∩ hK.partBody m).Nonempty}) :
    ((↑) ⁻¹' F.rim k : Set (hK.partSet m)) = (↑) ⁻¹' (F.region k ∩ hK.partBody m) := by
  ext x
  exact ⟨fun h => ⟨h.1, hK.rim_subset m k.2 h⟩, fun h => ⟨h.1, hK.partBody_subset_body m h.2⟩⟩

/-- The filling of a part. -/
def piece (m : μ) : Filling (hK.partSet m) {i // F.strip i ⊆ K m}
    {k // (F.region k ∩ hK.partBody m).Nonempty} where
  core := (↑) ⁻¹' K m
  strip i := (↑) ⁻¹' F.strip i
  handle i := (↑) ⁻¹' F.handle i
  endDisc i b := (↑) ⁻¹' F.endDisc i b
  region k := (↑) ⁻¹' F.region k
  isCompact_core := IsEmbedding.subtypeVal.isCompact_iff.2 <| by
    rw [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 (hK.subset_partSet m)]
    exact F.isCompact_core.of_isClosed_subset (hK.isClosed m) (hK.subset_core m)
  handle_ball i := isBallPair_preimage_val (F.handle_ball i) (hK.handle_subset m i)
  handle_inter_core i := by
    ext x
    exact ⟨fun h => (F.handle_inter_core i).subset ⟨h.1, hK.subset_core m h.2⟩,
      fun h => ⟨F.strip_subset_handle i h, i.2 h⟩⟩
  disjoint_handle i j hij :=
    (F.disjoint_handle fun h => hij (Subtype.ext h)).preimage Subtype.val
  endDisc_subset i b := preimage_mono (F.endDisc_subset i b)
  endDisc_disc i b := isBallPair_preimage_val (F.endDisc_disc i b)
    ((F.endDisc_subset i b).trans (hK.handle_subset m i))
  disjoint_endDisc i := (F.disjoint_endDisc i).preimage Subtype.val
  handle_inter_region i k _ hx := F.handle_inter_region i k hx
  endDisc_subset_region i b x hx := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (F.endDisc_subset_region i b hx)
    exact mem_iUnion.2 ⟨⟨k, x, hk, .inr (mem_iUnion.2 ⟨i, F.endDisc_subset i b hx⟩)⟩, hk⟩
  isClosed_region k := (F.isClosed_region k).preimage continuous_subtype_val
  disjoint_region k l hkl :=
    (F.disjoint_region fun h => hkl (Subtype.ext h)).preimage Subtype.val
  isConnected_rim k := by
    have h : IsConnected ((↑) ⁻¹' F.rim k : Set (hK.partSet m)) :=
      (F.isConnected_rim k).preimage_of_isOpenMap Subtype.val_injective
        (hK.isClopen_partSet m).isOpen.isOpenMap_subtype_val
        (by rw [Subtype.range_coe]; exact inter_subset_left.trans (hK.region_subset m k))
    rw [hK.preimage_rim, preimage_inter] at h
    unfold partBody at h
    rwa [preimage_union, preimage_iUnion] at h
  cover := by
    refine eq_univ_of_forall fun x => ?_
    rcases x.2 with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (by simpa using h))
    · exact .inr (by simpa using h)

/-- The horizontal part of a piece is that of the filling. -/
theorem horizontal_piece (m : μ) :
    (hK.piece m).horizontal = (↑) ⁻¹' (K m ∩ F.horizontal) := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    exact ⟨hx, hK.subset_core m hx, mem_iUnion.2 ⟨k, hk⟩⟩
  · rintro ⟨hx, -, hr⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    exact ⟨hx, mem_iUnion.2 ⟨⟨k, x, hk, .inl hx⟩, hk⟩⟩

/-- A region which is a ball stays one in its piece. -/
theorem isBallPair_piece_region (m : μ) {E : Type*} [NormedAddCommGroup E]
    (k : {k // (F.region k ∩ hK.partBody m).Nonempty})
    (h : BallCut.IsBallPair E (F.region k) (F.rim k)) :
    BallCut.IsBallPair E ((hK.piece m).region k) ((hK.piece m).rim k) := by
  have h' := isBallPair_preimage_val h (hK.region_subset m k)
  rw [hK.preimage_rim, preimage_inter] at h'
  unfold partBody at h'
  rwa [preimage_union, preimage_iUnion] at h'

end CoreSplit

end Filling

end NormalSurfaces
