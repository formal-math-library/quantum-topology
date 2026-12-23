/-
Cutting simply connected regions along a two-sided closed set.
-/
import Canon.Lemmas.Covering.Separation

/-!
# Cutting along a line

A closed set `L` of a simply connected space, two-sided in a path connected open set `N` whose
two sides are simply connected, cuts the space into two simply connected pieces. So an open set
whose components are simply connected keeps this property when such a set is taken out.

## Main results

* `StatementNotions.OpenModuli.exists_sides`
* `StatementNotions.OpenModuli.isSimplyConnected_component_diff`
-/

open Set Topology

namespace StatementNotions.OpenModuli

variable {X : Type*} [TopologicalSpace X]

/-- Of two disjoint open sets that cover a simply connected space with an open set `N`, one that
meets `N` in a simply connected set is simply connected. -/
theorem isSimplyConnected_of_cover [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {A B N : Set X} (hA : IsOpen A) (hB : IsOpen B) (hN : IsOpen N) (hAB : Disjoint A B)
    (hcov : A ∪ (N ∪ B) = univ) (h : IsSimplyConnected (A ∩ N)) : IsSimplyConnected A := by
  obtain ⟨p, hpA, hpN⟩ := h.nonempty
  have hAc : A ⊆ connectedComponentIn A p := fun y hy => by
    obtain ⟨z, hzD, hzN⟩ : (connectedComponentIn A y ∩ N).Nonempty := by
      by_contra hno
      have hdis := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hno)
      have hclosed : IsClosed (connectedComponentIn A y) := by
        refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
        rcases hcov.ge (mem_univ z) with hzA | hzN | hzB
        · refine Filter.mem_of_superset (hA.connectedComponentIn.mem_nhds
            (mem_connectedComponentIn hzA)) fun w hw hwD => hz ?_
          rw [connectedComponentIn_eq hwD, ← connectedComponentIn_eq hw]
          exact mem_connectedComponentIn hzA
        · exact Filter.mem_of_superset (hN.mem_nhds hzN) hdis.symm.subset_compl_right
        · exact Filter.mem_of_superset (hB.mem_nhds hzB) fun w hw hwD =>
            disjoint_left.1 hAB (connectedComponentIn_subset _ _ hwD) hw
      have := IsClopen.eq_univ ⟨hclosed, hA.connectedComponentIn⟩ ⟨y, mem_connectedComponentIn hy⟩
      exact hno ⟨p, this ▸ mem_univ p, hpN⟩
    have := h.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn
      ⟨connectedComponentIn_subset _ _ hzD, hzN⟩ inter_subset_left ⟨hpA, hpN⟩
    rw [← connectedComponentIn_eq hzD] at this
    exact connectedComponentIn_eq this ▸ mem_connectedComponentIn hy
  have hAp : IsPathConnected A := by
    rw [← hA.isConnected_iff_isPathConnected, hAc.antisymm (connectedComponentIn_subset _ _)]
    exact isConnected_connectedComponentIn_iff.2 hpA
  refine Separation.simplyConnectedSpace_of_union hA (hN.union hB) hcov hAp fun x γ hγ => ?_
  have hγN : ∀ t, (γ t : X) ∈ A ∩ N := fun t =>
    ⟨(γ t).2, (hγ t).resolve_right (disjoint_left.1 hAB (γ t).2)⟩
  have hx : (x : X) ∈ A ∩ N := γ.source ▸ hγN 0
  have := h.simplyConnectedSpace
  let δ : Path (⟨x, hx⟩ : ↥(A ∩ N)) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨γ t, hγN t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
    ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

/-- A two-sided closed set with simply connected sides cuts a simply connected space into two
simply connected pieces. -/
theorem exists_sides [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {L N : Set X}
    (hL : IsClosed L) (hN : IsOpen N) (hLN : L ⊆ N) (hNc : IsPathConnected N) {c : X → ℝ}
    (hc : ContinuousOn c N) (hcL : ∀ x ∈ N, c x = 0 ↔ x ∈ L)
    (hpos : IsSimplyConnected (N ∩ {x | 0 < c x})) (hneg : IsSimplyConnected (N ∩ {x | c x < 0})) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ IsSimplyConnected A ∧ IsSimplyConnected B ∧
      Disjoint A B ∧ A ∪ B = Lᶜ ∧ N ∩ {x | 0 < c x} ⊆ A ∧ N ∩ {x | c x < 0} ⊆ B := by
  obtain ⟨f, hf, hf1, hf2⟩ := Separation.exists_side_function hL hN hLN hNc hc hcL
  have ho : ∀ u, IsOpen {x | x ∉ L ∧ f x = u} := fun u => isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hf x hx.1, hL.isOpen_compl.mem_nhds hx.1] with y hy hyL
    exact ⟨hyL, hy.trans hx.2⟩
  have hd : Disjoint {x | x ∉ L ∧ f x = 1} {x | x ∉ L ∧ f x = -1} :=
    disjoint_left.2 fun x h1 h2 => absurd (h1.2.symm.trans h2.2) (by decide)
  have hcov : {x | x ∉ L ∧ f x = 1} ∪ {x | x ∉ L ∧ f x = -1} = Lᶜ := by
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun h => (Int.units_eq_one_or (f x)).imp
      (And.intro h) (And.intro h)⟩
  have hp : N ∩ {x | 0 < c x} = {x | x ∉ L ∧ f x = 1} ∩ N := by
    ext x
    refine ⟨fun h => ⟨⟨fun hx => h.2.ne' ((hcL x h.1).2 hx), hf1 x h.1 h.2⟩, h.1⟩, fun h =>
      ⟨h.2, show 0 < c x from not_le.1 fun hle => ?_⟩⟩
    have := hf2 x h.2 (hle.lt_of_ne fun h0 => h.1.1 ((hcL x h.2).1 h0))
    exact absurd (this.symm.trans h.1.2) (by decide)
  have hn : N ∩ {x | c x < 0} = {x | x ∉ L ∧ f x = -1} ∩ N := by
    ext x
    refine ⟨fun h => ⟨⟨fun hx => h.2.ne ((hcL x h.1).2 hx), hf2 x h.1 h.2⟩, h.1⟩, fun h =>
      ⟨h.2, show c x < 0 from not_le.1 fun hle => ?_⟩⟩
    have := hf1 x h.2 (hle.lt_of_ne' fun h0 => h.1.1 ((hcL x h.2).1 h0))
    exact absurd (this.symm.trans h.1.2) (by decide)
  have huniv : ∀ x, x ∈ {x | x ∉ L ∧ f x = 1} ∪ {x | x ∉ L ∧ f x = -1} ∪ N := fun x => by
    rw [hcov]
    exact (em (x ∈ L)).symm.imp_right (@hLN x)
  refine ⟨_, _, ho 1, ho (-1), isSimplyConnected_of_cover (ho 1) (ho (-1)) hN hd ?_ (hp ▸ hpos),
    isSimplyConnected_of_cover (ho (-1)) (ho 1) hN hd.symm ?_ (hn ▸ hneg), hd, hcov,
    hp.trans_subset inter_subset_left, hn.trans_subset inter_subset_left⟩
  · exact eq_univ_of_forall fun x => (huniv x).elim (fun h => h.imp_right .inr) (.inr ∘ .inl)
  · exact eq_univ_of_forall fun x => (huniv x).elim (fun h => h.symm.imp_right .inr) (.inr ∘ .inl)

theorem connectedComponentIn_eq_of_isOpen {V A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hV : A ∪ B = V) (hAc : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn V x = A :=
  Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hAB
      ((connectedComponentIn_subset _ _).trans hV.ge)
      ⟨x, mem_connectedComponentIn (hV.le (.inl hx)), hx⟩)
    (hAc.subset_connectedComponentIn hx (subset_union_left.trans hV.le))

theorem connectedComponentIn_subset_sdiff {U : Set X} {x y : X}
    (hy : y ∈ U \ connectedComponentIn U x) :
    connectedComponentIn U y ⊆ U \ connectedComponentIn U x := fun z hz =>
  ⟨connectedComponentIn_subset _ _ hz, fun hzx => hy.2 <| by
    rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1⟩

theorem isOpen_sdiff_connectedComponentIn [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U)
    (x : X) : IsOpen (U \ connectedComponentIn U x) :=
  isOpen_iff_mem_nhds.2 fun _ hy => Filter.mem_of_superset
    (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1))
    (connectedComponentIn_subset_sdiff hy)

/-- If the components of an open set are simply connected, so are those of its complement of a
two-sided closed set with simply connected sides; and the two sides lie in different ones. -/
theorem isSimplyConnected_component_diff [LocallyPathConnectedSpace X] {U L N : Set X}
    (hU : IsOpen U) (hsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x))
    (hL : IsClosed L) (hN : IsOpen N) (hLN : L ⊆ N) (hNU : N ⊆ U) (hNc : IsPathConnected N)
    {c : X → ℝ} (hc : ContinuousOn c N) (hcL : ∀ x ∈ N, c x = 0 ↔ x ∈ L)
    (hpos : IsSimplyConnected (N ∩ {x | 0 < c x})) (hneg : IsSimplyConnected (N ∩ {x | c x < 0})) :
    (∀ x ∈ U \ L, IsSimplyConnected (connectedComponentIn (U \ L) x)) ∧
      ∀ x ∈ N ∩ {x | 0 < c x}, ∀ y ∈ N ∩ {x | c x < 0},
        connectedComponentIn (U \ L) x ≠ connectedComponentIn (U \ L) y := by
  obtain ⟨p, hp⟩ := hNc.nonempty
  set R := connectedComponentIn U p
  have hR : IsOpen R := hU.connectedComponentIn
  have hNR : N ⊆ R := hNc.isConnected.isPreconnected.subset_connectedComponentIn hp hNU
  have := (hsc p (hNU hp)).simplyConnectedSpace
  have : LocallyPathConnectedSpace R := hR.locallyPathConnectedSpace
  have hv : IsOpenEmbedding (Subtype.val : R → X) := hR.isOpenEmbedding_subtypeVal
  have himg : ∀ T ⊆ R, Subtype.val '' (Subtype.val ⁻¹' T : Set R) = T := fun T hT => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hT]
  have hpre : ∀ T ⊆ R, IsSimplyConnected T → IsSimplyConnected (Subtype.val ⁻¹' T : Set R) :=
    fun T hT h => hv.isEmbedding.isSimplyConnected_image.1 ((himg T hT).symm ▸ h)
  obtain ⟨A, B, hA, hB, hAs, hBs, hAB, hABL, hpA, hnB⟩ := exists_sides (hL.preimage hv.continuous)
    (hN.preimage hv.continuous) (preimage_mono hLN)
    (hv.isInducing.isPathConnected_iff.2 ((himg N hNR).symm ▸ hNc))
    (hc.comp hv.continuous.continuousOn fun x hx => hx) (fun x hx => hcL x hx)
    (hpre _ (inter_subset_left.trans hNR) hpos) (hpre _ (inter_subset_left.trans hNR) hneg)
  have hout : ∀ y ∈ U \ R, connectedComponentIn U y ⊆ U \ R := fun y =>
    connectedComponentIn_subset_sdiff
  have hW : IsOpen (U \ R) := isOpen_sdiff_connectedComponentIn hU p
  have hAB' : Disjoint (Subtype.val '' A : Set X) (Subtype.val '' B) :=
    (disjoint_image_iff hv.injective).2 hAB
  have hWR : ∀ T : Set R, Disjoint (Subtype.val '' T : Set X) (U \ R) := fun T =>
    disjoint_left.2 fun _ ⟨y, _, hy⟩ hW => hW.2 (hy ▸ y.2)
  have hcov : Subtype.val '' A ∪ (Subtype.val '' B ∪ U \ R) = U \ L := by
    rw [← union_assoc, ← image_union, hABL]
    ext x
    constructor
    · rintro (⟨y, hy, rfl⟩ | hx)
      · exact ⟨connectedComponentIn_subset _ _ y.2, hy⟩
      · exact ⟨hx.1, fun hL => hx.2 (hNR (hLN hL))⟩
    · exact fun hx => (em (x ∈ R)).imp (fun h => ⟨⟨x, h⟩, hx.2, rfl⟩) fun h => ⟨hx.1, h⟩
  have hcA : ∀ x ∈ (Subtype.val '' A : Set X), connectedComponentIn (U \ L) x = Subtype.val '' A :=
    fun x hx => connectedComponentIn_eq_of_isOpen (hv.isOpenMap A hA) ((hv.isOpenMap B hB).union hW)
      (disjoint_union_right.2 ⟨hAB', hWR A⟩) hcov
      (hv.isEmbedding.isSimplyConnected_image.2 hAs).isPathConnected.isConnected.isPreconnected hx
  have hcB : ∀ x ∈ (Subtype.val '' B : Set X), connectedComponentIn (U \ L) x = Subtype.val '' B :=
    fun x hx => connectedComponentIn_eq_of_isOpen (hv.isOpenMap B hB) ((hv.isOpenMap A hA).union hW)
      (disjoint_union_right.2 ⟨hAB'.symm, hWR B⟩) (by rw [← hcov, union_left_comm])
      (hv.isEmbedding.isSimplyConnected_image.2 hBs).isPathConnected.isConnected.isPreconnected hx
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rcases hcov.ge hx with h | h | h
    · exact hcA x h ▸ hv.isEmbedding.isSimplyConnected_image.2 hAs
    · exact hcB x h ▸ hv.isEmbedding.isSimplyConnected_image.2 hBs
    · rw [← (connectedComponentIn_mono x sdiff_subset).antisymm' <|
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) fun z hz => ?_]
      · exact hsc x hx.1
      · exact ⟨(hout x h hz).1, fun hL => (hout x h hz).2 (hNR (hLN hL))⟩
  · have hx' : x ∈ (Subtype.val '' A : Set X) := ⟨⟨x, hNR hx.1⟩, hpA hx, rfl⟩
    have hy' : y ∈ (Subtype.val '' B : Set X) := ⟨⟨y, hNR hy.1⟩, hnB hy, rfl⟩
    rw [hcA x hx', hcB y hy']
    exact fun h => disjoint_left.1 hAB' hx' (h ▸ hx')

end StatementNotions.OpenModuli
