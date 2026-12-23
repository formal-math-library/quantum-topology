/-
The region between a domain and a regular neighbourhood around it.
-/
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Components
import Canon.Lemmas.Surface.RetractCircleMaps

/-!
# The pieces between a domain and a regular neighbourhood

Let `N` be a domain of a closed surface that retracts by deformation onto a connected set, and let
`D` be a collared domain between the two.  Beyond each band of `D` lies one component of the region
between `D` and `N`.  It is a disc, or an annulus that leads to a circle of `N`.

## Main definition

* `Surface.IsRegionPieces`: the pieces of the region.

## Main result

* `Surface.exists_isRegionPieces`: they exist.
-/

open Set Function Topology HomologyTheories

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] {g n : ℕ} {K N D : Set S} {κ : Type}
  {β : κ → Circle × ℝ → S}

/-- The closed sets `P i` are the pieces of the region between the collared domain `D` and the
larger domain `N`, which is bounded by the circles `b k`: beyond each band of `D` lies one of them,
a disc or an annulus that leads to one of the circles of `N`. -/
structure IsRegionPieces (N D : Set S) (β : κ → Circle × ℝ → S) (b : Fin n → Circle → S)
    (P : κ → Set S) : Prop where
  isClosed : ∀ i, IsClosed (P i)
  disjoint : Pairwise fun i j => Disjoint (P i) (P j)
  eq_union : N = D ∪ ⋃ i, P i
  inter_eq : ∀ i, P i ∩ D = range fun z => β i (z, 0)
  isOfType : ∀ i, (IsOfType (P i) 0 1 0 ∧ frontier (P i) = range fun z => β i (z, 0)) ∨
    ∃ k, IsOfType (P i) 0 2 0 ∧ frontier (P i) = (range fun z => β i (z, 0)) ∪ range (b k)

namespace IsRegionPieces

variable {b : Fin n → Circle → S} {P : κ → Set S}

/-- The pieces lie in the larger domain. -/
theorem subset (hP : IsRegionPieces N D β b P) (i : κ) : P i ⊆ N := fun _ hx =>
  hP.eq_union.superset (.inr (mem_iUnion.2 ⟨i, hx⟩))

/-- A piece contains the circle of its band. -/
theorem circle_mem (hP : IsRegionPieces N D β b P) (i : κ) (z : Circle) : β i (z, 0) ∈ P i :=
  ((hP.inter_eq i).superset ⟨z, rfl⟩).1

/-- A point lies in one piece at most. -/
theorem eq_of_mem (hP : IsRegionPieces N D β b P) {i j : κ} {x : S} (hi : x ∈ P i) (hj : x ∈ P j) :
    i = j := by
  by_contra h
  exact disjoint_left.1 (hP.disjoint h) hi hj

/-- The circle of a band is inside the domain together with the piece beyond the band. -/
theorem mem_interior (hP : IsRegionPieces N D β b P) [Finite κ] (hD : IsCollaredDomain D β)
    (hDN : D ⊆ interior N) (i : κ) (z : Circle) : β i (z, 0) ∈ interior (D ∪ P i) := by
  refine interior_maximal (t := interior N ∩ (⋃ j : {j // j ≠ i}, P j)ᶜ) (fun x hx => ?_)
    (isOpen_interior.inter (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
      hP.isClosed j).isOpen_compl) ⟨hDN ((hD.mem_iff i z 0).2 le_rfl), fun h => ?_⟩
  · rcases hP.eq_union.subset (interior_subset hx.1) with h | h
    · exact .inl h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hji : j = i
      · exact .inr (hji ▸ hj)
      · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hx.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact j.2 (hP.eq_of_mem hj (hP.circle_mem i z))

end IsRegionPieces

/-- **The region between a connected set and a regular neighbourhood.** -/
theorem exists_isRegionPieces (hS : IsOfType S g 0 0) [Finite κ] (hK : IsConnected K)
    (hret : Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N)) (hN : IsClosed N)
    (hreg : closure (interior N) = N) {b : Fin n → Circle → S} (hb : ∀ k, IsEmbedding (b k))
    (hbd : Pairwise fun k l => Disjoint (range (b k)) (range (b l)))
    (hfr : frontier N = ⋃ k, range (b k)) (hD : IsCollaredDomain D β) (hKD : K ⊆ D)
    (hDN : D ⊆ interior N) : ∃ P : κ → Set S, IsRegionPieces N D β b P := by
  have := hS.t2Space
  have := hS.compactSpace
  have hDc : IsClosed D := hD.isCompact.isClosed
  have hKN : K ⊆ N := hKD.trans (hDN.trans interior_subset)
  have hNc := isPreconnected_of_isDeformationRetract hret hK.isPreconnected hKN
  obtain ⟨hregW, hfrW⟩ := frontier_region hD hDc hN hreg hDN
  set W := N \ interior D with hWdef
  have hW : IsClosed W := hN.sdiff isOpen_interior
  -- the circles
  let c : κ → Circle → S := fun i z => β i (z, 0)
  have hc : ∀ i, IsEmbedding (c i) := fun i =>
    (hD.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hcD : ∀ i z, c i z ∈ D := fun i z => (hD.mem_iff i z 0).2 le_rfl
  have hcfr : ∀ i z, c i z ∈ frontier W := fun i z => by
    rw [hfrW]
    exact .inl (mem_iUnion.2 ⟨i, z, rfl⟩)
  have hcW : ∀ i z, c i z ∈ W := fun i z => hW.frontier_subset (hcfr i z)
  have hcβ : ∀ i, range (c i) ⊆ range (β i) := fun i => range_comp_subset_range _ (β i)
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij =>
    (hD.pairwise_disjoint hij).mono (hcβ i) (hcβ j)
  have hbD : ∀ k z, b k z ∉ D := fun k z h =>
    (hfr.symm.subset (mem_iUnion.2 ⟨k, z, rfl⟩)).2 (hDN h)
  let γ : κ ⊕ Fin n → Circle → S := Sum.elim c b
  have hγ : ∀ j, IsEmbedding (γ j) := Sum.rec hc hb
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
    have h1 : ∀ i k, Disjoint (range (c i)) (range (b k)) := fun i k => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hbD k w (hw ▸ hcD i z))
    rintro (i | i) (j | j) hij
    · exact hcd fun h => hij (congrArg _ h)
    · exact h1 i j
    · exact (h1 j i).symm
    · exact hbd fun h => hij (congrArg _ h)
  have hfrγ : frontier W = ⋃ j, range (γ j) := by
    rw [hfrW, hfr, iUnion_sum]
    rfl
  -- the pieces
  let P : κ → Set S := fun i => connectedComponentIn W (c i 1)
  have hcP : ∀ i z, c i z ∈ P i := fun i z =>
    (isPreconnected_range (hc i).continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 (hcW i)) (mem_range_self z)
  have hPW : ∀ i, P i ⊆ W := fun i => connectedComponentIn_subset W _
  choose hPc hWP hfrP h hh using fun i => exists_isOfType_component hS hW hregW hγ hγd hfrγ
    (hcW i 1)
  -- the two closed parts of the neighbourhood
  have hcover : ∀ i, ∀ x ∈ N, x ∈ P i ∨ x ∈ D ∪ (W \ P i) := fun i x hx => by
    by_cases hxP : x ∈ P i
    · exact .inl hxP
    · by_cases hxD : x ∈ interior D
      · exact .inr (.inl (interior_subset hxD))
      · exact .inr (.inr ⟨⟨hx, hxD⟩, hxP⟩)
  have hv : Continuous ((↑) : N → S) := continuous_subtype_val
  have hMc : IsPreconnected (Subtype.val ⁻¹' D : Set N) :=
    hD.isConnected.isPreconnected.preimage_of_isClosedMap Subtype.val_injective
      hN.isClosedEmbedding_subtypeVal.isClosedMap
      (by rw [Subtype.range_coe]; exact hDN.trans interior_subset)
  have hinter : ∀ i, (Subtype.val ⁻¹' P i ∩ Subtype.val ⁻¹' (D ∪ (W \ P i)) : Set N) ⊆
      Subtype.val ⁻¹' D := fun i x hx => hx.2.elim id fun h => absurd hx.1 h.2
  -- the interface is one circle
  have hPD : ∀ i, P i ∩ D = range (c i) := fun i => by
    have : NormalSpace N := by
      have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
      infer_instance
    have h1 := isPreconnected_inter_of_isDeformationRetract hret hMc
      (preimage_mono hKD) (Q := Subtype.val ⁻¹' (D ∪ (W \ P i))) (preimage_mono subset_union_left)
      ((hPc i).preimage hv)
      ((hDc.union (hWP i)).preimage hv) (eq_univ_of_forall fun x => hcover i x x.2) (hinter i)
      (isPreconnected_connectedComponentIn.preimage_of_isClosedMap Subtype.val_injective
        hN.isClosedEmbedding_subtypeVal.isClosedMap
        (by rw [Subtype.range_coe]; exact (hPW i).trans sdiff_subset))
    have h2 : IsPreconnected (P i ∩ D) := by
      convert! h1.image _ hv.continuousOn using 1
      ext x
      constructor
      · exact fun hx => ⟨⟨x, (hPW i hx.1).1⟩, ⟨hx.1, .inl hx.2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.1, hinter i hy⟩
    have h3 : P i ∩ D ⊆ ⋃ j, range (c j) := fun x hx => by
      have : x ∈ frontier D := by
        rw [hDc.frontier_eq]
        exact ⟨hx.2, (hPW i hx.1).2⟩
      rw [hD.frontier_eq] at this
      obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 this
      obtain rfl : t = 0 := ht
      exact mem_iUnion.2 ⟨j, z, rfl⟩
    refine Subset.antisymm ?_ (range_subset_iff.2 fun z => ⟨hcP i z, hcD i z⟩)
    have h4 := isPreconnected_closed_iff.1 h2 (range (c i)) (⋃ j : {j // j ≠ i}, range (c j))
      (isCompact_range (hc i).continuous).isClosed
      (isClosed_iUnion_of_finite fun j => (isCompact_range (hc j).continuous).isClosed)
      (fun x hx => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 hx)
        by_cases hji : j = i
        · exact .inl (hji ▸ hj)
        · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)) ⟨c i 1, ⟨hcP i 1, hcD i 1⟩, mem_range_self 1⟩
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 hx)
    by_cases hji : j = i
    · exact hji ▸ hj
    · obtain ⟨y, -, hy1, hy2⟩ := h4 ⟨x, hx, mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩⟩
      obtain ⟨⟨l, hl⟩, hy3⟩ := mem_iUnion.1 hy2
      exact (disjoint_left.1 (hcd hl) hy3 hy1).elim
  have hPd : Pairwise fun i j => Disjoint (P i) (P j) := fun i j hij => disjoint_left.2
    fun x hx hx' => by
      have h1 : P i = P j := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
      have h2 : c j 1 ∈ range (c i) := (hPD i).subset ⟨h1 ▸ hcP j 1, hcD j 1⟩
      exact disjoint_left.1 (hcd hij) h2 (mem_range_self 1)
  refine ⟨P, hPc, hPd, ?_, hPD, fun i => ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset (hDN.trans interior_subset)
      (iUnion_subset fun i => (hPW i).trans sdiff_subset))
    by_cases hxD : x ∈ D
    · exact .inl hxD
    have hxW : x ∈ W := ⟨hx, fun h => hxD (interior_subset h)⟩
    obtain ⟨h1, h2, -⟩ := exists_isOfType_component hS hW hregW hγ hγd hfrγ hxW
    obtain ⟨p, hp⟩ := hK.nonempty
    obtain ⟨y, -, hyC, hy⟩ := isPreconnected_closed_iff.1 hNc _ _ h1 (hDc.union h2) (fun y hy => by
      by_cases hyC : y ∈ connectedComponentIn W x
      · exact .inl hyC
      · by_cases hyD : y ∈ interior D
        · exact .inr (.inl (interior_subset hyD))
        · exact .inr (.inr ⟨⟨hy, hyD⟩, hyC⟩)) ⟨x, hx, mem_connectedComponentIn hxW⟩
      ⟨p, hKN hp, .inl (hKD hp)⟩
    have hyD : y ∈ D := hy.elim id fun h => absurd hyC h.2
    have hyf : y ∈ frontier D := by
      rw [hDc.frontier_eq]
      exact ⟨hyD, (connectedComponentIn_subset W x hyC).2⟩
    rw [hD.frontier_eq] at hyf
    obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hyf
    obtain rfl : t = 0 := ht
    have h3 : P j = connectedComponentIn W x :=
      (connectedComponentIn_eq (hcP j z)).trans (connectedComponentIn_eq hyC).symm
    exact .inr (mem_iUnion.2 ⟨j, h3 ▸ mem_connectedComponentIn hxW⟩)
  · have hcf : ∀ z, c i z ∈ frontier (P i) := fun z => by
      rw [hfrP i]
      exact mem_iUnion.2 ⟨⟨.inl i, range_subset_iff.2 (hcP i)⟩, z, rfl⟩
    have hnp : ∀ z, ¬ IsPlanarAt (⟨c i z, hcP i z⟩ : P i) := fun z => by
      obtain ⟨w, hw, hwz⟩ := (image_not_isPlanarAt_eq_frontier (hPc i) fun x _ =>
        FurtherProofs.InstantonKnot.isPlanarAt_of_isOfType hS x).symm.subset (hcf z)
      rwa [← show w = ⟨c i z, hcP i z⟩ from Subtype.ext hwz]
    obtain ⟨h0, h2⟩ := (hh i).eq_zero_and_le_two
      (c := ⟨fun z => ⟨c i z, hcP i z⟩, (hc i).continuous.subtype_mk _⟩)
      (fun z w hzw => (hc i).injective (congrArg Subtype.val hzw)) hnp fun u hu => by
        let p : C((Subtype.val ⁻¹' P i : Set N), P i) := ⟨fun x => ⟨x, x.2⟩, by fun_prop⟩
        obtain ⟨θ, hθ, -⟩ := exists_log_of_isDeformationRetract hret hMc
          (preimage_mono hKD) (Q := Subtype.val ⁻¹' (D ∪ (W \ P i)))
          (preimage_mono subset_union_left) ((hPc i).preimage hv) ((hDc.union (hWP i)).preimage hv)
          (eq_univ_of_forall fun x => hcover i x x.2) (hinter i) (u.comp p) fun x hx => by
            obtain ⟨z, hz⟩ := (hPD i).subset ⟨x.2, hinter i ⟨x.2, hx⟩⟩
            exact (congrArg u (Subtype.ext hz.symm)).trans (hu z)
        exact ⟨⟨fun x => θ ⟨⟨x, (hPW i x.2).1⟩, x.2⟩, by fun_prop⟩, fun x =>
          hθ ⟨⟨x, (hPW i x.2).1⟩, x.2⟩⟩
    have hcard : Nat.card {j // range (γ j) ⊆ P i} = {j | range (γ j) ⊆ P i}.ncard := rfl
    have hfr' : frontier (P i) = ⋃ j ∈ {j | range (γ j) ⊆ P i}, range (γ j) := by
      rw [hfrP i, biUnion_eq_iUnion]
      rfl
    have hi : Sum.inl i ∈ {j | range (γ j) ⊆ P i} := range_subset_iff.2 (hcP i)
    have hinl : ∀ j, Sum.inl j ∈ {j | range (γ j) ⊆ P i} → j = i := fun j hj => by
      by_contra hji
      exact disjoint_left.1 (hcd hji) (mem_range_self 1)
        ((hPD i).subset ⟨hj (mem_range_self 1), hcD j 1⟩)
    have hty := hh i
    rw [h0, hcard] at hty
    rw [hcard] at h2
    by_cases hk : ∃ k, range (b k) ⊆ P i
    · obtain ⟨k, hk⟩ := hk
      have hJ : ({.inl i, .inr k} : Set (κ ⊕ Fin n)) = {j | range (γ j) ⊆ P i} :=
        eq_of_subset_of_ncard_le (insert_subset hi (singleton_subset_iff.2 hk))
          (by rwa [ncard_pair (by simp)]) (toFinite _)
      rw [← hJ, ncard_pair (by simp)] at hty
      refine .inr ⟨k, hty, ?_⟩
      rw [hfr', ← hJ, biUnion_pair]
      rfl
    · have hJ : {j | range (γ j) ⊆ P i} = {.inl i} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.2 hi)
        rintro (j | k) hj
        · rw [hinl j hj]
          rfl
        · exact absurd ⟨k, hj⟩ hk
      rw [hJ, ncard_singleton] at hty
      refine .inl ⟨hty, ?_⟩
      rw [hfr', hJ, biUnion_singleton]
      rfl

end Surface
