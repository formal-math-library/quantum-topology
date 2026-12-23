/-
The two sides of a pair of curves that separates a surface.
-/
import Canon.Lemmas.Surface.ComplementSides
import Canon.Lemmas.Topology.FinitePieces

/-!
# The sides of a pair of curves

When two disjoint simple closed curves separate a surface together and not alone, their complement
consists of two connected open sets, and both curves lie in the closure of each.  Filling a hole of
a surface does not change which sets off the hole separate it.

## Main results

* `Surface.exists_sides_of_pair`: the two sides.
* `Surface.isPreconnected_compl_image_iff`: complements and a filled hole.
-/

open Set Topology Function Metric

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A side of a separating connected set is preconnected when it is so near each point of the
set. -/
theorem isPreconnected_complementSide [PreconnectedSpace S] {a U V : Set S} (ha : IsPreconnected a)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hUV : U ∪ V = aᶜ) (hVn : V.Nonempty)
    (haU : a ⊆ closure U)
    (hloc : ∀ x ∈ a, ∀ O ∈ 𝓝 x, ∃ W ⊆ O, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ U)) :
    IsPreconnected U := by
  intro s t hs ht hst hUs hUt
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : Disjoint (U ∩ s) (U ∩ t) := disjoint_left.2 fun x h h' =>
    (hne ▸ (⟨h.1, h.2, h'.2⟩ : x ∈ U ∩ (s ∩ t)) : x ∈ (∅ : Set S))
  have hcov : U = U ∩ s ∪ U ∩ t := by rw [← inter_union_distrib_left, inter_eq_left.2 hst]
  -- no point of `a` is near both parts
  have hone : ∀ x ∈ a, x ∈ closure (U ∩ s) → x ∈ closure (U ∩ t) → False := fun x hx h h' => by
    obtain ⟨W, -, hW, hxW, hc⟩ := hloc x hx univ Filter.univ_mem
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 h W hW hxW
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 h' W hW hxW
    obtain ⟨w, hw, hws⟩ := hc s t hs ht (inter_subset_right.trans hst) ⟨y, ⟨hyW, hy.1⟩, hy.2⟩
      ⟨z, ⟨hzW, hz.1⟩, hz.2⟩
    exact (hne ▸ (⟨hw.2, hws⟩ : w ∈ U ∩ (s ∩ t)) : w ∈ (∅ : Set S))
  -- a part that `a` does not meet in the closure is everything
  have key : ∀ P Q : Set S, IsOpen P → IsOpen Q → Disjoint P Q → U = P ∪ Q → P.Nonempty →
      (a ∩ closure P = ∅) → False := fun P Q hP hQ hPQ hU' hPn h => by
    have hcl : IsClosed P := closure_subset_iff_isClosed.1 fun x hx => by
      have hxa : x ∉ a := fun hxa => (h ▸ (⟨hxa, hx⟩ : x ∈ a ∩ closure P) : x ∈ (∅ : Set S))
      have hnot : ∀ R : Set S, IsOpen R → Disjoint P R → x ∉ R := fun R hR hPR hxR => by
        obtain ⟨y, hyR, hyP⟩ := mem_closure_iff.1 hx R hR hxR
        exact disjoint_left.1 hPR hyP hyR
      rcases hUV.ge hxa with hx' | hx'
      · exact (hU'.le hx').resolve_right (hnot Q hQ hPQ)
      · exact absurd hx' (hnot V hV (hd.mono_left (hU' ▸ subset_union_left)))
    obtain ⟨v, hv⟩ := hVn
    have := (isClopen_iff.1 ⟨hcl, hP⟩).resolve_left hPn.ne_empty
    exact disjoint_left.1 hd (hU' ▸ Or.inl (this ▸ mem_univ v)) hv
  have hsO := hU.inter hs
  have htO := hU.inter ht
  have hcl : a ⊆ closure (U ∩ s) ∪ closure (U ∩ t) := by
    rw [← closure_union, ← hcov]
    exact haU
  by_cases h1 : (a ∩ closure (U ∩ s)) = ∅
  · exact key _ _ hsO htO hdis hcov hUs h1
  by_cases h2 : (a ∩ closure (U ∩ t)) = ∅
  · exact key _ _ htO hsO hdis.symm (hcov.trans (union_comm _ _)) hUt h2
  obtain ⟨x, hx, h, h'⟩ := isPreconnected_closed_iff.1 ha _ _ isClosed_closure isClosed_closure hcl
    (nonempty_iff_ne_empty.2 h1) (nonempty_iff_ne_empty.2 h2)
  exact hone x hx h h'

/-- **The sides of a pair of curves at the first.**  If a simple closed curve `a` separates the
complement of the curve `b`, which is connected, into two parts, these are connected and `a` lies in
the closure of both. -/
theorem exists_sides_of_separating_union [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {a b : Set S}
    (ha : IsSimpleClosedCurve a) (hb : IsClosed b) (hab : Disjoint a b) (hbc : IsPreconnected bᶜ)
    (hsep : ¬ IsPreconnected (a ∪ b)ᶜ) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (a ∪ b)ᶜ ∧ a ⊆ closure U ∩ closure V := by
  let T : TopologicalSpace.Opens S := ⟨bᶜ, hb.isOpen_compl⟩
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hbc
  obtain ⟨γ, hγ, rfl⟩ := id ha
  have hmem : ∀ z, γ z ∈ bᶜ := fun z h => disjoint_left.1 hab ⟨z, rfl⟩ h
  have ha' : IsSimpleClosedCurve (Subtype.val ⁻¹' range γ : Set T) :=
    ⟨fun z => ⟨γ z, hmem z⟩, hγ.codRestrict _ hmem, by
      ext x
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩⟩
  have hcharts : ∀ x : T, ∃ e : OpenPartialHomeomorph T ℂ, x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := hS x
    exact ⟨e.subtypeRestr ⟨x⟩, by simpa using he⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' range γ : Set T)ᶜ = (range γ ∪ b)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h => h.elim hy y.2
    · exact fun h => ⟨⟨x, fun hb => h (Or.inr hb)⟩, fun ha => h (Or.inl ha), rfl⟩
  have hsep' : ¬ IsPreconnected (Subtype.val ⁻¹' range γ : Set T)ᶜ := fun h =>
    hsep (himg ▸ h.image _ continuous_subtype_val.continuousOn)
  obtain ⟨U, V, hU, hV, hd, hUV, haU, haV, hloc⟩ :=
    exists_open_sides_of_not_isPreconnected hcharts ha' hsep'
  have hpre : IsPreconnected (Subtype.val ⁻¹' range γ : Set T) := by
    obtain ⟨δ, hδ, h⟩ := ha'
    exact h ▸ isPreconnected_range hδ.continuous
  have hne : (Subtype.val ⁻¹' range γ : Set T).Nonempty := ⟨⟨γ 1, hmem 1⟩, ⟨1, rfl⟩⟩
  have hUn : U.Nonempty := closure_nonempty_iff.1 (hne.mono haU)
  have hVn : V.Nonempty := closure_nonempty_iff.1 (hne.mono haV)
  have hUc : IsPreconnected U :=
    isPreconnected_complementSide hpre hU hV hd hUV hVn haU fun x hx O hO =>
      let ⟨W, h1, h2, h3, h4, _⟩ := hloc x hx O hO
      ⟨W, h1, h2, h3, h4⟩
  have hVc : IsPreconnected V :=
    isPreconnected_complementSide hpre hV hU hd.symm ((union_comm V U).trans hUV) hUn haV
      fun x hx O hO =>
        let ⟨W, h1, h2, h3, _, h5⟩ := hloc x hx O hO
        ⟨W, h1, h2, h3, h5⟩
  have hop := T.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  refine ⟨Subtype.val '' U, Subtype.val '' V, hop U hU, hop V hV,
    ⟨hUn.image _, hUc.image _ continuous_subtype_val.continuousOn⟩,
    ⟨hVn.image _, hVc.image _ continuous_subtype_val.continuousOn⟩,
    (disjoint_image_iff Subtype.val_injective).2 hd, by rw [← image_union, hUV, himg], ?_⟩
  rintro _ ⟨z, rfl⟩
  have hcl : ∀ R : Set T, (Subtype.val ⁻¹' range γ : Set T) ⊆ closure R →
      γ z ∈ closure (Subtype.val '' R) := fun R hR =>
    image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨γ z, hmem z⟩, hR ⟨z, rfl⟩, rfl⟩
  exact ⟨hcl U haU, hcl V haV⟩

/-- **The two sides of a pair of curves that separates.**  If two disjoint simple closed curves
separate a surface together and not alone, their complement consists of two connected open sets,
and both curves lie in the closure of each. -/
theorem exists_sides_of_pair [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {a b : Set S}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (hab : Disjoint a b)
    (hac : IsPreconnected aᶜ) (hbc : IsPreconnected bᶜ) (hsep : ¬ IsPreconnected (a ∪ b)ᶜ) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (a ∪ b)ᶜ ∧ a ∪ b ⊆ closure U ∩ closure V := by
  have hcl : ∀ {c : Set S}, IsSimpleClosedCurve c → IsClosed c := fun ⟨γ, hγ, h⟩ =>
    h ▸ (isCompact_range hγ.continuous).isClosed
  obtain ⟨U, V, hU, hV, hUc, hVc, hd, hUV, haUV⟩ :=
    exists_sides_of_separating_union hS ha (hcl hb) hab hbc hsep
  obtain ⟨U', V', hU', hV', hUc', hVc', hd', hUV', hbUV⟩ :=
    exists_sides_of_separating_union hS hb (hcl ha) hab.symm hac (union_comm a b ▸ hsep)
  rw [union_comm b a, ← hUV] at hUV'
  refine ⟨U, V, hU, hV, hUc, hVc, hd, hUV, union_subset haUV ?_⟩
  have h1 : U' ⊆ U ∨ U' ⊆ V :=
    hUc'.isPreconnected.subset_or_subset hU hV hd (hUV' ▸ subset_union_left)
  have h2 : V' ⊆ U ∨ V' ⊆ V :=
    hVc'.isPreconnected.subset_or_subset hU hV hd (hUV' ▸ subset_union_right)
  intro x hx
  obtain ⟨hx1, hx2⟩ := hbUV hx
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨v, hv⟩ := hVc.nonempty
    exact (disjoint_left.1 hd ((hUV'.ge (Or.inr hv)).elim (@h1 v) (@h2 v)) hv).elim
  · exact ⟨closure_mono h1 hx1, closure_mono h2 hx2⟩
  · exact ⟨closure_mono h2 hx2, closure_mono h1 hx1⟩
  · obtain ⟨u, hu⟩ := hUc.nonempty
    exact (disjoint_left.1 hd hu ((hUV'.ge (Or.inl hu)).elim (@h1 u) (@h2 u))).elim

/-- Two disjoint connected open sets are the components of their union. -/
theorem card_connectedComponents_of_eq_union {W P Q : Set S}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPc : IsConnected P) (hQc : IsConnected Q)
    (hd : Disjoint P Q) (h : P ∪ Q = W) : Nat.card (ConnectedComponents ↥W) = 2 := by
  let C : Bool → Set W := fun s => Subtype.val ⁻¹' bif s then P else Q
  have hC : ∀ s, IsClosed (C s) := fun s => by
    have : C s = (C !s)ᶜ := by
      ext x
      cases s
      · exact ⟨fun hx hx' => disjoint_left.1 hd hx' hx, (h.ge x.2).resolve_left⟩
      · exact ⟨fun hx hx' => disjoint_left.1 hd hx hx', (h.ge x.2).resolve_right⟩
    rw [this, isClosed_compl_iff]
    cases s
    exacts [hP.preimage continuous_subtype_val, hQ.preimage continuous_subtype_val]
  have hconn : ∀ {R : Set S}, R ⊆ W → IsConnected R →
      IsConnected (Subtype.val ⁻¹' R : Set W) := fun {R} hR hRc => by
    refine ⟨hRc.nonempty.elim fun x hx => ⟨⟨x, hR hx⟩, hx⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hR]
    exact hRc.isPreconnected
  have hU : ⋃ s, C s = univ := eq_univ_of_forall fun x => (h.ge x.2).elim
    (fun hx => mem_iUnion.2 ⟨true, hx⟩) fun hx => mem_iUnion.2 ⟨false, hx⟩
  have key := FinitePieces.card_connectedComponents (C := C)
    (fun s => by
      cases s
      exacts [hconn (h ▸ subset_union_right) hQc, hconn (h ▸ subset_union_left) hPc]) hC
    fun s t hst => by
      cases s <;> cases t
      exacts [absurd rfl hst, hd.symm.preimage _, hd.preimage _, absurd rfl hst]
  rw [hU, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at key
  rw [← key]
  exact FinitePieces.card_connectedComponents_congr (Homeomorph.Set.univ W).symm

/-- A connected space with two components is not preconnected. -/
theorem not_isPreconnected_of_card_eq_two {W : Set S}
    (h : Nat.card (ConnectedComponents ↥W) = 2) : ¬ IsPreconnected W := fun hW => by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 h
  exact hxy (Subsingleton.elim x y)

/-- Off a disc which caps a surface the complement of a set is preconnected exactly when it is in
the surface. -/
theorem isPreconnected_compl_image_iff [CompactSpace S] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D)
    {ι : S → Y} (hι : IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ) {K : Set S}
    (hK : Disjoint (ι '' K) (D '' closedBall 0 1)) :
    IsPreconnected (ι '' K)ᶜ ↔ IsPreconnected Kᶜ := by
  have hsph : D '' sphere 0 1 ⊆ range ι := by
    rw [hrange]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    rw [hD.injective h] at hw
    exact absurd (mem_ball_zero_iff.1 hw) (mem_sphere_zero_iff_norm.1 hv).not_lt
  have hball : ∀ x, ι x ∈ D '' closedBall 0 1 → ι x ∈ D '' sphere 0 1 := by
    rintro x ⟨v, hv, h⟩
    refine ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv)
      (not_lt.1 fun hlt => ?_)), h⟩
    exact (hrange.le (mem_range_self x)) ⟨v, mem_ball_zero_iff.2 hlt, h⟩
  have hcov : ∀ y, y ∈ range ι ∨ y ∈ D '' closedBall 0 1 := fun y => by
    by_cases h : y ∈ range ι
    · exact Or.inl h
    · rw [hrange, notMem_compl_iff] at h
      exact Or.inr (image_mono ball_subset_closedBall h)
  have hmem : ∀ x, ι x ∈ (ι '' K)ᶜ ↔ x ∈ Kᶜ := fun x => not_congr hι.injective.mem_set_image
  have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  constructor
  · intro h
    rw [isPreconnected_iff_subset_of_disjoint_closed] at h ⊢
    have main : ∀ s t : Set S, IsClosed s → IsClosed t → Kᶜ ⊆ s ∪ t → Kᶜ ∩ (s ∩ t) = ∅ →
        ι ⁻¹' (D '' sphere 0 1) ⊆ s → Kᶜ ⊆ s ∨ Kᶜ ⊆ t := by
      intro s t hs ht hst hdis hC
      refine (h (ι '' s ∪ D '' closedBall 0 1) (ι '' t)
        ((hs.isCompact.image hι.continuous).isClosed.union
          ((isCompact_closedBall 0 1).image hD.continuous).isClosed)
        (ht.isCompact.image hι.continuous).isClosed (fun y hy => ?_) ?_).imp (fun h x hx => ?_)
        fun h x hx => ?_
      · rcases hcov y with ⟨x, rfl⟩ | h
        · exact (hst ((hmem x).1 hy)).imp (fun h => Or.inl ⟨x, h, rfl⟩) fun h => ⟨x, h, rfl⟩
        · exact Or.inl (Or.inr h)
      · refine eq_empty_iff_forall_notMem.2 ?_
        rintro _ ⟨hy, hys, x, hxt, rfl⟩
        have hxs : x ∈ s := hys.elim (fun h => (hι.injective.mem_set_image).1 h)
          fun h => hC (hball x h)
        exact (hdis ▸ (⟨(hmem x).1 hy, hxs, hxt⟩ : x ∈ Kᶜ ∩ (s ∩ t)) : x ∈ (∅ : Set S))
      · exact (h ((hmem x).2 hx)).elim (fun h => (hι.injective.mem_set_image).1 h)
          fun h => hC (hball x h)
      · exact (hι.injective.mem_set_image).1 (h ((hmem x).2 hx))
    intro s t hs ht hst hdis
    have hC : IsPreconnected (ι ⁻¹' (D '' sphere 0 1)) := by
      rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_inter_range,
        inter_eq_left.2 hsph]
      exact (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin];
                                       norm_num)
        (0 : EuclideanSpace ℝ (Fin 2)) 1).image D hD.continuous.continuousOn
    have hCK : ι ⁻¹' (D '' sphere 0 1) ⊆ Kᶜ := fun x hx hxK =>
      disjoint_left.1 hK (mem_image_of_mem ι hxK) (image_mono sphere_subset_closedBall hx)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC s t hs ht (hCK.trans hst)
      (subset_empty_iff.1 (hdis ▸ inter_subset_inter_left _ hCK)) with h1 | h1
    · exact main s t hs ht hst hdis h1
    · exact (main t s ht hs (union_comm s t ▸ hst) (inter_comm s t ▸ hdis) h1).symm
  · intro h
    have heq : (ι '' K)ᶜ = ι '' Kᶜ ∪ D '' closedBall 0 1 := by
      refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ (hK.subset_compl_left))
      · exact (hcov y).imp (fun ⟨x, hx⟩ => ⟨x, (hmem x).1 (hx ▸ hy), hx⟩) id
      · rintro _ ⟨x, hx, rfl⟩
        exact (hmem x).2 hx
    obtain ⟨x, hx⟩ := hsph ⟨_, mem_sphere_zero_iff_norm.2 he, rfl⟩
    have hxc : ι x ∈ D '' closedBall 0 1 := hx ▸ ⟨_, mem_closedBall_zero_iff.2 he.le, rfl⟩
    rw [heq]
    exact (h.image ι hι.continuous.continuousOn).union (ι x)
      ⟨x, fun hxK => disjoint_left.1 hK (mem_image_of_mem ι hxK) hxc, rfl⟩ hxc
      ((convex_closedBall 0 1).isPreconnected.image D hD.continuous.continuousOn)

end Surface
