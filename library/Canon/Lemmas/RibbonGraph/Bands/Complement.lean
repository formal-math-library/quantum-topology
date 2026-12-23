/-
The complement of the bands of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.Bands.Annular
import Canon.Lemmas.RibbonGraph.Bands.Attached
import Canon.Lemmas.Topology.PushOff

/-!
# The complement of the bands

The points of a band can be pushed off the band in its plane, away from the core.  So the complement
of the surface formed by the coupons and the bands is that of the coupons and the cores, up to
homotopy.

## Main results

* `RibbonGraphB.exists_homotopyEquiv_compl_of_chart`: the movement in a chart along one band.
* `RibbonGraphB.Diagram.IsBands.exists_homotopyEquiv_compl`: **the complement of the ribbons and
  that of their cores**, in any Hausdorff space that contains a neighbourhood of the surface.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The complement of a band and that of its core.  In the chart `c` the band is
`J × [-1, 1] × {0}`; near it the set `P` is the part of the plane over `G`, and the set `O` has no
point.  The chart `ψ` carries everything to the space in which the complements are taken. -/
theorem exists_homotopyEquiv_compl_of_chart {Z Y X : Type*} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    (c : OpenPartialHomeomorph (Z × ℝ × ℝ) Y) (ψ : OpenPartialHomeomorph Y X) {J G : Set Z}
    (hJ : IsCompact J) (hG : Gᶜ ⊆ J) (hc : J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ c.source) {P O : Set Y}
    (hP : ∀ᶠ p in 𝓝ˢ (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}), c p ∈ P ↔ p.2.2 = 0 ∧ p.1 ∈ G)
    (hO : IsClosed O) (hOc : Disjoint O (c '' (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0})))
    (hψ : P ∪ O ∪ c '' (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}) ⊆ ψ.source) :
    ∃ e : ContinuousMap.HomotopyEquiv
        ↥(ψ '' (P ∪ O ∪ c '' (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0})))ᶜ
        ↥(ψ '' (P ∪ O ∪ c '' (J ×ˢ {0} ×ˢ {0})))ᶜ, ∀ x, (e x : X) = x := by
  have hsub : J ×ˢ {0} ×ˢ {0} ⊆ J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} :=
    prod_mono_right (prod_mono_left (singleton_subset_iff.2 (by norm_num)))
  have hKB : P ∪ O ∪ c '' (J ×ˢ {0} ×ˢ {0}) ⊆ P ∪ O ∪ c '' (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}) :=
    union_subset_union_right _ (image_mono hsub)
  have hsrc : J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ (c.trans ψ).source := fun p hp =>
    ⟨hc hp, hψ (.inr (mem_image_of_mem c hp))⟩
  have hO' : ∀ᶠ p in 𝓝ˢ (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}), c p ∉ O := by
    rw [eventually_nhdsSet_iff_forall]
    exact fun p hp => (c.continuousAt (hc hp)).eventually (hO.isOpen_compl.mem_nhds fun h =>
      hOc.notMem_of_mem_left h (mem_image_of_mem c hp))
  -- membership near the band
  have key {T : Set (Z × ℝ × ℝ)} (hS : P ∪ O ∪ c '' T ⊆ ψ.source) (hT : T ⊆ c.source) :
      ∀ᶠ p in 𝓝ˢ (J ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}),
        (c.trans ψ) p ∈ ψ '' (P ∪ O ∪ c '' T) ↔ p.2.2 = 0 ∧ p.1 ∈ G ∨ p ∈ T := by
    filter_upwards [hP, hO', (c.trans ψ).open_source.mem_nhdsSet.2 hsrc] with p h1 h2 h3
    have h4 : (c.trans ψ) p ∈ ψ '' (P ∪ O ∪ c '' T) ↔ c p ∈ P ∪ O ∪ c '' T :=
      ψ.injOn.mem_image_iff hS h3.2
    rw [h4, ← h1, mem_union, mem_union, or_iff_left h2, c.injOn.mem_image_iff hT h3.1]
  refine exists_homotopyEquiv_compl_of_strip (c.trans ψ) (G := G) hJ hsrc (image_mono hKB) ?_ ?_ ?_
  · filter_upwards [key (hKB.trans hψ) (hsub.trans hc)] with p hp
    rw [hp]
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h2, h3⟩)
      exacts [⟨h1, .inl h2⟩, ⟨h3, .inr h2⟩]
    · by_cases h3 : p.1 ∈ G
      exacts [.inl ⟨h1, h3⟩, .inr ⟨hG h3, h2.resolve_left h3, h1⟩]
  · filter_upwards [key hψ hc] with p hp
    rw [hp]
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h2, h3⟩)
      exacts [⟨h1, .inl h2⟩, ⟨h3, .inr (abs_le.2 h2)⟩]
    · by_cases h3 : p.1 ∈ G
      exacts [.inl ⟨h1, h3⟩, .inr ⟨hG h3, abs_le.1 (h2.resolve_left h3), h1⟩]
  · rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    rcases hy with hy | ⟨p, hp, rfl⟩
    · exact (hx ⟨y, .inl hy, rfl⟩).elim
    · exact ⟨p, hp, rfl⟩

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The complement of one band and that of its core. -/
theorem IsBands.exists_homotopyEquiv_compl_band (h : D.IsBands β)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) X) (r : Fin D.graph.ribbons) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsClosed O) (hOβ : Disjoint O (β r '' bandSquare))
    (hψ : D.couponSet ∪ O ∪ β r '' bandSquare ⊆ ψ.source) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(ψ '' (D.couponSet ∪ O ∪ β r '' bandSquare))ᶜ
      ↥(ψ '' (D.couponSet ∪ O ∪ β r '' (Icc 0 1 ×ˢ {0})))ᶜ, ∀ x, (e x : X) = x := by
  cases hr : D.graph.annular r
  · obtain ⟨c, hc, hcβ, hP⟩ := h.exists_chart hr
    have himage {S : Set ℝ} (hS : S ⊆ Icc (-1) 1) :
        β r '' (Icc 0 1 ×ˢ S) = c '' (Icc (0 : ℝ) 1 ×ˢ S ×ˢ {0}) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, q.2, 0), ⟨hq.1, hq.2, rfl⟩, hcβ q ⟨hq.1, hS hq.2⟩⟩
      · rintro ⟨⟨t, s, u⟩, ⟨ht, hs, hu⟩, rfl⟩
        obtain rfl : u = 0 := hu
        exact ⟨(t, s), ⟨ht, hs⟩, (hcβ (t, s) ⟨ht, hS hs⟩).symm⟩
    rw [bandSquare, himage subset_rfl] at hOβ hψ ⊢
    rw [himage (singleton_subset_iff.2 (by norm_num))]
    exact exists_homotopyEquiv_compl_of_chart c ψ isCompact_Icc (G := (Ioo 0 1)ᶜ)
      (by rw [compl_compl]; exact Ioo_subset_Icc_self) hc hP hO hOβ hψ
  · obtain ⟨c, hc, hcβ⟩ := h.exists_chart_annular hr
    have himage {S : Set ℝ} :
        β r '' (Icc 0 1 ×ˢ S) = c '' ((univ : Set (AddCircle (1 : ℝ))) ×ˢ S ×ˢ {0}) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(↑q.1, q.2, 0), ⟨mem_univ _, hq.2, rfl⟩, hcβ q.1 q.2⟩
      · rintro ⟨⟨z, s, u⟩, ⟨-, hs, hu⟩, rfl⟩
        obtain rfl : u = 0 := hu
        obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ z
        rw [zero_add] at ht
        exact ⟨(t, s), ⟨Ico_subset_Icc_self ht, hs⟩, (hcβ t s).symm⟩
    have hP : ∀ᶠ p in 𝓝ˢ (univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}),
        c p ∈ D.couponSet ↔ p.2.2 = 0 ∧ p.1 ∈ (∅ : Set (AddCircle (1 : ℝ))) := by
      rw [eventually_nhdsSet_iff_forall]
      intro p hp
      have h1 : c p ∉ D.couponSet := by
        obtain ⟨q, hq, hqp⟩ := himage.ge (mem_image_of_mem c hp)
        rw [← hqp]
        intro h1
        obtain ⟨k, q', hq', hqq⟩ := mem_iUnion.1 h1
        obtain ⟨e, top, h2, -⟩ := h.meets r k q q' hq hq' hqq.symm
        exact D.graph.annular_not_leg r e k top hr h2
      filter_upwards [(c.continuousAt (hc hp)).eventually
        (D.isCompact_couponSet.isClosed.isOpen_compl.mem_nhds h1)] with p hp
      exact iff_of_false hp fun h2 => h2.2
    rw [bandSquare, himage] at hOβ hψ ⊢
    rw [himage]
    exact exists_homotopyEquiv_compl_of_chart c ψ isCompact_univ (subset_univ _) hc hP hO hOβ hψ

/-- **The complement of the ribbons and that of their cores.**  Let the chart `ψ` carry the surface
formed by the coupons and the bands of a diagram into a Hausdorff space.  The complement of the
surface is included in that of the diagram, that is of the coupons and cores, by a homotopy
equivalence. -/
theorem IsBands.exists_homotopyEquiv_compl (h : D.IsBands β)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) X) (hψ : D.ribbonSurface β ⊆ ψ.source) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(ψ '' D.ribbonSurface β)ᶜ ↥(ψ '' D.support)ᶜ,
      ∀ x, (e x : X) = x := by
  classical
  -- some ribbons are bands, the others are their cores
  let part (R : Finset (Fin D.graph.ribbons)) (r : Fin D.graph.ribbons) : Set (ℝ × ℝ) :=
    if r ∈ R then bandSquare else Icc 0 1 ×ˢ {0}
  have hpart (R r) : part R r ⊆ bandSquare := by
    simp only [part]
    split_ifs
    exacts [subset_rfl, prod_mono_right (singleton_subset_iff.2 (by norm_num))]
  have hpartc (R r) : IsCompact (part R r) := by
    simp only [part]
    split_ifs
    exacts [isCompact_Icc.prod isCompact_Icc, isCompact_Icc.prod isCompact_singleton]
  let S (R : Finset (Fin D.graph.ribbons)) : Set (ℝ × ℝ × ℝ) :=
    D.couponSet ∪ ⋃ r, β r '' part R r
  have hsplit (R r) : S R = D.couponSet ∪ (⋃ r' : {r' // r' ≠ r}, β r' '' part R r') ∪
      β r '' part R r := by
    refine (union_assoc _ _ _).symm ▸ congrArg (D.couponSet ∪ ·) (subset_antisymm
      (iUnion_subset fun r' => ?_) (union_subset (iUnion_subset fun r' =>
        subset_iUnion (fun r' => β r' '' part R r') r'.1)
          (subset_iUnion (fun r' => β r' '' part R r') r)))
    by_cases h' : r' = r
    · exact h' ▸ subset_union_right
    · exact (subset_iUnion (fun r' : {r' // r' ≠ r} => β r' '' part R r') ⟨r', h'⟩).trans
        subset_union_left
  have key (R) : ∃ e : ContinuousMap.HomotopyEquiv ↥(ψ '' S R)ᶜ ↥(ψ '' S ∅)ᶜ,
      ∀ x, (e x : X) = x := by
    induction R using Finset.induction_on with
    | empty => exact ⟨.refl _, fun _ => rfl⟩
    | insert r R hr ih =>
      have h1 : S (insert r R) = D.couponSet ∪ (⋃ r' : {r' // r' ≠ r}, β r' '' part R r') ∪
          β r '' bandSquare := by
        rw [hsplit _ r]
        congr 2
        · exact iUnion_congr fun r' => by simp [part, r'.2]
        · simp [part]
      have h2 : S R = D.couponSet ∪ (⋃ r' : {r' // r' ≠ r}, β r' '' part R r') ∪
          β r '' (Icc 0 1 ×ˢ {0}) := by
        rw [hsplit _ r]
        congr 2
        simp [part, hr]
      have h3 : Disjoint (⋃ r' : {r' // r' ≠ r}, β r' '' part R r') (β r '' bandSquare) := by
        refine disjoint_iUnion_left.2 fun r' => disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
        exact r'.2 (h.injective _ _ _ _ hq' (hpart R r' hq) hqq).1.symm
      obtain ⟨e, he⟩ := h.exists_homotopyEquiv_compl_band ψ r
        (isCompact_iUnion fun r' : {r' // r' ≠ r} =>
          (hpartc R r').image (h.contDiff r').continuous).isClosed h3
        (h1 ▸ (union_subset_union_right _ (iUnion_mono fun r' => image_mono (hpart _ r'))).trans hψ)
      rw [h2] at ih
      obtain ⟨e', he'⟩ := ih
      rw [h1]
      exact ⟨e.trans e', fun x => (he' _).trans (he x)⟩
  obtain ⟨e, he⟩ := key Finset.univ
  have h1 : S Finset.univ = D.ribbonSurface β := by simp [S, part, ribbonSurface]
  have h2 : S ∅ = D.support := by
    refine (union_comm _ _).trans (congrArg (· ∪ D.couponSet) (iUnion_congr fun r => ?_))
    ext y
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, rfl : s = 0⟩, rfl⟩
      exact ⟨t, ht, (h.core r t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t, 0), ⟨ht, rfl⟩, h.core r t ht⟩
  rw [← h1, ← h2]
  exact ⟨e, he⟩

end Diagram

end RibbonGraphB
