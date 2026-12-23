import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Separation.Regular

/-!
# Sets that are proper over a base

## Main results

* `isProperMap_sumElim`: a disjoint union of sets that are proper over a base is proper.
* `exists_isOpen_forall_fibre`: neighbourhoods of the fibres of a set that is closed over a base
  give a neighbourhood of the set.
* `exists_isOpen_isProperMap_closure`: if a locally injective map over a base is injective on a set
  that is proper over the base, then also on a neighbourhood with a closure that is proper.
-/

open Set Topology

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {p : X → S}
  {K : Set X}

theorem isProperMap_sumElim {f : X → S} {g : Y → S} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap (Sum.elim f g) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hf.continuous.sumElim hg.continuous, fun C hC => ?_, fun x => ?_⟩
  · rw [image_sumElim]
    exact (hf.isClosedMap _ (isClosed_sum_iff.1 hC).1).union
      (hg.isClosedMap _ (isClosed_sum_iff.1 hC).2)
  · rw [preimage_sumElim]
    exact ((hf.isCompact_preimage isCompact_singleton).image continuous_inl).union
      ((hg.isCompact_preimage isCompact_singleton).image continuous_inr)

/-- Let the map from `K` to `S` be closed, and let each fibre of `K` have a neighbourhood.  Then `K`
has a neighbourhood that is contained, near each fibre, in one of these neighbourhoods. -/
theorem exists_isOpen_forall_fibre [ParacompactSpace S] [T2Space S] (hp : Continuous p)
    (hK : IsClosedMap fun x : K => p x) {O : S → Set X} (hO : ∀ s, IsOpen (O s))
    (hKO : ∀ x ∈ K, x ∈ O (p x)) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ s, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ s', N ∩ p ⁻¹' V ⊆ O s' := by
  have h (s) : ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ x ∈ K, p x ∈ closure V → x ∈ O s := by
    have hc := hK _ ((hO s).isClosed_compl.preimage continuous_subtype_val)
    obtain ⟨t, hts, ht, h⟩ := exists_mem_nhds_isClosed_subset (hc.isOpen_compl.mem_nhds (x := s) (by
      rintro ⟨x, hx, rfl⟩
      exact hx (hKO x x.2)))
    refine ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 hts, fun x hx hxt => ?_⟩
    by_contra hn
    exact h (closure_minimal interior_subset ht hxt) ⟨⟨x, hx⟩, hn, rfl⟩
  choose V hV hsV hKV using h
  obtain ⟨v, hv, hvu, hvf, hvV⟩ :=
    precise_refinement V hV (iUnion_eq_univ_iff.2 fun s => ⟨s, hsV s⟩)
  refine ⟨(⋃ s, p ⁻¹' closure (v s) ∩ (O s)ᶜ)ᶜ, isOpen_compl_iff.2 ?_, fun x hx => ?_, fun s => ?_⟩
  · exact ((hvf.closure.preimage_continuous hp).subset fun s => inter_subset_left).isClosed_iUnion
      fun s => (isClosed_closure.preimage hp).inter (hO s).isClosed_compl
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun s h => h.2 (hKV s x hx (closure_mono (hvV s) h.1))
  · obtain ⟨s', hs'⟩ := iUnion_eq_univ_iff.1 hvu s
    refine ⟨v s', hv s', hs', s', fun x hx => ?_⟩
    by_contra hn
    exact hx.1 (mem_iUnion.2 ⟨s', subset_closure hx.2, hn⟩)

/-- Let `K` be proper over `S`, and let `f` be a locally injective map over `S` that is injective on
`K`.  Then `f` is injective on a neighbourhood of `K` with a closure that is proper over `S`. -/
theorem exists_isOpen_isProperMap_closure [LocallyCompactSpace X] [T2Space X] [T2Space Y]
    [ParacompactSpace S] [T2Space S] [LocallyCompactSpace S] (hp : Continuous p)
    (hK : IsProperMap fun x : K => p x) {f : X → Y} (hf : Continuous f) {q : Y → S}
    (hq : ∀ x, q (f x) = p x) (hf' : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U) (hfK : InjOn f K) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ IsProperMap (fun x : closure N => p x) ∧ InjOn f N := by
  have h (s) : ∃ O, IsOpen O ∧ K ∩ p ⁻¹' {s} ⊆ O ∧ IsCompact (closure O) ∧ InjOn f O := by
    have hs : IsCompact (K ∩ p ⁻¹' {s}) := by
      have := (hK.isCompact_preimage (isCompact_singleton (x := s))).image continuous_subtype_val
      rwa [← Subtype.image_preimage_val]
    obtain ⟨t, ht, hft⟩ := (hfK.mono inter_subset_left).exists_mem_nhdsSet hs
      (fun x _ => hf.continuousAt) fun x _ => hf' x
    obtain ⟨U, hU, hsU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
    obtain ⟨O, hO, hsO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hs hU hsU
    exact ⟨O, hO, hsO, hOc, hft.mono ((subset_closure.trans hOU).trans hUt)⟩
  choose O hO hKO hOc hfO using h
  obtain ⟨N, hN, hKN, h⟩ := exists_isOpen_forall_fibre hp hK.isClosedMap hO fun x hx =>
    hKO _ ⟨hx, rfl⟩
  choose V hV hsV s hs using h
  refine ⟨N, hN, hKN, ?_, fun x hx y hy hxy => ?_⟩
  · refine isProperMap_iff_isCompact_preimage.2
      ⟨hp.comp continuous_subtype_val, fun C hC => ?_⟩
    obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover V fun r _ => (hV r).mem_nhds (hsV r)
    refine isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_iff.2
      ((t.isCompact_biUnion fun r _ => hOc (s r)).of_isClosed_subset
        (isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
          (hC.isClosed.preimage (hp.comp continuous_subtype_val))) ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_biUnion hr (closure_mono (hs r) (((hV r).preimage hp).closure_inter ⟨x.2, hxr⟩))
  · have h : p y = p x := (hq y).symm.trans ((congrArg q hxy.symm).trans (hq x))
    exact hfO _ (hs (p x) ⟨hx, hsV _⟩) (hs (p x) ⟨hy, h.symm ▸ hsV (p x)⟩) hxy
