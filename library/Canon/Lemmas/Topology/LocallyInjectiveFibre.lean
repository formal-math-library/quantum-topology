/-
Fibres of a locally injective map of a compact space, and the components of the preimage of a
small neighbourhood.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Fibres of locally injective maps of compact spaces

A continuous map `x : C → F` of a compact Hausdorff space which is injective near every point
has finite fibres, and the points of a fibre are told apart by every small enough neighbourhood
of the value: the connected component of a point of the fibre over `p` in the preimage of the
neighbourhood contains no other point of that fibre.

## Main results

* `finite_preimage_singleton_of_locally_injOn`: the fibres are finite.
* `exists_isClosed_forall_connectedComponentIn_eq`: there is a closed set `A` away from `p`
  such that every set `D` disjoint from `A` tells the points of the fibre over `p` apart.
-/

open Set Topology

/-- A map of a compact space which is injective near every point has finite fibres. -/
theorem finite_preimage_singleton_of_locally_injOn {C F : Type*} [TopologicalSpace C]
    [CompactSpace C] {x : C → F} (hloc : ∀ c, ∃ U ∈ 𝓝 c, InjOn x U) (p : F) :
    (x ⁻¹' {p}).Finite := by
  choose U hU hinj using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun c _ => hU c
  have hsub : x ⁻¹' {p} ⊆ ⋃ c ∈ t, (x ⁻¹' {p} ∩ U c) := by
    intro c hc
    obtain ⟨c₀, hc₀, hcU⟩ := mem_iUnion₂.1 (ht (mem_univ c))
    exact mem_iUnion₂.2 ⟨c₀, hc₀, hc, hcU⟩
  refine (t.finite_toSet.biUnion fun c _ => ?_).subset hsub
  refine Set.Subsingleton.finite fun a ha b hb => hinj c ha.2 hb.2 ?_
  rw [mem_singleton_iff.1 ha.1, mem_singleton_iff.1 hb.1]

/-- **Small neighbourhoods tell the points of a fibre apart.** Let `x : C → F` be a continuous
map of a compact Hausdorff space into a Hausdorff space which is injective near every point, and
let `p` be a point of `F`. There is a closed set `A`, not containing `p`, such that for every set
`D` disjoint from `A` and every point `c` over `p`, the connected component of `c` in the
preimage of `D` contains no point over `p` other than `c`. -/
theorem exists_isClosed_forall_connectedComponentIn_eq {C F : Type*} [TopologicalSpace C]
    [T2Space C] [CompactSpace C] [TopologicalSpace F] [T2Space F] {x : C → F}
    (hx : Continuous x) (hloc : ∀ c, ∃ U ∈ 𝓝 c, InjOn x U) (p : F) :
    ∃ A : Set F, IsClosed A ∧ p ∉ A ∧ ∀ D : Set F, Disjoint D A → ∀ c, x c = p →
      ∀ c' ∈ connectedComponentIn (x ⁻¹' D) c, x c' = p → c' = c := by
  have hfin := finite_preimage_singleton_of_locally_injOn hloc p
  obtain ⟨V, hV, hVdisj⟩ := hfin.t2_separation
  choose U hU hinj using hloc
  set W : C → Set C := fun c => V c ∩ interior (U c) with hW
  have hWopen : ∀ c, IsOpen (W c) := fun c => (hV c).2.inter isOpen_interior
  have hWmem : ∀ c, c ∈ W c := fun c => ⟨(hV c).1, mem_interior_iff_mem_nhds.2 (hU c)⟩
  have hWinj : ∀ c, InjOn x (W c) := fun c =>
    (hinj c).mono (inter_subset_right.trans interior_subset)
  have hWdisj : ∀ c ∈ x ⁻¹' {p}, ∀ c' ∈ x ⁻¹' {p}, c ≠ c' → Disjoint (W c) (W c') :=
    fun c hc c' hc' hne => (hVdisj hc hc' hne).mono inter_subset_left inter_subset_left
  set L : Set C := (⋃ c ∈ x ⁻¹' {p}, W c)ᶜ with hL
  have hLc : IsCompact L := (isOpen_biUnion fun c _ => hWopen c).isClosed_compl.isCompact
  refine ⟨x '' L, (hLc.image hx).isClosed, ?_, fun D hD c hc c' hc' hc'p => ?_⟩
  · rintro ⟨l, hl, hlp⟩
    exact hl (mem_iUnion₂.2 ⟨l, hlp, hWmem l⟩)
  · have hsub : x ⁻¹' D ⊆ ⋃ c ∈ x ⁻¹' {p}, W c := by
      intro l hl
      by_contra hlL
      exact disjoint_left.1 hD hl ⟨l, hlL, rfl⟩
    have hcD : c ∈ x ⁻¹' D := by
      by_contra hcD
      rw [connectedComponentIn_eq_empty hcD] at hc'
      exact hc'
    set R : Set C := ⋃ d ∈ x ⁻¹' {p} \ {c}, W d with hR
    have hcov : connectedComponentIn (x ⁻¹' D) c ⊆ W c ∪ R := by
      intro l hl
      obtain ⟨d, hd, hld⟩ := mem_iUnion₂.1 (hsub (connectedComponentIn_subset _ _ hl))
      by_cases hdc : d = c
      · exact Or.inl (hdc ▸ hld)
      · exact Or.inr (mem_iUnion₂.2 ⟨d, ⟨hd, hdc⟩, hld⟩)
    have hdisj : Disjoint (W c) R := by
      rw [hR, disjoint_iUnion₂_right]
      exact fun d hd => hWdisj c hc d hd.1 fun h => hd.2 h.symm
    have hKW : connectedComponentIn (x ⁻¹' D) c ⊆ W c :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union (hWopen c)
        (isOpen_biUnion fun d _ => hWopen d) hdisj hcov
        ⟨c, mem_connectedComponentIn hcD, hWmem c⟩
    exact hWinj c (hKW hc') (hWmem c) (hc'p.trans hc.symm)
