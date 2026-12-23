/-
Open pieces of a space from which a composite is glued.
-/
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

/-!
# The pieces from which a composite of bordisms is glued

Neighbourhoods of the cores of two collars are mapped to a space.  What remains of the space without
the outer sides of the two collars has no boundary besides the images of the cores if and only if
two pieces are open: the space without the image of the outer side and the core of the second
collar, and, for each neighbourhood of the core of the first collar, the space without the image of
that part of its outer side which lies outside the neighbourhood.

## Main result

* `forall_compl_subset_interior_iff_isOpen`
-/

open Set TopologicalSpace Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [RegularSpace Z] {D : Opens X} {E : Opens Y} {f : D → Z} {g : E → Z} {K : Set X} {L : Set Y}
  {P : Opens X} {Q M : Opens Y}

/-- Let `f` and `g` map neighbourhoods of the cores `K` and `L` of two collars to `Z`, and let `P`
and `M` be the outer sides of these collars.  What remains of `Z` without the images of `P` and `M`
has no boundary besides the images of the cores if and only if the pieces from which composites are
glued are open. -/
theorem forall_compl_subset_interior_iff_isOpen (hf : IsOpenMap f) (hg : IsOpenMap g)
    (hg' : Continuous g) (hL : L ⊆ E) (hLc : IsClosed (g '' (Subtype.val ⁻¹' L)))
    (hLQ : Lᶜ ⊆ (Q : Set Y) ∪ M) (hi : InjOn f (Subtype.val ⁻¹' (P : Set X)))
    (hP : Disjoint (f '' (Subtype.val ⁻¹' (P : Set X))) (g '' (Subtype.val ⁻¹' (M ∪ L))))
    (hQ : Disjoint (g '' (Subtype.val ⁻¹' (Q ∪ L))) (g '' (Subtype.val ⁻¹' (M : Set Y)))) :
    (∀ (V : Opens X) (W : Opens Y), K ⊆ V → L ⊆ W →
      (f '' (Subtype.val ⁻¹' (P : Set X)) ∪ g '' (Subtype.val ⁻¹' (M : Set Y)))ᶜ ⊆ interior
        ((f '' (Subtype.val ⁻¹' (P : Set X)) ∪ g '' (Subtype.val ⁻¹' (M : Set Y)))ᶜ ∪
          f '' (Subtype.val ⁻¹' (V ∩ P)) ∪ g '' (Subtype.val ⁻¹' (W ∩ M)))) ↔
      IsOpen (g '' (Subtype.val ⁻¹' (M ∪ L)))ᶜ ∧
        ∀ V : Opens X, K ⊆ V → IsOpen (f '' (Subtype.val ⁻¹' (P \ V)))ᶜ := by
  have of (V : Opens X) : IsOpen (f '' (Subtype.val ⁻¹' (V : Set X))) :=
    hf _ (V.2.preimage continuous_subtype_val)
  have og (W : Opens Y) : IsOpen (g '' (Subtype.val ⁻¹' (W : Set Y))) :=
    hg _ (W.2.preimage continuous_subtype_val)
  have hM : g '' (Subtype.val ⁻¹' (M : Set Y)) ⊆ g '' (Subtype.val ⁻¹' (M ∪ L)) :=
    image_mono (preimage_mono subset_union_left)
  have hV {V : Opens X} : f '' (Subtype.val ⁻¹' (P \ V)) ⊆ f '' (Subtype.val ⁻¹' (P : Set X)) :=
    image_mono (preimage_mono sdiff_subset)
  constructor
  · refine fun h => ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_, fun V hK =>
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · by_cases hp : x ∈ f '' (Subtype.val ⁻¹' (P : Set X))
      · exact Filter.mem_of_superset ((of P).mem_nhds hp) hP.subset_compl_right
      have hc : x ∉ g '' (Subtype.val ⁻¹' L) :=
        fun h => hx (image_mono (preimage_mono subset_union_right) h)
      obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1 (RegularSpace.regular hLc hc)
      obtain ⟨U, hU, hLU, hUs⟩ := mem_nhdsSet_iff_exists.1 hs
      filter_upwards [ht, hLc.isOpen_compl.mem_nhds hc, mem_interior_iff_mem_nhds.1 (h ⊤
        ⟨Subtype.val '' (g ⁻¹' U), E.2.isOpenMap_subtype_val _ (hU.preimage hg')⟩ (subset_univ _)
          (fun y hy => ⟨⟨y, hL hy⟩, hLU ⟨_, hy, rfl⟩, rfl⟩) fun h => h.elim hp fun h => hx (hM h))]
        with z hz hzL hzr
      rintro ⟨y, hy | hy, rfl⟩
      · rcases hzr with (hzr | ⟨x', hx', e⟩) | ⟨_, ⟨⟨y', hy', e'⟩, -⟩, e⟩
        · exact hzr (.inr ⟨y, hy, rfl⟩)
        · exact disjoint_left.1 hP ⟨x', hx'.2, e⟩ (hM ⟨y, hy, rfl⟩)
        · obtain rfl := Subtype.ext e'
          exact disjoint_left.1 hst (hUs (e ▸ hy')) hz
      · exact hzL ⟨y, hy, rfl⟩
    · by_cases hp : x ∈ f '' (Subtype.val ⁻¹' (P : Set X))
      · obtain ⟨x, hxP, rfl⟩ := hp
        have hxV : x.1 ∈ V := by_contra fun h => hx ⟨x, ⟨hxP, h⟩, rfl⟩
        refine Filter.mem_of_superset ((of (V ⊓ P)).mem_nhds ⟨x, ⟨hxV, hxP⟩, rfl⟩) ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
        exact hz'.2 (hi hz'.1 hz.2 e ▸ hz.1)
      by_cases hm : x ∈ g '' (Subtype.val ⁻¹' (M : Set Y))
      · exact Filter.mem_of_superset ((og M).mem_nhds hm) fun z hz hz' =>
          disjoint_left.1 hP (hV hz') (hM hz)
      filter_upwards [mem_interior_iff_mem_nhds.1 (h V ⊤ hK (subset_univ _) fun h => h.elim hp hm)]
        with z hz
      rintro ⟨y, hy, rfl⟩
      rcases hz with (hz | ⟨y', hy', e⟩) | ⟨y', hy', e⟩
      · exact hz (.inl ⟨y, hy.1, rfl⟩)
      · exact hy.2 (hi hy'.2 hy.1 e ▸ hy'.1)
      · exact disjoint_left.1 hP ⟨y, hy.1, rfl⟩ (hM ⟨y', hy'.2, e⟩)
  · rintro ⟨h, h'⟩ V W hK hLW x hx
    have hn : ∀ᶠ z in 𝓝 x, z ∈ g '' (Subtype.val ⁻¹' (M : Set Y)) →
        z ∈ g '' (Subtype.val ⁻¹' (W ∩ M)) := by
      by_cases hc : x ∈ g '' (Subtype.val ⁻¹' (M ∪ L))
      · obtain ⟨y, hy, rfl⟩ := hc
        filter_upwards [(og W).mem_nhds ⟨y, hLW (hy.resolve_left fun h => hx (.inr ⟨y, h, rfl⟩)),
          rfl⟩]
        rintro _ ⟨z, hz, rfl⟩ hz'
        refine ⟨z, ⟨hz, by_contra fun h => disjoint_left.1 hQ ⟨z, ?_, rfl⟩ hz'⟩, rfl⟩
        exact or_iff_not_imp_right.2 fun hc => (hLQ hc).resolve_right h
      · filter_upwards [h.mem_nhds hc] with z hz hz'
        exact (hz (hM hz')).elim
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hn, (h' V hK).mem_nhds fun h => hx (.inl (hV h))] with z hz hz'
    by_cases hp : z ∈ f '' (Subtype.val ⁻¹' (P : Set X))
    · obtain ⟨y, hy, rfl⟩ := hp
      exact .inl (.inr ⟨y, ⟨by_contra fun h => hz' ⟨y, ⟨hy, h⟩, rfl⟩, hy⟩, rfl⟩)
    by_cases hm : z ∈ g '' (Subtype.val ⁻¹' (M : Set Y))
    · exact .inr (hz hm)
    · exact .inl (.inl fun h => h.elim hp hm)
