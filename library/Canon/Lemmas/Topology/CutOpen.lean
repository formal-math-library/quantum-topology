/-
Spaces cut open along the complement of an open part, and the lifts of maps to them.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Spaces cut open

Let `R` be a part of a space `X`, as the complement of a surface in a 3-manifold or of the walls in
a stratified space.  A proper map `π : Y → X` cuts `X` open along the complement of `R` when the
points of `Y` over `x` are the finitely many sides of `R` at `x`.  Every map that takes the parts
into one another lifts to the spaces cut open, in exactly one way, and homeomorphisms lift to
homeomorphisms.

## Main definitions

* `Topology.IsCutOpen R π`: the map `π` cuts its target open along the complement of `R`.

## Main results

* `Topology.IsCutOpen.existsUnique_lift`: maps lift.
* `Topology.IsCutOpen.existsUnique_homeomorph`: homeomorphisms lift.
* `Topology.IsCutOpen.exists_isOpenEmbedding`: open embeddings lift.
* `Topology.IsCutOpen.restrictPreimage`, `Topology.IsCutOpen.prodMap_id`: open parts, and products
  with a locally connected space.
-/

open Set Function Filter

namespace Topology

variable {X Y X' Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace Z] {R : Set X} {R' : Set X'} {π : Y → X} {π' : Y' → X'}

/-- The proper map `π : Y → X` cuts `X` open along the complement of `R`: it has finite fibres and
one point over every point of `R`, and the part of `Y` over `R` is dense and has connected traces in
arbitrarily small neighbourhoods of every point. -/
structure IsCutOpen (R : Set X) (π : Y → X) : Prop where
  isProperMap : IsProperMap π
  finite_fiber : ∀ x, (π ⁻¹' {x}).Finite
  bijOn : BijOn π (π ⁻¹' R) R
  dense : Dense (π ⁻¹' R)
  exists_isPreconnected : ∀ y, ∀ V ∈ 𝓝 y, ∃ U ∈ 𝓝 y, U ⊆ V ∧ IsPreconnected (U ∩ π ⁻¹' R)

namespace IsCutOpen

/-- Points close to `x` have their preimages close to those of `x`. -/
theorem eventually_mem (h : IsCutOpen R π) {x : X} {V : Set Y} (hV : IsOpen V)
    (hxV : π ⁻¹' {x} ⊆ V) : ∀ᶠ z in 𝓝 x, π ⁻¹' {z} ⊆ V := by
  have hcl : IsClosed (π '' Vᶜ) := h.isProperMap.isClosedMap _ hV.isClosed_compl
  filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨w, hw, hwx⟩ => hw (hxV hwx)] with z hz y hy
  by_contra hn
  exact hz ⟨y, hn, hy⟩

/-- **Maps lift to the spaces cut open**, in exactly one way, if they take the parts into one
another. -/
theorem existsUnique_lift [T3Space Y'] (h : IsCutOpen R π) (h' : IsCutOpen R' π') {g : X → X'}
    (hg : Continuous g) (hR : MapsTo g R R') : ∃! f : Y → Y', Continuous f ∧ π' ∘ f = g ∘ π := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun y => isEmptyElim y, ⟨continuous_of_const fun y => isEmptyElim y,
      funext fun y => isEmptyElim y⟩, fun f _ => funext fun y => isEmptyElim y⟩
  have hgπ : Continuous (g ∘ π) := hg.comp h.isProperMap.continuous
  obtain ⟨y₀, hy₀⟩ := h.dense.nonempty
  obtain ⟨y₀', -, -⟩ := h'.bijOn.surjOn (hR hy₀)
  -- the preimages over `R`
  have hex : ∀ y, ∃ y', π y ∈ R → π' y' = g (π y) := fun y => by
    by_cases hy : π y ∈ R
    · obtain ⟨y', -, hy'⟩ := h'.bijOn.surjOn (hR hy)
      exact ⟨y', fun _ => hy'⟩
    · exact ⟨y₀', fun h => absurd h hy⟩
  choose k hk using hex
  have hinj : ∀ y' y'', π' y' ∈ R' → π' y'' = π' y' → y'' = y' := fun y' y'' h₁ h₂ =>
    h'.bijOn.injOn (show π' y'' ∈ R' from h₂ ▸ h₁) h₁ h₂
  have hnear : ∀ y (V : Set Y'), IsOpen V → π' ⁻¹' {g (π y)} ⊆ V →
      ∀ᶠ z in 𝓝 y, π z ∈ R → k z ∈ V := fun y V hV hyV => by
    filter_upwards [hgπ.continuousAt.eventually (h'.eventually_mem hV hyV)] with z hz hzR
    exact hz (hk z hzR)
  have hcont : ContinuousOn k (π ⁻¹' R) := fun y hy => by
    refine tendsto_nhds.2 fun V hV hyV => ?_
    have hsub : π' ⁻¹' {g (π y)} ⊆ V := fun y' hy' => by
      rwa [hinj (k y) y' ((hk y hy).symm ▸ hR hy) (Eq.trans hy' (hk y hy).symm)]
    filter_upwards [nhdsWithin_le_nhds (hnear y V hV hsub), self_mem_nhdsWithin] with z hz hzR
      using hz hzR
  have hlim : ∀ y, ∃ p, π' p = g (π y) ∧ Tendsto k (𝓝[π ⁻¹' R] y) (𝓝 p) := fun y => by
    obtain ⟨U, hU, hd⟩ := (h'.finite_fiber (g (π y))).t2_separation
    have hO : IsOpen (⋃ p ∈ π' ⁻¹' {g (π y)}, U p) := isOpen_biUnion fun p _ => (hU p).2
    obtain ⟨N, hN, hNs, hNc⟩ := h.exists_isPreconnected y _
      (hnear y _ hO fun p hp => mem_biUnion hp (hU p).1)
    obtain ⟨z₀, hz₀N, hz₀⟩ := mem_closure_iff_nhds.1 (h.dense y) N hN
    obtain ⟨p, hp, hz₀p⟩ := mem_iUnion₂.1 (hNs hz₀N hz₀)
    -- the other sides
    set V := ⋃ q ∈ π' ⁻¹' {g (π y)} \ {p}, U q with hVdef
    have hV : IsOpen V := isOpen_biUnion fun q _ => (hU q).2
    have hpV : Disjoint (U p) V := disjoint_iUnion₂_right.2 fun q hq =>
      hd hp hq.1 fun e => hq.2 e.symm
    have hcov : ∀ q ∈ π' ⁻¹' {g (π y)}, q ≠ p → q ∈ V := fun q hq hqp =>
      mem_biUnion (show q ∈ π' ⁻¹' {g (π y)} \ {p} from ⟨hq, hqp⟩) (hU q).1
    have hsub : k '' (N ∩ π ⁻¹' R) ⊆ U p := by
      refine (hNc.image k (hcont.mono inter_subset_right)).subset_left_of_subset_union (hU p).2 hV
        hpV ?_ ⟨k z₀, mem_image_of_mem k ⟨hz₀N, hz₀⟩, hz₀p⟩
      rintro _ ⟨z, ⟨hzN, hz⟩, rfl⟩
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hNs hzN hz)
      by_cases e : q = p
      · exact .inl (e ▸ hzq)
      · exact .inr (mem_biUnion (show q ∈ π' ⁻¹' {g (π y)} \ {p} from ⟨hq, e⟩) hzq)
    refine ⟨p, hp, tendsto_nhds.2 fun O hOo hpO => ?_⟩
    have hOV : π' ⁻¹' {g (π y)} ⊆ O ∪ V := fun q hq => by
      by_cases e : q = p
      · exact .inl (e ▸ hpO)
      · exact .inr (hcov q hq e)
    filter_upwards [nhdsWithin_le_nhds (hnear y (O ∪ V) (hOo.union hV) hOV),
      nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with z hz hzN hzR
    exact (hz hzR).resolve_right fun hzV =>
      disjoint_left.1 hpV (hsub (mem_image_of_mem k ⟨hzN, hzR⟩)) hzV
  refine ⟨extendFrom (π ⁻¹' R) k, ⟨continuous_extendFrom h.dense fun y => ?_, funext fun y => ?_⟩,
    fun f ⟨hf, hfπ⟩ => ?_⟩
  · obtain ⟨p, -, hp⟩ := hlim y
    exact ⟨p, hp⟩
  · obtain ⟨p, hpy, hp⟩ := hlim y
    exact (congrArg π' (extendFrom_eq (h.dense y) hp)).trans hpy
  · refine hf.ext_on h.dense (continuous_extendFrom h.dense fun y => ?_) fun y hy => ?_
    · obtain ⟨p, -, hp⟩ := hlim y
      exact ⟨p, hp⟩
    · obtain ⟨p, hpy, hp⟩ := hlim y
      refine ((hinj p (f y) ?_ ?_).trans (extendFrom_eq (h.dense y) hp).symm)
      · rw [hpy]
        exact hR hy
      · exact (congrFun hfπ y).trans hpy.symm

/-- **Homeomorphisms lift to the spaces cut open**, in exactly one way, if they take the parts into
one another. -/
theorem existsUnique_homeomorph [T3Space Y] [T3Space Y'] (h : IsCutOpen R π) (h' : IsCutOpen R' π')
    (g : X ≃ₜ X') (hR : ∀ x, g x ∈ R' ↔ x ∈ R) : ∃! f : Y ≃ₜ Y', π' ∘ f = g ∘ π := by
  obtain ⟨f, ⟨hf, hfπ⟩, huf⟩ := h.existsUnique_lift h' g.continuous fun x hx => (hR x).2 hx
  obtain ⟨k, ⟨hk, hkπ⟩, -⟩ := h'.existsUnique_lift h g.symm.continuous fun x hx =>
    (hR _).1 ((g.apply_symm_apply x).symm ▸ hx)
  have h₁ : k ∘ f = id := (h.existsUnique_lift h continuous_id (mapsTo_id R)).unique
    ⟨hk.comp hf, by rw [← comp_assoc, hkπ, comp_assoc, hfπ, ← comp_assoc, g.symm_comp_self]⟩
    ⟨continuous_id, rfl⟩
  have h₂ : f ∘ k = id := (h'.existsUnique_lift h' continuous_id (mapsTo_id R')).unique
    ⟨hf.comp hk, by rw [← comp_assoc, hfπ, comp_assoc, hkπ, ← comp_assoc, g.self_comp_symm]⟩
    ⟨continuous_id, rfl⟩
  exact ⟨⟨⟨f, k, congrFun h₁, congrFun h₂⟩, hf, hk⟩, hfπ, fun e he =>
    Homeomorph.ext fun y => congrFun (huf e ⟨e.continuous, he⟩) y⟩

/-- An open part of a space that is cut open. -/
theorem restrictPreimage (h : IsCutOpen R π) {U : Set X} (hU : IsOpen U) :
    IsCutOpen ((↑) ⁻¹' R : Set U) (U.restrictPreimage π) where
  isProperMap := h.isProperMap.restrictPreimage U
  finite_fiber x := ((h.finite_fiber x).preimage Subtype.val_injective.injOn).subset fun y hy =>
    congrArg Subtype.val hy
  bijOn := ⟨fun _ hy => hy, fun y hy z hz hyz => Subtype.ext (h.bijOn.injOn hy hz
      (congrArg Subtype.val hyz)), fun x hx => by
    obtain ⟨y, hy, hyx⟩ := h.bijOn.surjOn (show x.1 ∈ R from hx)
    exact ⟨⟨y, show π y ∈ U from hyx ▸ x.2⟩, hy, Subtype.ext hyx⟩⟩
  dense := h.dense.preimage (hU.preimage h.isProperMap.continuous).isOpenMap_subtype_val
  exists_isPreconnected y V hV := by
    have hO := hU.preimage h.isProperMap.continuous
    obtain ⟨N, hN, hNV, hNc⟩ := h.exists_isPreconnected y.1 _
      (hO.isOpenMap_subtype_val.image_mem_nhds hV)
    refine ⟨(↑) ⁻¹' N, continuous_subtype_val.continuousAt.preimage_mem_nhds hN, fun z hz => ?_,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    · obtain ⟨w, hw, hwz⟩ := hNV hz
      exact Subtype.ext hwz ▸ hw
    · convert hNc
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · obtain ⟨w, -, rfl⟩ := hNV hz.1
        exact ⟨w, hz, rfl⟩

/-- **Open embeddings lift to open embeddings** of the spaces cut open, if they take the parts into
one another. -/
theorem exists_isOpenEmbedding [T3Space Y] [T3Space Y'] (h : IsCutOpen R π) (h' : IsCutOpen R' π')
    {g : X → X'} (hg : IsOpenEmbedding g) (hR : ∀ x, g x ∈ R' ↔ x ∈ R) :
    ∃ f : Y → Y', IsOpenEmbedding f ∧ range f = π' ⁻¹' range g ∧ π' ∘ f = g ∘ π := by
  obtain ⟨f, hf, -⟩ := h.existsUnique_homeomorph (h'.restrictPreimage hg.isOpen_range)
    hg.isEmbedding.toHomeomorph hR
  have hU := hg.isOpen_range.preimage h'.isProperMap.continuous
  refine ⟨fun y => f y, hU.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding, ?_,
    funext fun y => congrArg Subtype.val (congrFun hf y)⟩
  exact (f.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- The product of a space that is cut open with a locally connected space. -/
theorem prodMap_id [LocallyConnectedSpace Z] (h : IsCutOpen R π) :
    IsCutOpen (R ×ˢ (univ : Set Z)) (Prod.map π (id : Z → Z)) where
  isProperMap := h.isProperMap.prodMap isProperMap_id
  finite_fiber x := ((h.finite_fiber x.1).prod (finite_singleton x.2)).subset fun y hy =>
    ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  bijOn := ⟨fun _ hy => hy, fun y hy z hz hyz => Prod.ext (h.bijOn.injOn hy.1 hz.1
      (congrArg Prod.fst hyz)) (congrArg (Prod.snd : X × Z → Z) hyz), fun x hx => by
    obtain ⟨y, hy, hyx⟩ := h.bijOn.surjOn hx.1
    exact ⟨(y, x.2), ⟨hy, trivial⟩, Prod.ext hyx rfl⟩⟩
  dense := h.dense.prod dense_univ
  exists_isPreconnected y V hV := by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV
    obtain ⟨N, hN, hNA, hNc⟩ := h.exists_isPreconnected y.1 A hA
    obtain ⟨C, hCB, hC, hyC, hCc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y.2 B hB
    refine ⟨N ×ˢ C, prod_mem_nhds hN (hC.mem_nhds hyC), (prod_mono hNA hCB).trans hAB, ?_⟩
    convert hNc.prod hCc.isPreconnected using 1
    ext z
    simp only [mem_inter_iff, mem_prod, mem_preimage, Prod.map_fst, mem_univ, and_true]
    tauto

end IsCutOpen

end Topology
