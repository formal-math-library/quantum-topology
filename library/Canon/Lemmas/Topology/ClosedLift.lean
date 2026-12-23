/-
Lifting maps through closed maps with finite fibres.
-/
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Lifting through a closed map with finite fibres

Let `π : X → Y` be a closed map with finite fibres, which is injective on a subset `X₀`
saturated for `π` (for instance the interior of a polygon `X` whose sides `π` glues).  A
continuous map `ψ : Z → Y` which sends a dense subset `Z₀` into `π '' X₀` lifts to a continuous
map `Z → X`, provided that every point of `Z` has arbitrarily small neighbourhoods whose trace on
`Z₀` is preconnected: near a point `z` the lift on `Z₀` stays close to the finite fibre over
`ψ z`, and by connectedness close to one point of it.

## Main statements

* `IsClosedMap.exists_continuous_lift`: the lifting statement.
* `IsClosedMap.exists_homeomorph_lift`: two such maps `π`, `ψ` with the same image of the
  saturated subsets differ by a homeomorphism of their sources.
-/

open Set Filter Topology

namespace IsClosedMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Lifting through a closed map with finite fibres.**  Let `π : X → Y` be a closed map with
finite fibres from a regular Hausdorff space, injective on a subset `X₀` which is the full
preimage of its image.  Let `ψ : Z → Y` be continuous, `Z₀` a dense subset of `Z` with
`ψ '' Z₀ ⊆ π '' X₀`, such that every point of `Z` has arbitrarily small neighbourhoods whose trace
on `Z₀` is preconnected.  Then `ψ` lifts to a continuous map `G : Z → X` with `π ∘ G = ψ`. -/
theorem exists_continuous_lift [T3Space X] {π : X → Y} (hcl : IsClosedMap π)
    (hfin : ∀ y, (π ⁻¹' {y}).Finite) {X₀ : Set X} (hinj : InjOn π X₀)
    (hsat : π ⁻¹' (π '' X₀) = X₀) {ψ : Z → Y} (hψ : Continuous ψ) {Z₀ : Set Z} (hd : Dense Z₀)
    (hconn : ∀ z : Z, ∀ V ∈ 𝓝 z, ∃ U ∈ 𝓝 z, U ⊆ V ∧ IsPreconnected (U ∩ Z₀))
    (hmaps : ∀ z ∈ Z₀, ψ z ∈ π '' X₀) :
    ∃ G : Z → X, Continuous G ∧ ∀ z, π (G z) = ψ z := by
  classical
  -- the lift on `Z₀`
  choose G₀ hG₀X hG₀ using hmaps
  let G₁ : Z₀ → X := fun z => G₀ z z.2
  have hG₁ : ∀ z : Z₀, π (G₁ z) = ψ z := fun z => hG₀ z z.2
  have hG₁X : ∀ z : Z₀, G₁ z ∈ X₀ := fun z => hG₀X z z.2
  have hG₁c : Continuous G₁ := by
    rw [continuous_iff_isClosed]
    intro C hC
    have h1 : G₁ ⁻¹' C = (fun z : Z₀ => ψ z) ⁻¹' (π '' C) := by
      ext z
      constructor
      · intro hz
        exact ⟨G₁ z, hz, hG₁ z⟩
      · rintro ⟨c, hc, hcz⟩
        have h2 : c ∈ X₀ := by
          rw [← hsat]
          exact ⟨G₁ z, hG₁X z, (hG₁ z).trans hcz.symm⟩
        have h3 : c = G₁ z := hinj h2 (hG₁X z) (hcz.trans (hG₁ z).symm)
        show G₁ z ∈ C
        rw [← h3]
        exact hc
    rw [h1]
    exact (hcl C hC).preimage (hψ.comp continuous_subtype_val)
  have di : IsDenseInducing (Subtype.val : Z₀ → Z) := hd.isDenseInducing_val
  -- the lift has a limit in the fibre at every point
  have hlim : ∀ z : Z, ∃ c, π c = ψ z ∧
      Tendsto G₁ (comap (Subtype.val : Z₀ → Z) (𝓝 z)) (𝓝 c) := by
    intro z
    set l : Filter X := map G₁ (comap (Subtype.val : Z₀ → Z) (𝓝 z)) with hl
    have hne : l.NeBot := by
      have : (comap (Subtype.val : Z₀ → Z) (𝓝 z)).NeBot := mem_closure_iff_comap_neBot.1 (hd z)
      exact this.map _
    have hπl : Tendsto π l (𝓝 (ψ z)) := by
      rw [hl, tendsto_map'_iff]
      have h1 : π ∘ G₁ = fun w : Z₀ => ψ w := funext hG₁
      rw [h1]
      exact (hψ.tendsto z).comp tendsto_comap
    -- one of finitely many disjoint open sets around the points of the fibre belongs to `l`
    have key : ∀ U : X → Set X, (∀ c, IsOpen (U c)) → (∀ c ∈ π ⁻¹' {ψ z}, c ∈ U c) →
        (π ⁻¹' {ψ z}).PairwiseDisjoint U → ∃ c ∈ π ⁻¹' {ψ z}, U c ∈ l := by
      intro U hUo hUc hUd
      set V : Set X := ⋃ c ∈ π ⁻¹' {ψ z}, U c with hV
      have hVo : IsOpen V := isOpen_biUnion fun c _ => hUo c
      have hW : (π '' Vᶜ)ᶜ ∈ 𝓝 (ψ z) := by
        refine (hcl _ hVo.isClosed_compl).isOpen_compl.mem_nhds ?_
        rintro ⟨v, hv, hvz⟩
        exact hv (mem_biUnion (show v ∈ π ⁻¹' {ψ z} from hvz) (hUc v hvz))
      have hVl : V ∈ l := by
        refine mem_of_superset (hπl hW) ?_
        intro v hv
        by_contra hvV
        exact hv ⟨v, hvV, rfl⟩
      rw [hl, mem_map, mem_comap] at hVl
      obtain ⟨N, hN, hNV⟩ := hVl
      obtain ⟨U', hU', hU'N, hU'c⟩ := hconn z N hN
      -- the image of the connected trace
      have hpre : IsPreconnected ((Subtype.val : Z₀ → Z) ⁻¹' U') := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_comm]
        exact hU'c
      have himg : IsPreconnected (G₁ '' ((Subtype.val : Z₀ → Z) ⁻¹' U')) :=
        hpre.image _ hG₁c.continuousOn
      have hsub : G₁ '' ((Subtype.val : Z₀ → Z) ⁻¹' U') ⊆ V := by
        rintro _ ⟨w, hw, rfl⟩
        exact hNV (show (w : Z) ∈ N from hU'N hw)
      obtain ⟨w, hwU, hwZ⟩ : (U' ∩ Z₀).Nonempty := by
        have := mem_closure_iff_nhds.1 (hd z) U' hU'
        exact this
      have hw' : G₁ ⟨w, hwZ⟩ ∈ V := hsub ⟨⟨w, hwZ⟩, hwU, rfl⟩
      obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 hw'
      refine ⟨c, hc, ?_⟩
      have hsubc : G₁ '' ((Subtype.val : Z₀ → Z) ⁻¹' U') ⊆ U c := by
        refine IsPreconnected.subset_left_of_subset_union (hUo c)
          (isOpen_biUnion fun c' (_ : c' ∈ π ⁻¹' {ψ z} \ {c}) => hUo c') ?_ ?_
          ⟨_, ⟨⟨w, hwZ⟩, hwU, rfl⟩, hwc⟩ himg
        · rw [disjoint_iUnion₂_right]
          intro c' hc'
          exact hUd hc hc'.1 (fun h => hc'.2 h.symm)
        · intro x hx
          obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.1 (hsub hx)
          by_cases h : c' = c
          · exact Or.inl (h ▸ hxc')
          · exact Or.inr (mem_biUnion (show c' ∈ π ⁻¹' {ψ z} \ {c} from ⟨hc', h⟩) hxc')
      rw [hl, mem_map, mem_comap]
      exact ⟨U', hU', fun w hw => hsubc ⟨w, hw, rfl⟩⟩
    obtain ⟨U, hU, hUd⟩ := (hfin (ψ z)).t2_separation
    obtain ⟨c, hc, hcl'⟩ := key U (fun c => (hU c).2) (fun c _ => (hU c).1) hUd
    refine ⟨c, hc, ?_⟩
    show l ≤ 𝓝 c
    intro O hO
    obtain ⟨O', hO'O, hO'o, hcO'⟩ := mem_nhds_iff.1 hO
    let U' : X → Set X := fun c' => if c' = c then U c ∩ O' else U c'
    have hU'sub : ∀ c', U' c' ⊆ U c' := by
      intro c'
      by_cases h : c' = c
      · simp only [U', if_pos h]
        rw [h]
        exact inter_subset_left
      · simp only [U', if_neg h]
        exact subset_rfl
    obtain ⟨c₁, hc₁, hc₁l⟩ := key U' (fun c' => by
        by_cases h : c' = c
        · simp only [U', if_pos h]
          exact (hU c).2.inter hO'o
        · simp only [U', if_neg h]
          exact (hU c').2) (fun c' _ => by
        by_cases h : c' = c
        · simp only [U', if_pos h]
          rw [h]
          exact ⟨(hU c).1, hcO'⟩
        · simp only [U', if_neg h]
          exact (hU c').1) (fun a ha b hb hab =>
        (hUd ha hb hab).mono (hU'sub a) (hU'sub b))
    have hcc : c₁ = c := by
      by_contra h
      have h1 : U c₁ ∈ l := mem_of_superset hc₁l (hU'sub c₁)
      have h2 : U c₁ ∩ U c ∈ l := inter_mem h1 hcl'
      rw [(hUd hc₁ hc h).inter_eq] at h2
      exact hne.ne (empty_mem_iff_bot.1 h2)
    rw [hcc] at hc₁l
    simp only [U', if_true] at hc₁l
    exact mem_of_superset hc₁l (inter_subset_right.trans hO'O)
  refine ⟨di.extend G₁, di.continuous_extend fun z => ?_, fun z => ?_⟩
  · obtain ⟨c, -, hc⟩ := hlim z
    exact ⟨c, hc⟩
  · obtain ⟨c, hcz, hc⟩ := hlim z
    rw [di.extend_eq_of_tendsto hc, hcz]

/-- Two continuous closed maps `π`, `ψ : X → Y` with finite fibres, each injective on the same
dense subset `X₀`, saturated for both, with `π '' X₀ = ψ '' X₀`, differ by a homeomorphism of
`X`, provided that every point of `X` has arbitrarily small neighbourhoods whose trace on `X₀` is
preconnected. -/
theorem exists_homeomorph_lift [T3Space X] {π ψ : X → Y} (hπcl : IsClosedMap π)
    (hπ : Continuous π) (hπfin : ∀ y, (π ⁻¹' {y}).Finite) (hψcl : IsClosedMap ψ)
    (hψ : Continuous ψ) (hψfin : ∀ y, (ψ ⁻¹' {y}).Finite) {X₀ : Set X} (hd : Dense X₀)
    (hπinj : InjOn π X₀) (hπsat : π ⁻¹' (π '' X₀) = X₀) (hψinj : InjOn ψ X₀)
    (hψsat : ψ ⁻¹' (ψ '' X₀) = X₀) (himg : π '' X₀ = ψ '' X₀)
    (hconn : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ IsPreconnected (U ∩ X₀)) :
    ∃ G : X ≃ₜ X, ∀ x, π (G x) = ψ x := by
  obtain ⟨G, hGc, hG⟩ := hπcl.exists_continuous_lift hπfin hπinj hπsat hψ hd hconn
    (fun z hz => himg ▸ mem_image_of_mem ψ hz)
  obtain ⟨G', hG'c, hG'⟩ := hψcl.exists_continuous_lift hψfin hψinj hψsat hπ hd hconn
    (fun z hz => himg ▸ mem_image_of_mem π hz)
  have hGX : ∀ x ∈ X₀, G x ∈ X₀ := by
    intro x hx
    rw [← hπsat]
    show π (G x) ∈ π '' X₀
    rw [hG, himg]
    exact mem_image_of_mem ψ hx
  have hG'X : ∀ x ∈ X₀, G' x ∈ X₀ := by
    intro x hx
    rw [← hψsat]
    show ψ (G' x) ∈ ψ '' X₀
    rw [hG', ← himg]
    exact mem_image_of_mem π hx
  have h1 : ∀ x, G' (G x) = x := by
    have := Continuous.ext_on hd (hG'c.comp hGc) continuous_id (fun x hx => by
      refine hψinj (hG'X _ (hGX x hx)) hx ?_
      show ψ (G' (G x)) = ψ x
      rw [hG', hG])
    exact fun x => congrFun this x
  have h2 : ∀ x, G (G' x) = x := by
    have := Continuous.ext_on hd (hGc.comp hG'c) continuous_id (fun x hx => by
      refine hπinj (hGX _ (hG'X x hx)) hx ?_
      show π (G (G' x)) = π x
      rw [hG, hG'])
    exact fun x => congrFun this x
  exact ⟨⟨⟨G, G', h1, h2⟩, hGc, hG'c⟩, hG⟩

end IsClosedMap
