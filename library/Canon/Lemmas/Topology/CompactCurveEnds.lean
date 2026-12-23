/-
The components and the ends of a compact curve.
-/
import Canon.Lemmas.Topology.OpenArcEnds
import Canon.Lemmas.Topology.OpenArcFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The ends of a compact curve

Let every point of a compact Hausdorff space lie in an open arc, except for finitely many, the
ends, each of which starts a half-open arc.  Then the space has finitely many components, and the
ends come in pairs: a component has two ends or none.

## Main definitions and results

* `OpenArc.IsCurve`
* `OpenArc.IsCurve.finite_connectedComponents`
* `OpenArc.IsCurve.exists_other_end`
-/

open Set Topology
open scoped NNReal

namespace OpenArc

variable {Z : Type*} [TopologicalSpace Z]

/-- A half-open arc without its end is an open arc. -/
theorem exists_isOpenEmbedding_real {h : ℝ≥0 → Z} (hh : IsOpenEmbedding h) :
    ∃ g : ℝ → Z, IsOpenEmbedding g ∧ range g = h '' Ioi 0 := by
  let f : ℝ → ℝ≥0 := fun t ↦ ⟨Real.exp t, (Real.exp_pos t).le⟩
  have hf : range f = Ioi 0 := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨Real.log t, Subtype.ext (Real.exp_log ht)⟩⟩
    rintro ⟨s, rfl⟩
    exact Real.exp_pos s
  exact ⟨h ∘ f, hh.comp ⟨.of_comp (by fun_prop) continuous_subtype_val
    Real.isOpenEmbedding_exp.isEmbedding, hf ▸ isOpen_Ioi⟩, by rw [range_comp, hf]⟩

/-- A connected subset of a disjoint union of open sets lies in one of them. -/
theorem subset_of_mem_of_inter_nonempty {𝒞 : Set (Set Z)} (hd : 𝒞.PairwiseDisjoint id)
    (ho : ∀ Y ∈ 𝒞, IsOpen Y) {S Y : Set Z} (hS : IsPreconnected S) (hSC : S ⊆ ⋃₀ 𝒞) (hY : Y ∈ 𝒞)
    (h : (S ∩ Y).Nonempty) : S ⊆ Y := by
  refine hS.subset_left_of_subset_union (ho Y hY) (v := ⋃₀ (𝒞 \ {Y}))
    (isOpen_sUnion fun Y' hY' ↦ ho Y' hY'.1) ?_ (fun x hx ↦ ?_) h
  · exact disjoint_sUnion_right.2 fun Y' hY' ↦ hd hY hY'.1 (Ne.symm hY'.2)
  · obtain ⟨Y', hY', hx'⟩ := hSC hx
    by_cases h : Y' = Y
    · exact .inl (h ▸ hx')
    · exact .inr ⟨Y', ⟨hY', h⟩, hx'⟩

variable {E : Type*} {e : E → Z}

/-- Every point of the space lies in an open arc without ends, except for the ends, each of which
starts a half-open arc without other ends. -/
structure IsCurve (e : E → Z) : Prop where
  exists_openArc : ∀ x ∉ range e, ∃ g : ℝ → Z, IsOpenEmbedding g ∧ x ∈ range g ∧
    range g ⊆ (range e)ᶜ
  exists_halfArc : ∀ a, ∃ h : ℝ≥0 → Z, IsOpenEmbedding h ∧ h 0 = e a ∧ h '' Ioi 0 ⊆ (range e)ᶜ

variable [T2Space Z] [CompactSpace Z]

/-- Without its ends a compact curve is a disjoint union of finitely many open arcs and circles. -/
theorem IsCurve.exists_pieces (he : IsCurve e) :
    ∃ 𝒞 : Set (Set Z), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = (range e)ᶜ ∧
      ∀ Y ∈ 𝒞, IsOpen Y ∧ ((∃ χ : ℝ → Z, IsOpenEmbedding χ ∧ range χ = Y) ∨
        ∃ γ : Circle → Z, IsEmbedding γ ∧ range γ = Y) := by
  have key : ∀ x, ∃ φ : ℝ → Z, IsOpenEmbedding φ ∧ range φ ⊆ (range e)ᶜ ∧
      range φ ∪ range e ∈ 𝓝 x := fun x ↦ by
    by_cases hx : x ∈ range e
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨h, h1, h2, h3⟩ := he.exists_halfArc a
      obtain ⟨φ, hφ, hφh⟩ := exists_isOpenEmbedding_real h1
      refine ⟨φ, hφ, hφh ▸ h3, Filter.mem_of_superset (h1.isOpen_range.mem_nhds ⟨0, h2⟩) ?_⟩
      rintro _ ⟨t, rfl⟩
      rcases eq_zero_or_pos t with rfl | ht
      · exact .inr ⟨a, h2.symm⟩
      · exact .inl (hφh ▸ mem_image_of_mem h ht)
    · obtain ⟨φ, hφ, hxφ, h⟩ := he.exists_openArc x hx
      exact ⟨φ, hφ, h, Filter.mem_of_superset (hφ.isOpen_range.mem_nhds hxφ) subset_union_left⟩
  choose φ hφ hφe hφx using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ ↦ hφx x
  obtain ⟨𝒞, h1, h2, h3, h4⟩ := exists_finite_pairwiseDisjoint_of_finite (t.finite_toSet.image φ)
    (forall_mem_image.2 fun x _ ↦ hφ x)
  refine ⟨𝒞, h1, h2, h3.trans (Subset.antisymm (iUnion₂_subset ?_) fun x hx ↦ ?_), h4⟩
  · exact forall_mem_image.2 fun x _ ↦ hφe x
  · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_biUnion (mem_image_of_mem φ hy) (h.resolve_right hx)

/-- Every component of a compact curve is the closure of an open arc or of a circle. -/
theorem IsCurve.exists_connectedComponent_eq (he : IsCurve e) (x : Z) :
    ∃ Y, connectedComponent x = closure Y ∧ IsOpen (closure Y) ∧ closure Y \ range e = Y ∧
      ((∃ χ : ℝ → Z, IsOpenEmbedding χ ∧ range χ = Y) ∨
        ∃ γ : Circle → Z, IsEmbedding γ ∧ range γ = Y) := by
  obtain ⟨𝒞, -, hd, hU, hC⟩ := he.exists_pieces
  have ho : ∀ Y ∈ 𝒞, IsOpen Y := fun Y hY ↦ (hC Y hY).1
  have hlim : ∀ {h : ℝ≥0 → Z}, Continuous h → range h ⊆ closure (h '' Ioi 0) := fun hc ↦ by
    rw [← image_univ, ← Ici_bot, ← closure_Ioi]
    exact image_closure_subset_closure_image hc
  have hleg : ∀ {h : ℝ≥0 → Z}, Continuous h → h '' Ioi 0 ⊆ (range e)ᶜ → ∀ {Y}, Y ∈ 𝒞 →
      (h '' Ioi 0 ∩ Y).Nonempty → range h ⊆ closure Y := fun hc h3 Y hY hYh ↦
    (hlim hc).trans (closure_mono (subset_of_mem_of_inter_nonempty hd ho
      (isPreconnected_Ioi.image _ hc.continuousOn) (hU ▸ h3) hY hYh))
  have hcl : ∀ {Y}, Y ∈ 𝒞 → ∀ y ∈ closure Y, y ∉ range e → y ∈ Y := fun {Y} hY y hy hye ↦ by
    obtain ⟨Y', hY', hy'⟩ := hU.ge hye
    rwa [← hd.elim hY' hY (not_disjoint_iff_nonempty_inter.2
      (mem_closure_iff.1 hy Y' (ho Y' hY') hy'))]
  have hop : ∀ {Y}, Y ∈ 𝒞 → IsOpen (closure Y) := fun {Y} hY ↦ isOpen_iff_mem_nhds.2 fun y hy ↦ by
    by_cases hye : y ∈ range e
    · obtain ⟨a, rfl⟩ := hye
      obtain ⟨h, h1, h2, h3⟩ := he.exists_halfArc a
      refine Filter.mem_of_superset (h1.isOpen_range.mem_nhds ⟨0, h2⟩)
        (hleg h1.continuous h3 hY ?_)
      obtain ⟨_, ⟨t, rfl⟩, hty⟩ := mem_closure_iff.1 hy _ h1.isOpen_range ⟨0, h2⟩
      refine ⟨h t, mem_image_of_mem h (mem_Ioi.2 (pos_iff_ne_zero.2 ?_)), hty⟩
      rintro rfl
      exact hU.subset (mem_sUnion_of_mem hty hY) ⟨a, h2.symm⟩
    · exact Filter.mem_of_superset ((ho Y hY).mem_nhds (hcl hY y hy hye)) subset_closure
  obtain ⟨Y, hY, hxY⟩ : ∃ Y ∈ 𝒞, x ∈ closure Y := by
    by_cases hx : x ∈ range e
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨h, h1, h2, h3⟩ := he.exists_halfArc a
      have h4 : h 1 ∈ h '' Ioi 0 := mem_image_of_mem h (mem_Ioi.2 one_pos)
      obtain ⟨Y, hY, hy⟩ := hU.ge (h3 h4)
      exact ⟨Y, hY, hleg h1.continuous h3 hY ⟨_, h4, hy⟩ ⟨0, h2⟩⟩
    · obtain ⟨Y, hY, hy⟩ := hU.ge hx
      exact ⟨Y, hY, subset_closure hy⟩
  refine ⟨Y, Subset.antisymm (IsClopen.connectedComponent_subset ⟨isClosed_closure, hop hY⟩ hxY)
    (IsPreconnected.subset_connectedComponent (IsPreconnected.closure ?_) hxY), hop hY,
    Subset.antisymm (fun y hy ↦ hcl hY y hy.1 hy.2) fun y hy ↦
      ⟨subset_closure hy, hU.subset (mem_sUnion_of_mem hy hY)⟩, (hC Y hY).2⟩
  rcases (hC Y hY).2 with ⟨χ, hχ, rfl⟩ | ⟨γ, hγ, rfl⟩
  exacts [isPreconnected_range hχ.continuous, isPreconnected_range hγ.continuous]

/-- A compact curve has finitely many components. -/
theorem IsCurve.finite_connectedComponents (he : IsCurve e) :
    Finite (ConnectedComponents Z) := by
  have : DiscreteTopology (ConnectedComponents Z) := discreteTopology_iff_isOpen_singleton.2 <| by
    refine ConnectedComponents.surjective_coe.forall.2 fun x ↦ ?_
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    obtain ⟨Y, h1, h2, -⟩ := he.exists_connectedComponent_eq x
    exact h1 ▸ h2
  exact finite_of_compact_of_discrete

/-- **The ends of a compact curve come in pairs.** -/
theorem IsCurve.exists_other_end [Finite E] (he : IsCurve e) (hi : Function.Injective e) (a : E) :
    ∃ a' ≠ a, ∀ x, (e x : ConnectedComponents Z) = e a ↔ x = a ∨ x = a' := by
  obtain ⟨Y, h1, h2, h3, ⟨χ, hχ, rfl⟩ | ⟨γ, hγ, rfl⟩⟩ := he.exists_connectedComponent_eq (e a)
  swap
  · have : e a ∈ range γ := by
      rw [← (isCompact_range hγ.continuous).isClosed.closure_eq, ← h1]
      exact mem_connectedComponent
    exact absurd (mem_range_self a) (h3.superset this).2
  have hχ' : ∀ t, χ t ∈ closure (range χ) \ range e := fun t ↦ h3.superset (mem_range_self t)
  have hsurj : range (fun t ↦ (⟨χ t, hχ' t⟩ : ↥(closure (range χ) \ range e))) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨t, ht⟩ := h3.subset y.2
    exact ⟨t, Subtype.ext ht⟩
  obtain ⟨γ, hγ, hγr, h0, h01, hγe, hinj⟩ := exists_continuous_unitInterval_of_isOpenEmbedding_diff
    isClosed_closure.isCompact ((finite_range e).subset inter_subset_right)
    (fun m hm ↦ by rw [h3]; exact hm.1) (χ := fun t ↦ ⟨χ t, hχ' t⟩)
    ⟨hχ.isEmbedding.codRestrict _ _, hsurj ▸ isOpen_univ⟩ hsurj
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨x₁, hx₁⟩ := h01
  have hne : x₀ ≠ x₁ := by
    rintro rfl
    -- a closed curve stays connected without a point of the half-open arc
    obtain ⟨h, hh1, hh2, hh3⟩ := he.exists_halfArc x₀
    have hsub : range h ⊆ range γ := by
      rw [hγr, ← h1, connectedComponent_eq (h1 ▸ hγr ▸ hx₀ ▸ mem_range_self 0 :
        e x₀ ∈ connectedComponent (e a))]
      exact (isPreconnected_range hh1.continuous).subset_connectedComponent ⟨0, hh2⟩
    obtain ⟨t₀, ht₀⟩ := hsub (mem_range_self 1)
    have hp : γ t₀ ∉ range e := ht₀ ▸ hh3 (mem_image_of_mem h (mem_Ioi.2 one_pos))
    have ht0 : t₀ ≠ 0 := fun h ↦ hp ⟨x₀, by rw [h, hx₀]⟩
    have ht1 : t₀ ≠ 1 := fun h ↦ hp ⟨x₀, by rw [h, hx₁]⟩
    have hS : IsPreconnected (γ '' Iio t₀ ∪ γ '' Ioi t₀) := IsPreconnected.union (e x₀)
      ⟨0, unitInterval.pos_iff_ne_zero.2 ht0, hx₀.symm⟩
      ⟨1, unitInterval.lt_one_iff_ne_one.2 ht1, hx₁.symm⟩
      (isPreconnected_Iio.image _ hγ.continuousOn) (isPreconnected_Ioi.image _ hγ.continuousOn)
    have hmem : ∀ t, γ t ≠ h 1 → γ t ∈ γ '' Iio t₀ ∪ γ '' Ioi t₀ := fun t ht ↦ by
      rcases lt_trichotomy t t₀ with h | rfl | h
      exacts [.inl ⟨t, h, rfl⟩, absurd ht₀ ht, .inr ⟨t, h, rfl⟩]
    have hcl : IsClosed (h '' Iic 1) := by
      rw [← Icc_bot]
      exact (isCompact_Icc.image hh1.continuous).isClosed
    obtain ⟨t₂, ht₂⟩ := hsub (mem_range_self 2)
    have h12 : ∀ s ≤ 1, h s ≠ h 2 := fun s hs hs' ↦ by
      rw [hh1.injective hs'] at hs
      exact absurd hs (by norm_num)
    have hcov : γ '' Iio t₀ ∪ γ '' Ioi t₀ ⊆ h '' Iio 1 ∪ (h '' Iic 1)ᶜ := fun y hy ↦ by
      refine or_iff_not_imp_right.2 fun hy' ↦ ?_
      obtain ⟨s, hs, rfl⟩ := not_not.1 hy'
      refine mem_image_of_mem h (mem_Iio.2 (lt_of_le_of_ne hs ?_))
      rintro rfl
      obtain ⟨t, ht, htt⟩ : ∃ t ≠ t₀, γ t = γ t₀ := by
        rw [← ht₀] at hy
        rcases hy with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
        exacts [⟨t, ne_of_lt ht, h⟩, ⟨t, ne_of_gt ht, h⟩]
      rcases hinj t t₀ htt with h | h | h
      exacts [ht h, ht1 h.2, ht0 h.2]
    obtain ⟨_, -, ⟨s, hs, rfl⟩, hs'⟩ := hS (h '' Iio 1) (h '' Iic 1)ᶜ (hh1.isOpenMap _ isOpen_Iio)
      hcl.isOpen_compl hcov ⟨h 0, .inl ⟨0, unitInterval.pos_iff_ne_zero.2 ht0, hx₀.symm.trans
        hh2.symm⟩, mem_image_of_mem h (mem_Iio.2 one_pos)⟩ ⟨h 2, ht₂ ▸ hmem t₂
        (ht₂ ▸ (h12 1 le_rfl).symm), fun ⟨s, hs, hs'⟩ ↦ h12 s hs hs'⟩
    exact hs' (mem_image_of_mem h (mem_Iic.2 (le_of_lt hs)))
  have hiff : ∀ x, (e x : ConnectedComponents Z) = e a ↔ x = x₀ ∨ x = x₁ := fun x ↦ by
    rw [ConnectedComponents.coe_eq_coe', h1, ← hγr]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      by_cases ht0 : t = 0
      · exact .inl (hi (by rw [← ht, ht0, hx₀]))
      · by_cases ht1 : t = 1
        · exact .inr (hi (by rw [← ht, ht1, hx₁]))
        · exact absurd ⟨x, ht.symm⟩ (hγe t ht0 ht1)
    · rintro (rfl | rfl)
      exacts [⟨0, hx₀.symm⟩, ⟨1, hx₁.symm⟩]
  rcases (hiff a).1 rfl with rfl | rfl
  · exact ⟨x₁, hne.symm, hiff⟩
  · exact ⟨x₀, hne, fun x ↦ (hiff x).trans or_comm⟩

end OpenArc
