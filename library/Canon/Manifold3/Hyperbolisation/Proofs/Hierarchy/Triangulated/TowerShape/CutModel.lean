/-
Two ways of cutting a compact space along the same set agree.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Hausdorff

/-!
# Cuts are determined by their models

Let two maps of compact spaces onto one space be injective off a set `R`, with dense preimages
of its complement and with two points over each point of `R`.  If near each point of the first
space the complement of the preimage of `R` is connected, the points over one point of the
complement define a homeomorphism of the two spaces over the third.  So a space cut along `R` is
known once some model of it is.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsCutMap g R`: `g` is onto, two to one over `R` and one to one
  elsewhere.
* `Manifold3.Hyperbolisation.IsCutMap.comp`: cutting in two steps.
* `Manifold3.Hyperbolisation.exists_homeomorph_of_cut`: the homeomorphism.
* `Manifold3.Hyperbolisation.connectedComponent_eq_image_sigma`: the components of a space that
  is modelled on a disjoint union of connected spaces.

This file contains an auxiliary definition and lemmas only.
-/

open Set Function Topology Filter

namespace Manifold3.Hyperbolisation

/-- The map is continuous and onto, one to one off `R` and two to one over it. -/
structure IsCutMap {M K : Type*} [TopologicalSpace M] [TopologicalSpace K] (g : M → K)
    (R : Set K) : Prop where
  continuous : Continuous g
  surjective : Surjective g
  injOn : InjOn g (g ⁻¹' Rᶜ)
  pair : ∀ r ∈ R, ∃ a b, a ≠ b ∧ g ⁻¹' {r} = {a, b}

variable {M P K : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace K]
  {g : M → K} {q : P → K} {R : Set K}

/-- The pairs over the same point off `R`. -/
private def offPairs (g : M → K) (q : P → K) (R : Set K) : Set (M × P) :=
  {z | g z.1 ∉ R ∧ q z.2 = g z.1}

/-- Limits of pairs over one point are pairs over one point. -/
private theorem eq_of_mem_closure_offPairs [T2Space K] (hg : Continuous g) (hq : Continuous q)
    {z : M × P} (hz : z ∈ closure (offPairs g q R)) : q z.2 = g z.1 :=
  closure_minimal (fun _ h => h.2)
    (isClosed_eq (hq.comp continuous_snd) (hg.comp continuous_fst)) hz

/-- A point with connected neighbourhoods off `R` is paired with one point at most. -/
private theorem snd_eq_of_mem_closure_offPairs [T2Space K] [T2Space P] [CompactSpace P]
    (hg : Continuous g) (hq : Continuous q) (hqs : Surjective q) (hqi : InjOn q (q ⁻¹' Rᶜ))
    (hloc : ∀ m, ∀ U ∈ 𝓝 m, ∃ V ∈ 𝓝 m, V ⊆ U ∧ IsPreconnected (V ∩ g ⁻¹' Rᶜ))
    (hq2 : ∀ r ∈ R, ∃ a b, a ≠ b ∧ q ⁻¹' {r} = {a, b}) {m : M} {y₀ y₁ : P}
    (h₀ : (m, y₀) ∈ closure (offPairs g q R)) (h₁ : (m, y₁) ∈ closure (offPairs g q R)) :
    y₀ = y₁ := by
  have e₀ : q y₀ = g m := eq_of_mem_closure_offPairs hg hq h₀
  have e₁ : q y₁ = g m := eq_of_mem_closure_offPairs hg hq h₁
  by_contra hne
  have hmR : g m ∈ R := by_contra fun h =>
    hne (hqi (show q y₀ ∉ R from e₀ ▸ h) (show q y₁ ∉ R from e₁ ▸ h) (e₀.trans e₁.symm))
  have hfib : q ⁻¹' {g m} ⊆ {y₀, y₁} := by
    obtain ⟨a, b, -, hab⟩ := hq2 _ hmR
    rw [hab]
    have m₀ : y₀ ∈ ({a, b} : Set P) := hab.le e₀
    have m₁ : y₁ ∈ ({a, b} : Set P) := hab.le e₁
    rcases m₀ with rfl | rfl <;> rcases m₁ with rfl | rfl
    · exact absurd rfl hne
    · exact subset_rfl
    · exact (Set.pair_comm _ _).le
    · exact absurd rfl hne
  obtain ⟨U₀, U₁, hU₀, hU₁, hy₀, hy₁, hd⟩ := t2_separation hne
  set Z := q '' (U₀ ∪ U₁)ᶜ
  have hZ : IsClosed Z := ((hU₀.union hU₁).isClosed_compl.isCompact.image hq).isClosed
  have hmZ : g m ∉ Z := by
    rintro ⟨y, hy, hye⟩
    rcases hfib hye with rfl | rfl
    exacts [hy (Or.inl hy₀), hy (Or.inr hy₁)]
  obtain ⟨V, hV, hVU, hVc⟩ := hloc m _
    ((hZ.isOpen_compl.preimage hg).mem_nhds (show g m ∉ Z from hmZ))
  have hpick : ∀ {U : Set P}, IsOpen U → ∀ {y}, y ∈ U → (m, y) ∈ closure (offPairs g q R) →
      ∃ n ∈ V, g n ∉ R ∧ ∃ z ∈ U, q z = g n := fun {U} hU {y} hy h => by
    obtain ⟨⟨n, z⟩, ⟨hn, hz⟩, hnR, hzn⟩ :=
      mem_closure_iff_nhds.1 h _ (prod_mem_nhds hV (hU.mem_nhds hy))
    exact ⟨n, hn, hnR, z, hz, hzn⟩
  obtain ⟨n₀, hn₀, hn₀R, z₀, hz₀, hzn₀⟩ := hpick hU₀ hy₀ h₀
  obtain ⟨n₁, hn₁, hn₁R, z₁, hz₁, hzn₁⟩ := hpick hU₁ hy₁ h₁
  have hcl : ∀ {U : Set P}, IsOpen U → IsClosed (g ⁻¹' (q '' Uᶜ)) := fun hU =>
    ((hU.isClosed_compl.isCompact.image hq).isClosed).preimage hg
  obtain ⟨n, hn, ⟨z, hz, hzn⟩, z', hz', hzn'⟩ := isPreconnected_closed_iff.1 hVc _ _ (hcl hU₁)
    (hcl hU₀) (fun n hn => by
      obtain ⟨z, hz⟩ := hqs (g n)
      by_cases h : z ∈ U₁
      · exact Or.inr ⟨z, disjoint_right.1 hd h, hz⟩
      · exact Or.inl ⟨z, h, hz⟩)
    ⟨n₀, ⟨hn₀, hn₀R⟩, z₀, disjoint_left.1 hd hz₀, hzn₀⟩
    ⟨n₁, ⟨hn₁, hn₁R⟩, z₁, disjoint_right.1 hd hz₁, hzn₁⟩
  obtain rfl : z = z' := hqi (show q z ∉ R from hzn ▸ hn.2) (show q z' ∉ R from hzn' ▸ hn.2)
    (hzn.trans hzn'.symm)
  exact hVU hn.1 ⟨z, fun h => h.elim hz' hz, hzn⟩

/-- **Cuts are determined by their models.** -/
theorem exists_homeomorph_of_cut [T2Space M] [CompactSpace M] [T2Space P] [CompactSpace P]
    [T2Space K] (hgc : IsCutMap g R) (hqc : IsCutMap q R)
    (hgd : Dense (g ⁻¹' Rᶜ)) (hqd : Dense (q ⁻¹' Rᶜ))
    (hloc : ∀ m, ∀ U ∈ 𝓝 m, ∃ V ∈ 𝓝 m, V ⊆ U ∧ IsPreconnected (V ∩ g ⁻¹' Rᶜ)) :
    ∃ Φ : M ≃ₜ P, ∀ m, q (Φ m) = g m := by
  obtain ⟨hg, hgs, hgi, hg2⟩ := hgc
  obtain ⟨hq, hqs, hqi, hq2⟩ := hqc
  set Γ := closure (offPairs g q R)
  have hΓ : CompactSpace Γ := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hpair : ∀ m y, g m ∉ R → q y = g m → (m, y) ∈ Γ := fun m y h e => subset_closure ⟨h, e⟩
  have hfst : Bijective fun z : Γ => z.1.1 := by
    refine ⟨fun z z' h => Subtype.ext (Prod.ext h ?_), fun m => ?_⟩
    · exact snd_eq_of_mem_closure_offPairs hg hq hqs hqi hloc hq2 z.2
        (show (z.1.1, z'.1.2) ∈ Γ by rw [show z.1.1 = z'.1.1 from h]; exact z'.2)
    · obtain ⟨z, hz, rfl⟩ : m ∈ Prod.fst '' Γ := by
        refine closure_minimal (fun n hn => ?_)
          (isClosed_closure.isCompact.image continuous_fst).isClosed (hgd m)
        obtain ⟨y, hy⟩ := hqs (g n)
        exact ⟨(n, y), hpair n y hn hy, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hsurj : Surjective fun z : Γ => z.1.2 := fun y => by
    obtain ⟨z, hz, rfl⟩ : y ∈ Prod.snd '' Γ := by
      refine closure_minimal (fun y hy => ?_)
        (isClosed_closure.isCompact.image continuous_snd).isClosed (hqd y)
      obtain ⟨m, hm⟩ := hgs (q y)
      exact ⟨(m, y), hpair m y (show g m ∉ R from hm.symm ▸ hy) hm.symm, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hsnd : Bijective fun z : Γ => z.1.2 := by
    refine ⟨fun z z' h => ?_, hsurj⟩
    by_contra hne
    have e : q z.1.2 = g z.1.1 := eq_of_mem_closure_offPairs hg hq z.2
    have e' : q z'.1.2 = g z'.1.1 := eq_of_mem_closure_offPairs hg hq z'.2
    have he : g z.1.1 = g z'.1.1 := by rw [← e, ← e', show z.1.2 = z'.1.2 from h]
    have hne' : z.1.1 ≠ z'.1.1 := fun h' => hne (hfst.1 h')
    by_cases hR : g z.1.1 ∈ R
    swap
    · exact hne' (hgi hR (show g z'.1.1 ∉ R from he ▸ hR) he)
    obtain ⟨a, b, hab, hq'⟩ := hq2 _ hR
    obtain ⟨y, hy, hyz⟩ : ∃ y, q y = g z.1.1 ∧ y ≠ z.1.2 := by
      by_cases ha : a = z.1.2
      · exact ⟨b, hq'.ge (Or.inr rfl), fun h' => hab (ha.trans h'.symm)⟩
      · exact ⟨a, hq'.ge (Or.inl rfl), ha⟩
    obtain ⟨w, rfl⟩ := hsurj y
    have ew : g w.1.1 = g z.1.1 := (eq_of_mem_closure_offPairs hg hq w.2).symm.trans hy
    obtain ⟨c, d, -, hg'⟩ := hg2 _ hR
    have hz : z.1.1 ∈ ({c, d} : Set M) := hg'.le rfl
    have hz' : z'.1.1 ∈ ({c, d} : Set M) := hg'.le he.symm
    have hw : w.1.1 ∈ ({c, d} : Set M) := hg'.le ew
    rcases (show w.1.1 = z.1.1 ∨ w.1.1 = z'.1.1 by
      rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;> rcases hw with hw | hw <;>
        simp_all) with h' | h'
    · exact hyz (by rw [hfst.1 h'])
    · exact hyz ((congrArg (fun u : Γ => u.1.2) (hfst.1 h')).trans h.symm)
  let e₁ : Γ ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hfst)
    (continuous_fst.comp continuous_subtype_val)
  let e₂ : Γ ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hsnd)
    (continuous_snd.comp continuous_subtype_val)
  refine ⟨e₁.symm.trans e₂, fun m => ?_⟩
  obtain ⟨z, rfl⟩ := e₁.surjective m
  rw [Homeomorph.trans_apply, e₁.symm_apply_apply]
  exact eq_of_mem_closure_offPairs hg hq z.2

/-- Cutting first along `R₀` and then along the preimage of a set apart from it is cutting along
both. -/
theorem IsCutMap.comp {N : Type*} [TopologicalSpace N] {f : N → M} {R₀ R₁ : Set K}
    (hf : IsCutMap f (g ⁻¹' R₁)) (hg : IsCutMap g R₀) (hd : Disjoint R₀ R₁) :
    IsCutMap (g ∘ f) (R₀ ∪ R₁) where
  continuous := hg.continuous.comp hf.continuous
  surjective := hg.surjective.comp hf.surjective
  injOn := fun x hx y hy h => hf.injOn (fun h' => hx (Or.inr h')) (fun h' => hy (Or.inr h'))
    (hg.injOn (fun h' => hx (Or.inl h')) (fun h' => hy (Or.inl h')) h)
  pair := by
    rintro r (hr | hr)
    · obtain ⟨a, b, hab, hfib⟩ := hg.pair r hr
      have hone : ∀ c, g c = r → ∃ x, f ⁻¹' {c} = {x} := fun c hc => by
        obtain ⟨x, rfl⟩ := hf.surjective c
        have hx : f x ∈ (g ⁻¹' R₁)ᶜ := fun h => disjoint_left.1 hd hr (hc ▸ h)
        exact ⟨x, Subset.antisymm (fun y hy => hf.injOn (show f y ∈ _ from hy.symm ▸ hx) hx hy)
          (singleton_subset_iff.2 rfl)⟩
      obtain ⟨x, hx⟩ := hone a (hfib.ge (Or.inl rfl))
      obtain ⟨y, hy⟩ := hone b (hfib.ge (Or.inr rfl))
      refine ⟨x, y, fun h => hab ?_, ?_⟩
      · rw [← show f x = a from hx.ge rfl, h]
        exact hy.ge rfl
      · rw [preimage_comp, hfib, ← union_singleton, preimage_union, hx, hy, union_comm,
          singleton_union]
    · have hr0 : r ∉ R₀ := disjoint_right.1 hd hr
      obtain ⟨c, rfl⟩ := hg.surjective r
      obtain ⟨a, b, hab, hfib⟩ := hf.pair c hr
      refine ⟨a, b, hab, ?_⟩
      rw [preimage_comp, ← hfib]
      congr 1
      exact Subset.antisymm (fun y hy => hg.injOn (show g y ∉ R₀ from hy.symm ▸ hr0) hr0 hy)
        (singleton_subset_iff.2 rfl)

/-- The components of a space modelled on a disjoint union of connected spaces are the images of
the parts. -/
theorem connectedComponent_eq_image_sigma {ι : Type*} {N : ι → Type*}
    [∀ i, TopologicalSpace (N i)] [∀ i, ConnectedSpace (N i)] (Φ : (Σ i, N i) ≃ₜ P) (i : ι)
    (x : N i) : connectedComponent (Φ ⟨i, x⟩) = Φ '' range (Sigma.mk i) := by
  have hopen : IsClopen (Φ '' range (Sigma.mk i : N i → Σ i, N i)) :=
    ⟨Φ.isClosedMap _ isClosed_range_sigmaMk, Φ.isOpenMap _ isOpen_range_sigmaMk⟩
  refine Subset.antisymm (hopen.connectedComponent_subset (mem_image_of_mem Φ (mem_range_self x)))
    ?_
  exact ((isPreconnected_range continuous_sigmaMk).image Φ
    Φ.continuous.continuousOn).subset_connectedComponent (mem_image_of_mem Φ (mem_range_self x))

end Manifold3.Hyperbolisation
