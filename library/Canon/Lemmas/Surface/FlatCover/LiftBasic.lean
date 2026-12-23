/-
Natural maps, lifts over convex domains and compact sets in covering spaces with deck groups.
-/
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Surface.FlatCover.Natural
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Natural maps in covering spaces

For a covering map `p : X → S` and an atlas `C` of `S`, the lifted atlas consists of the charts
`e ∘ p` on open sets where this is one.  A map into `X` is natural for it exactly when it is
continuous and its projection is natural for `C`.

* `Surface.liftCharts`: the lifted atlas.
* `Surface.IsNatural.of_comp`, `Surface.IsNatural.comp`: the two directions.
* `IsQuotientCoveringMap.exists_lift_convex`, `exists_smul_eqOn`: lifts over convex sets.
* `IsQuotientCoveringMap.finite_smul_inter`: the deck group.
-/

open Complex Filter Topology Set

namespace Surface

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- The charts of a covering space which read as a chart of the base after projecting. -/
def liftCharts (p : X → S) (C : Set (OpenPartialHomeomorph S ℂ)) :
    Set (OpenPartialHomeomorph X ℂ) :=
  {E | ∃ e ∈ C, E.source ⊆ p ⁻¹' e.source ∧ EqOn E (e ∘ p) E.source}

variable {p : X → S} {C : Set (OpenPartialHomeomorph S ℂ)} {f : ℂ → X} {U : Set ℂ}

/-- A natural map for the lifted atlas projects to a natural map. -/
theorem IsNatural.comp (h : IsNatural (liftCharts p C) f U) : IsNatural C (p ∘ f) U := by
  intro z hz
  obtain ⟨E, ⟨e, he, hsub, heq⟩, σ, c, hs, hev⟩ := h z hz
  refine ⟨e, he, σ, c, hsub hs, hev.mono fun w hw => ⟨hsub hw.1, ?_⟩⟩
  exact (heq hw.1).symm.trans hw.2

/-- Near any point over the source of a chart of the base there is a lifted chart. -/
theorem exists_mem_liftCharts (hp : IsLocalHomeomorph p) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ C) {x : X} (hx : p x ∈ e.source) :
    ∃ E ∈ liftCharts p C, x ∈ E.source ∧ E.source ⊆ p ⁻¹' e.source ∧
      EqOn E (e ∘ p) E.source := by
  obtain ⟨φ, hxφ, hφ⟩ := hp x
  have hsrc : (φ.trans e).source ⊆ p ⁻¹' e.source := fun y hy => by
    simpa [hφ] using (OpenPartialHomeomorph.trans_source φ e ▸ hy).2
  have heq : EqOn (φ.trans e) (e ∘ p) (φ.trans e).source := fun y _ => by simp [hφ]
  refine ⟨φ.trans e, ⟨e, he, hsrc, heq⟩, ?_, hsrc, heq⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hxφ, by simpa [← hφ] using hx⟩

/-- A continuous map whose projection is natural is natural for the lifted atlas. -/
theorem IsNatural.of_comp (hp : IsLocalHomeomorph p) (hf : ContinuousOn f U)
    (h : IsNatural C (p ∘ f) U) : IsNatural (liftCharts p C) f U := by
  intro z hz
  obtain ⟨e, he, σ, c, hs, hev⟩ := h z hz
  obtain ⟨E, hE, hxE, -, heq⟩ := exists_mem_liftCharts hp he (x := f z) hs
  refine ⟨E, hE, σ, c, hxE, ?_⟩
  filter_upwards [(hf z hz).preimage_mem_nhdsWithin (E.open_source.mem_nhds hxE), hev] with w hw hw'
  exact ⟨hw, (heq hw).trans hw'.2⟩

/-- The lifted atlas has changes of the same kind as the atlas of the base. -/
theorem compatible_liftCharts (hp : Continuous p)
    (hC : ∀ e ∈ C, ∀ e' ∈ C, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c) :
    ∀ E ∈ liftCharts p C, ∀ E' ∈ liftCharts p C, ∀ x ∈ E.source ∩ E'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, E' w = ((σ : ℤ) : ℂ) * E w + c := by
  rintro E ⟨e, he, hsub, heq⟩ E' ⟨e', he', hsub', heq'⟩ x ⟨hx, hx'⟩
  obtain ⟨σ, c, h⟩ := hC e he e' he' (p x) ⟨hsub hx, hsub' hx'⟩
  refine ⟨σ, c, ?_⟩
  filter_upwards [E.open_source.mem_nhds hx, E'.open_source.mem_nhds hx',
    hp.continuousAt.eventually h] with w hw hw' hww
  rw [heq hw, heq' hw']
  exact hww

end Surface

namespace IsQuotientCoveringMap

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  {p : X → S}

/-- A map of a convex set lifts through a covering, with a prescribed value at one point. -/
theorem exists_lift_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : IsQuotientCoveringMap p G) {s : Set E} (hs : Convex ℝ s)
    (ho : IsOpen s) {f : E → S} (hf : ContinuousOn f s) {a : E} (ha : a ∈ s) {x : X}
    (hx : p x = f a) : ∃ L : E → X, ContinuousOn L s ∧ EqOn (p ∘ L) f s ∧ L a = x := by
  have : ContractibleSpace s := hs.contractibleSpace ⟨a, ha⟩
  have : LocallyPathConnectedSpace s := ho.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨s.domRestrict f, hf.domRestrict⟩ ⟨a, ha⟩ x hx
  classical
  refine ⟨fun z => if h : z ∈ s then F ⟨z, h⟩ else x, ?_, fun z hz => ?_, by simp [ha, hF0]⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext z
    simp [Set.domRestrict]
  · simpa [hz] using congrFun hF ⟨z, hz⟩

/-- Two lifts on a connected set differ by one deck transformation. -/
theorem exists_smul_eqOn {A : Type*} [TopologicalSpace A] (hp : IsQuotientCoveringMap p G)
    {s : Set A} (hs : IsPreconnected s) {L L' : A → X} (hL : ContinuousOn L s)
    (hL' : ContinuousOn L' s) (h : EqOn (p ∘ L) (p ∘ L') s) {a : A} (ha : a ∈ s) :
    ∃ γ : G, EqOn L' (fun z => γ • L z) s := by
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (h ha).symm
  have := hp.toContinuousConstSMul
  refine ⟨γ, hp.isCoveringMap.eqOn_of_comp_eqOn hs hL' (hL.const_smul γ) (fun z hz => ?_) ha
    hγ.symm⟩
  exact (h hz).symm.trans (hp.map_smul γ).symm

/-- Only finitely many deck transformations move a compact set onto a set meeting it. -/
theorem finite_smul_inter [T2Space S] (hp : IsQuotientCoveringMap p G) {K : Set X}
    (hK : IsCompact K) : {γ : G | ((γ • ·) '' K ∩ K).Nonempty}.Finite := by
  have hc := hp.toContinuousConstSMul
  have key : ∀ z : X × X, ∃ U ∈ 𝓝 z, {γ : G | ∃ w ∈ U, γ • w.1 = w.2}.Finite := by
    rintro ⟨a, b⟩
    by_cases hab : p a = p b
    · obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.1 hab.symm
      obtain ⟨U, hU, hd⟩ := hp.disjoint a
      refine ⟨U ×ˢ ((δ • ·) '' U), prod_mem_nhds hU ?_, (Set.finite_singleton δ).subset ?_⟩
      · rw [← show δ • a = b from hδ]
        exact (Homeomorph.smul δ).isOpenMap.image_mem_nhds hU
      · rintro γ ⟨⟨w, w'⟩, ⟨hw, u, hu, hwu⟩, h⟩
        have : (δ⁻¹ * γ) • w = u := by
          rw [mul_smul, show γ • w = w' from h, ← show δ • u = w' from hwu, inv_smul_smul]
        exact (inv_mul_eq_one.1 (hd _ ⟨u, ⟨w, hw, this⟩, hu⟩)).symm
    · obtain ⟨V, V', hVo, hV'o, haV, hbV', hVV⟩ := t2_separation hab
      refine ⟨(p ⁻¹' V) ×ˢ (p ⁻¹' V'), prod_mem_nhds
        ((hVo.preimage hp.continuous).mem_nhds haV) ((hV'o.preimage hp.continuous).mem_nhds hbV'),
        Set.finite_empty.subset ?_⟩
      rintro γ ⟨⟨w, w'⟩, ⟨hw, hw'⟩, h⟩
      refine (Set.disjoint_left.1 hVV hw ?_).elim
      rwa [show p w = p w' by rw [← show γ • w = w' from h, hp.map_smul]]
  choose U hU hfin using key
  obtain ⟨t, -, ht⟩ := (hK.prod hK).elim_nhds_subcover U fun z _ => hU z
  refine (t.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  rintro γ ⟨y, ⟨w, hw, rfl⟩, hy⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht (show (w, γ • w) ∈ K ×ˢ K from ⟨hw, hy⟩))
  exact mem_iUnion₂.2 ⟨z, hz, (w, γ • w), hwz, rfl⟩

/-- Compact sets of the base lift to compact sets, if the covering space is locally compact. -/
theorem exists_isCompact_image_superset [LocallyCompactSpace X] (hp : IsQuotientCoveringMap p G)
    {K : Set S} (hK : IsCompact K) : ∃ K' : Set X, IsCompact K' ∧ K ⊆ p '' K' := by
  choose x hx using hp.surjective
  choose N hN hNc using fun y => exists_compact_mem_nhds (x y)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => p '' N y) fun y _ => by
    simpa [hx] using hp.isCoveringMap.isOpenMap.image_mem_nhds (hNc y)
  refine ⟨⋃ y ∈ t, N y, t.finite_toSet.isCompact_biUnion fun y _ => hN y, fun z hz => ?_⟩
  simpa [image_iUnion] using ht hz

end IsQuotientCoveringMap
