/-
Sheets that meet at a point are permuted by local homeomorphisms.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Fans of sheets

Finitely many disjoint sheets meet at a point, each connected near it, and each open in their union.
A local homeomorphism that carries the union to the union of another such fan carries sheets to
sheets, one to one.

## Main results

* `SimplePolyhedron.IsFan.exists_equiv`: the permutation of the sheets.
* `SimplePolyhedron.isFan_of_convex`: convex sheets.
-/

open Set Topology Filter

namespace SimplePolyhedron

variable {C C' ι ι' : Type*} [TopologicalSpace C] [TopologicalSpace C'] {c : C} {c' : C'}
  {A : ι → Set C} {A' : ι' → Set C'}

/-- The sets `A k` are sheets that meet at `c`. -/
structure IsFan (c : C) (A : ι → Set C) : Prop where
  mem_closure : ∀ k, c ∈ closure (A k)
  disjoint : ∀ k l y, y ∈ A k → y ∈ A l → k = l
  exists_isOpen : ∀ k, ∃ O, IsOpen O ∧ A k ⊆ O ∧ ∀ l, (O ∩ A l).Nonempty → k = l
  exists_isPreconnected : ∀ k, ∀ N ∈ 𝓝 c, ∃ S, IsPreconnected S ∧ S ⊆ A k ∩ N ∧
    ∀ᶠ y in 𝓝 c, y ∈ A k → y ∈ S

/-- A local homeomorphism carries each sheet into a sheet. -/
theorem IsFan.exists_eventually (h : IsFan c A) (h' : IsFan c' A') {φ : C → C'}
    {N : Set C} (hN : N ∈ 𝓝 c) (hφ : ContinuousOn φ N)
    (hA : ∀ᶠ y in 𝓝 c, ∀ k, y ∈ A k → ∃ l, φ y ∈ A' l) (k : ι) :
    ∃ l, ∀ᶠ y in 𝓝 c, y ∈ A k → φ y ∈ A' l := by
  obtain ⟨S, hS, hSA, hSN⟩ := h.exists_isPreconnected k _ (inter_mem hN hA)
  choose O hO hAO hOA using h'.exists_isOpen
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · obtain ⟨y, hy, hyA⟩ :=
      ((mem_closure_iff_frequently.1 (h.mem_closure k)).and_eventually hSN).exists
    exact absurd (hyA hy) (notMem_empty y)
  obtain ⟨l, hl⟩ := (hSA hy₀).2.2 k (hSA hy₀).1
  refine ⟨l, hSN.mono fun y hy hyk => ?_⟩
  have hpre : IsPreconnected (φ '' S) := hS.image φ (hφ.mono fun z hz => (hSA hz).2.1)
  have hsub : φ '' S ⊆ O l ∪ ⋃ l' ≠ l, O l' := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l', hl'⟩ := (hSA hz).2.2 k (hSA hz).1
    rcases eq_or_ne l' l with rfl | hne
    · exact Or.inl (hAO _ hl')
    · exact Or.inr (mem_biUnion hne (hAO _ hl'))
  have hemp : φ '' S ∩ (O l ∩ ⋃ l' ≠ l, O l') = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
    obtain ⟨l', hne, h3⟩ := mem_iUnion₂.1 h2
    obtain ⟨l'', hl''⟩ := (hSA hz).2.2 k (hSA hz).1
    exact hne ((hOA l' l'' ⟨_, h3, hl''⟩).trans (hOA l l'' ⟨_, h1, hl''⟩).symm)
  have hin : φ '' S ⊆ O l := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hpre _ _ (hO l)
      (isOpen_biUnion fun l' _ => hO l') hsub hemp).resolve_right fun hcon => ?_
    have h1 : φ y₀ ∈ φ '' S ∩ (O l ∩ ⋃ l' ≠ l, O l') :=
      ⟨⟨_, hy₀, rfl⟩, hAO _ hl, hcon ⟨_, hy₀, rfl⟩⟩
    exact notMem_empty _ (hemp ▸ h1)
  obtain ⟨l', hl'⟩ := (hSA (hy hyk)).2.2 k hyk
  exact hOA l l' ⟨_, hin ⟨_, hy hyk, rfl⟩, hl'⟩ ▸ hl'

/-- **A local homeomorphism permutes the sheets.** -/
theorem IsFan.exists_equiv (h : IsFan c A) (h' : IsFan c' A') (φ : OpenPartialHomeomorph C C')
    (hc : c ∈ φ.source) (hcc' : φ c = c')
    (hA : ∀ᶠ y in 𝓝 c, (∃ k, y ∈ A k) ↔ ∃ l, φ y ∈ A' l) :
    ∃ σ : ι ≃ ι', ∀ k, ∀ᶠ y in 𝓝 c, y ∈ A k → φ y ∈ A' (σ k) := by
  subst hcc'
  have hsymm : φ.symm (φ c) = c := φ.left_inv hc
  have hA' : ∀ᶠ z in 𝓝 (φ c), ∀ l, z ∈ A' l → ∃ k, φ.symm z ∈ A k := by
    have h1 : ∀ᶠ z in 𝓝 (φ c), (∃ k, φ.symm z ∈ A k) ↔ ∃ l, φ (φ.symm z) ∈ A' l :=
      (φ.tendsto_symm hc).eventually hA
    filter_upwards [h1, φ.open_target.mem_nhds (φ.map_source hc)] with z hz hzt l hl
    exact hz.2 ⟨l, (φ.right_inv hzt).symm ▸ hl⟩
  choose σ hσ using h.exists_eventually h' (φ.open_source.mem_nhds hc) φ.continuousOn
    (hA.mono fun y hy k hk => hy.1 ⟨k, hk⟩)
  have h2 : IsFan (φ.symm (φ c)) A := hsymm.symm ▸ h
  choose τ hτ using h'.exists_eventually h2 (φ.open_target.mem_nhds (φ.map_source hc))
    φ.continuousOn_symm hA'
  refine ⟨⟨σ, τ, fun k => ?_, fun l => ?_⟩, hσ⟩
  · have h3 : ∀ᶠ y in 𝓝 c, φ y ∈ A' (σ k) → y ∈ A (τ (σ k)) := by
      filter_upwards [(φ.continuousAt hc).eventually (hτ (σ k)), φ.open_source.mem_nhds hc]
        with y hy hys h4
      exact φ.left_inv hys ▸ hy h4
    obtain ⟨y, hy, h4, h5⟩ := ((mem_closure_iff_frequently.1 (h.mem_closure k)).and_eventually
      ((hσ k).and h3)).exists
    exact h.disjoint _ _ y (h5 (h4 hy)) hy
  · have h3 : ∀ᶠ z in 𝓝 (φ c), φ.symm z ∈ A (τ l) → z ∈ A' (σ (τ l)) := by
      filter_upwards [(φ.tendsto_symm hc).eventually (hσ (τ l)),
        φ.open_target.mem_nhds (φ.map_source hc)] with z hz hzt h4
      exact φ.right_inv hzt ▸ hz h4
    obtain ⟨z, hz, h4, h5⟩ := ((mem_closure_iff_frequently.1 (h'.mem_closure l)).and_eventually
      ((hτ l).and h3)).exists
    exact h'.disjoint _ _ z (h5 (h4 hz)) hz

/-- Disjoint convex sheets that meet at a point form a fan. -/
theorem isFan_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : Set E} {c : m}
    {A : ι → Set m} (hconv : ∀ k, Convex ℝ (Subtype.val '' A k)) (hc : ∀ k, c ∈ closure (A k))
    (hdisj : ∀ k l y, y ∈ A k → y ∈ A l → k = l)
    (hO : ∀ k, ∃ O, IsOpen O ∧ A k ⊆ O ∧ ∀ l, (O ∩ A l).Nonempty → k = l) : IsFan c A := by
  refine ⟨hc, hdisj, hO, fun k N hN => ?_⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨A k ∩ Metric.ball c δ, ?_, inter_subset_inter_right _ hδN, ?_⟩
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : Subtype.val '' (A k ∩ Metric.ball c δ) = Subtype.val '' A k ∩ Metric.ball (c : E) δ := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, hz'⟩
      · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
        exact ⟨z, ⟨hz, hz'⟩, rfl⟩
    rw [this]
    exact ((hconv k).inter (convex_ball _ _)).isPreconnected
  · filter_upwards [Metric.ball_mem_nhds c hδ] with y hy hyA using ⟨hyA, hy⟩

end SimplePolyhedron
