/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.OutwardFlow

/-!
# Vectors that point out of a union across an interface

A space is covered by two closed parts, and a set in it consists of one set in each part, which
agree where the parts meet.  A vector that points out of both sets points out of their union, since
a short segment from one part to the other crosses the interface.

## Main results

* `Manifold.mem_interior_union_iff`: the interior of such a union.
* `Manifold.PointsOut.union`: vectors that point out of both sets.
-/

open Set Filter Topology
open scoped Manifold unitInterval

noncomputable section

namespace Manifold

variable {W₀ W₁ W : Type*} [TopologicalSpace W₀] [TopologicalSpace W₁] [TopologicalSpace W]
  {j₀ : W₀ → W} {j₁ : W₁ → W} {B₀ : Set W₀} {B₁ : Set W₁}

/-- **The interior of a union** of sets in two closed parts of a space, which agree where the parts
meet. -/
theorem mem_interior_union_iff (h₀ : IsClosedEmbedding j₀) (h₁ : IsClosedEmbedding j₁)
    (hU : range j₀ ∪ range j₁ = univ) (hb : ∀ p q, j₀ p = j₁ q → (p ∈ B₀ ↔ q ∈ B₁)) {w : W} :
    w ∈ interior (j₀ '' B₀ ∪ j₁ '' B₁) ↔
      (∀ p, j₀ p = w → p ∈ interior B₀) ∧ ∀ q, j₁ q = w → q ∈ interior B₁ := by
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro p rfl
      refine mem_interior.2 ⟨j₀ ⁻¹' interior (j₀ '' B₀ ∪ j₁ '' B₁), fun p' hp' => ?_,
        isOpen_interior.preimage h₀.continuous, h⟩
      rcases interior_subset hp' with ⟨p'', h', e⟩ | ⟨q, h', e⟩
      exacts [h₀.injective e ▸ h', (hb p' q e.symm).2 h']
    · rintro q rfl
      refine mem_interior.2 ⟨j₁ ⁻¹' interior (j₀ '' B₀ ∪ j₁ '' B₁), fun q' hq' => ?_,
        isOpen_interior.preimage h₁.continuous, h⟩
      rcases interior_subset hq' with ⟨p, h', e⟩ | ⟨q'', h', e⟩
      exacts [(hb p q' e).1 h', h₁.injective e ▸ h']
  · rintro ⟨hp, hq⟩
    refine mem_interior.2 ⟨(j₀ '' (interior B₀)ᶜ ∪ j₁ '' (interior B₁)ᶜ)ᶜ, fun y hy => ?_,
      ((h₀.isClosedMap _ isOpen_interior.isClosed_compl).union
        (h₁.isClosedMap _ isOpen_interior.isClosed_compl)).isOpen_compl, ?_⟩
    · rcases hU.superset (mem_univ y) with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨p, interior_subset (by_contra fun h => hy (Or.inl ⟨p, h, rfl⟩)), rfl⟩
      · exact Or.inr ⟨q, interior_subset (by_contra fun h => hy (Or.inr ⟨q, h, rfl⟩)), rfl⟩
    · rintro (⟨p, h, rfl⟩ | ⟨q, h, rfl⟩)
      exacts [h (hp p rfl), h (hq q rfl)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : W → E} {x : W} {v : E}

/-- Small steps of points of a closed part, if a vector points out there. -/
theorem exists_pointsOut_part (h₀ : IsClosedEmbedding j₀)
    (hv : ∀ p, j₀ p = x → PointsOut (φ ∘ j₀) B₀ p v) : ∃ ε > (0 : ℝ), ∃ O ∈ 𝓝 x, ∀ p p', j₀ p ∈ O →
      j₀ p' ∈ O → ∀ τ ∈ Ioo 0 ε, ‖φ (j₀ p') - φ (j₀ p) - τ • v‖ ≤ ε * τ → p' ∈ B₀ →
        p ∈ interior B₀ := by
  by_cases hx : x ∈ range j₀
  · obtain ⟨p₀, rfl⟩ := hx
    obtain ⟨ε, hε, h⟩ := hv p₀ rfl
    rw [nhds_prod_eq] at h
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.mem_prod_iff.1 h
    obtain ⟨O, hO, hO'⟩ := (h₀.isInducing.nhds_eq_comap p₀ ▸ inter_mem hU₁ hU₂ :
      U₁ ∩ U₂ ∈ comap j₀ (𝓝 (j₀ p₀)))
    exact ⟨ε, hε, O, hO, fun p p' hp hp' => hU (mk_mem_prod (hO' hp).1 (hO' hp').2)⟩
  · exact ⟨1, one_pos, (range j₀)ᶜ, h₀.isClosed_range.isOpen_compl.mem_nhds hx,
      fun p _ hp => (hp ⟨p, rfl⟩).elim⟩

/-- A short segment that ends in the set in one part starts in the interior of one of the sets. -/
theorem mem_interior_of_segment {ε : ℝ} {O : Set W} (h₀ : IsClosedEmbedding j₀)
    (h₁ : IsClosedEmbedding j₁) (hU : range j₀ ∪ range j₁ = univ)
    (hb : ∀ p q, j₀ p = j₁ q → (p ∈ B₀ ↔ q ∈ B₁))
    (H₀ : ∀ p p', j₀ p ∈ O → j₀ p' ∈ O → ∀ τ ∈ Ioo 0 ε,
      ‖φ (j₀ p') - φ (j₀ p) - τ • v‖ ≤ ε * τ → p' ∈ B₀ → p ∈ interior B₀)
    (H₁ : ∀ q q', j₁ q ∈ O → j₁ q' ∈ O → ∀ τ ∈ Ioo 0 ε,
      ‖φ (j₁ q') - φ (j₁ q) - τ • v‖ ≤ ε * τ → q' ∈ B₁ → q ∈ interior B₁) {γ : C(I, W)}
    (hγ : ∀ t, γ t ∈ O ∧ φ (γ t) = φ (γ 0) + (t : ℝ) • (φ (γ 1) - φ (γ 0))) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 ε) (h : ‖φ (γ 1) - φ (γ 0) - τ • v‖ ≤ ε * τ) (hγB : γ 1 ∈ j₀ '' B₀) :
    (∃ p ∈ interior B₀, j₀ p = γ 0) ∨ ∃ q ∈ interior B₁, j₁ q = γ 0 := by
  obtain ⟨p', hp', e'⟩ := hγB
  by_cases hr : γ 0 ∈ range j₀
  · obtain ⟨p, e⟩ := hr
    exact Or.inl ⟨p, H₀ p p' (e ▸ (hγ 0).1) (e' ▸ (hγ 1).1) τ hτ (by rwa [e, e']) hp', e⟩
  obtain ⟨q, e⟩ := (hU.superset (mem_univ (γ 0))).resolve_left hr
  obtain ⟨t, -, ⟨m₀, e₀⟩, m₁, e₁⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := I)) _ _
    (h₀.isClosed_range.preimage γ.continuous) (h₁.isClosed_range.preimage γ.continuous)
    (fun t _ => hU.superset (mem_univ (γ t))) ⟨1, trivial, p', e'⟩ ⟨0, trivial, q, e⟩
  -- the segment in two steps
  have step : ∀ {s : ℝ} {d : E}, 0 < s → s ≤ 1 → d = s • (φ (γ 1) - φ (γ 0)) →
      s * τ ∈ Ioo 0 ε ∧ ‖d - (s * τ) • v‖ ≤ ε * (s * τ) := by
    rintro s d hs hs' rfl
    refine ⟨⟨mul_pos hs hτ.1, (mul_le_of_le_one_left hτ.1.le hs').trans_lt hτ.2⟩, ?_⟩
    rw [mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * _ ≤ s * (ε * τ) := mul_le_mul_of_nonneg_left h hs.le
      _ = ε * (s * τ) := by ring
  have ht : t ≠ 0 := by
    rintro rfl
    exact hr ⟨m₀, e₀⟩
  have hm : m₁ ∈ B₁ := by
    refine (hb m₀ m₁ (e₀.trans e₁.symm)).1 ?_
    by_cases ht' : t = 1
    · obtain rfl := ht'
      rwa [h₀.injective (e₀.trans e'.symm)]
    · obtain ⟨hs, hs'⟩ := step (s := 1 - t) (d := φ (γ 1) - φ (γ t))
        (sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 ht')) (sub_le_self _ t.2.1) (by
          rw [(hγ t).2, sub_smul, one_smul]
          abel)
      exact interior_subset (H₀ m₀ p' (e₀ ▸ (hγ t).1) (e' ▸ (hγ 1).1) _ hs (by rwa [e₀, e']) hp')
  obtain ⟨hs, hs'⟩ := step (s := t) (d := φ (γ t) - φ (γ 0)) (unitInterval.pos_iff_ne_zero.2 ht)
    t.2.2 (by rw [(hγ t).2, add_sub_cancel_left])
  exact Or.inr ⟨q, H₁ q m₁ (e ▸ (hγ 0).1) (e₁ ▸ (hγ t).1) _ hs (by rwa [e, e₁]) hm, e⟩

/-- **A vector that points out of two sets** in closed parts of a space, which agree where the parts
meet, **points out of their union**, in coordinates with segments. -/
theorem PointsOut.union (h₀ : IsClosedEmbedding j₀) (h₁ : IsClosedEmbedding j₁)
    (hU : range j₀ ∪ range j₁ = univ) (hb : ∀ p q, j₀ p = j₁ q → (p ∈ B₀ ↔ q ∈ B₁))
    (hi : ∀ p q, j₀ p = j₁ q → (p ∈ interior B₀ ↔ q ∈ interior B₁))
    (hs : ∀ O ∈ 𝓝 x, ∀ᶠ q in 𝓝 (x, x), ∃ γ : C(I, W), γ 0 = q.1 ∧ γ 1 = q.2 ∧
      ∀ t, γ t ∈ O ∧ φ (γ t) = φ (γ 0) + (t : ℝ) • (φ (γ 1) - φ (γ 0)))
    (hv₀ : ∀ p, j₀ p = x → PointsOut (φ ∘ j₀) B₀ p v)
    (hv₁ : ∀ q, j₁ q = x → PointsOut (φ ∘ j₁) B₁ q v) : PointsOut φ (j₀ '' B₀ ∪ j₁ '' B₁) x v := by
  obtain ⟨ε₀, hε₀, O₀, hO₀, H₀⟩ := exists_pointsOut_part h₀ hv₀
  obtain ⟨ε₁, hε₁, O₁, hO₁, H₁⟩ := exists_pointsOut_part h₁ hv₁
  have hle : ∀ {τ}, τ ∈ Ioo 0 (min ε₀ ε₁) → τ ∈ Ioo 0 ε₀ ∧ τ ∈ Ioo 0 ε₁ ∧
      min ε₀ ε₁ * τ ≤ ε₀ * τ ∧ min ε₀ ε₁ * τ ≤ ε₁ * τ := fun {τ} hτ =>
    ⟨⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩, ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩,
      mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.1.le,
      mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.1.le⟩
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, (hs _ (inter_mem hO₀ hO₁)).mono fun q hq τ hτ h hqB => ?_⟩
  obtain ⟨γ, e, e', hγ⟩ := hq
  rw [← e, ← e'] at h
  rw [← e'] at hqB
  have H₀' : ∀ p p', j₀ p ∈ O₀ ∩ O₁ → j₀ p' ∈ O₀ ∩ O₁ → ∀ τ ∈ Ioo 0 (min ε₀ ε₁),
      ‖φ (j₀ p') - φ (j₀ p) - τ • v‖ ≤ min ε₀ ε₁ * τ → p' ∈ B₀ → p ∈ interior B₀ :=
    fun p p' hp hp' τ hτ h => H₀ p p' hp.1 hp'.1 τ (hle hτ).1 (h.trans (hle hτ).2.2.1)
  have H₁' : ∀ p p', j₁ p ∈ O₀ ∩ O₁ → j₁ p' ∈ O₀ ∩ O₁ → ∀ τ ∈ Ioo 0 (min ε₀ ε₁),
      ‖φ (j₁ p') - φ (j₁ p) - τ • v‖ ≤ min ε₀ ε₁ * τ → p' ∈ B₁ → p ∈ interior B₁ :=
    fun p p' hp hp' τ hτ h => H₁ p p' hp.2 hp'.2 τ (hle hτ).2.1 (h.trans (hle hτ).2.2.2)
  have hmem : (∃ p ∈ interior B₀, j₀ p = γ 0) ∨ ∃ q ∈ interior B₁, j₁ q = γ 0 := by
    rcases hqB with hqB | hqB
    · exact mem_interior_of_segment h₀ h₁ hU hb H₀' H₁' hγ hτ h hqB
    · exact (mem_interior_of_segment h₁ h₀ ((union_comm _ _).trans hU)
        (fun p q h => (hb q p h.symm).symm) H₁' H₀' hγ hτ h hqB).symm
  rw [← e, mem_interior_union_iff h₀ h₁ hU hb]
  rcases hmem with ⟨p, hp, ep⟩ | ⟨q, hq, eq⟩
  · exact ⟨fun p' h => by rwa [h₀.injective (h.trans ep.symm)],
      fun q h => (hi p q (ep.trans h.symm)).1 hp⟩
  · exact ⟨fun p h => (hi p q (h.trans eq.symm)).2 hq,
      fun q' h => by rwa [h₁.injective (h.trans eq.symm)]⟩

/-- Near a point the chart of a manifold with boundary has segments. -/
theorem exists_segment_extChartAt {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (x : M) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 (x, x), ∃ γ : C(I, M), γ 0 = q.1 ∧ γ 1 = q.2 ∧ ∀ t, γ t ∈ O ∧
      extChartAt (𝓡∂ n) x (γ t) = extChartAt (𝓡∂ n) x (γ 0) +
        (t : ℝ) • (extChartAt (𝓡∂ n) x (γ 1) - extChartAt (𝓡∂ n) x (γ 0)) := by
  set φ := extChartAt (𝓡∂ n) x
  have hT : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝[range (𝓡∂ n)] φ x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_))
    rwa [extChartAt_to_inv]
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  have hnear : ∀ᶠ q in 𝓝 x, q ∈ φ.source ∧ φ q ∈ Metric.ball (φ x) δ :=
    Filter.Eventually.and (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).eventually (Metric.ball_mem_nhds _ hδ))
  rw [nhds_prod_eq]
  filter_upwards [hnear.prod_mk hnear] with q hq
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := hq
  let l : I → EuclideanSpace ℝ (Fin n) := fun t => φ q.1 + (t : ℝ) • (φ q.2 - φ q.1)
  have hl : ∀ t, l t ∈ φ.target ∩ φ.symm ⁻¹' O := fun t => hδT <|
    ((convex_ball (φ x) δ).inter (𝓡∂ n).convex_range).add_smul_sub_mem
      ⟨h₁', extChartAt_target_subset_range x (φ.map_source h₁)⟩
      ⟨h₂', extChartAt_target_subset_range x (φ.map_source h₂)⟩ t.2
  have e : ∀ t, φ (φ.symm (l t)) = l t := fun t => φ.right_inv (hl t).1
  have e₀ : φ.symm (l 0) = q.1 := by simp [l, φ.left_inv h₁]
  have e₁ : φ.symm (l 1) = q.2 := by simp [l, φ.left_inv h₂]
  refine ⟨⟨fun t => φ.symm (l t), (continuousOn_extChartAt_symm x).comp_continuous (by fun_prop)
    fun t => (hl t).1⟩, e₀, e₁, fun t => ⟨(hl t).2, ?_⟩⟩
  simp only [ContinuousMap.coe_mk, e₀, e₁]
  exact e t

end Manifold

end
