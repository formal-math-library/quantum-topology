/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallHeights

/-!
# Core points near a core point have nearby parameters

Let `(C u, A u)` be bands and arcs depending smoothly on the time `u`, germs of tangles at the
times of a set `T`, and let `P` be the core point of a parameter `(k₀, s₀)` at a time `u₀ ∈ T`.
At the times of `T` near `u₀`, every parameter whose core point is near `P` is the same point of
the tangle as a parameter near `s₀`.  This is compactness of `[0, 1]`, to which every parameter
is brought by the period of the closed cores, and the fact that the cores of the germ at the
time `u₀` are embedded and pairwise disjoint.

## Main results

* `Skein.KRel.continuousOn_core_of_contMDiff`: the cores depend continuously on the time and on
  the parameter in `[0, 1]`.
* `Skein.KRel.exists_nhds_forall_sameParam_of_core_mem`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-- The cores of jointly smooth bands and arcs depend continuously on the time and on the
parameter in `[0, 1]`. -/
theorem continuousOn_core_of_contMDiff
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (k : Fin n ⊕ Fin m) :
    ContinuousOn (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hι : Continuous fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)) := by fun_prop
  rcases k with i | j
  · exact ((hC i).continuous.comp hι).continuousOn
  · exact (hA j).continuousOn.comp hι.continuousOn fun q hq => ⟨mem_univ _, hq.2, mem_univ _⟩

/-- **Core points near a core point have nearby parameters.**  At the times of `T` near `u₀`, a
parameter whose core point is near the core point of `(k₀, s₀)` at the time `u₀` is the same
point of the tangle as a parameter near `s₀`. -/
theorem exists_nhds_forall_sameParam_of_core_mem [T2Space S]
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {T : Set ℝ} (hT : ∀ u ∈ T, IsTangleGerm I X (C u) (A u)) {u₀ : ℝ} (hu₀ : u₀ ∈ T)
    {k₀ : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k₀)
    {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 (u₀, s₀)) :
    ∃ δ > 0, ∃ U ∈ 𝓝 (core (C u₀) (A u₀) k₀ s₀), ∀ u ∈ T, |u - u₀| ≤ δ →
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∈ U →
      ∃ s', SameParam k k₀ s s' ∧ (u, s') ∈ N := by
  -- the claim for the parameters of `[0, 1]` of one component, by compactness
  have key : ∀ k : Fin n ⊕ Fin m,
      ∀ᶠ x : ℝ × (S × ℝ) in 𝓝 (u₀, core (C u₀) (A u₀) k₀ s₀), ∀ s ∈ Icc (0 : ℝ) 1,
        s ∈ Icc (0 : ℝ) 1 → core (C x.1) (A x.1) k s = x.2 →
          ∃ s', SameParam k k₀ s s' ∧ (x.1, s') ∈ N := by
    intro k
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hydom : y ∈ coreDom (n := n) (m := m) k := by
      rcases k with i | j
      · exact mem_univ _
      · exact hy
    by_cases hyP : core (C u₀) (A u₀) k y = core (C u₀) (A u₀) k₀ s₀
    · -- the parameter `y` is the point `(k₀, s₀)`: nearby parameters, shifted, are near `s₀`
      obtain ⟨d, hd, hsp⟩ : ∃ d : ℝ, s₀ = y + d ∧ ∀ s : ℝ, SameParam k k₀ s (s + d) := by
        obtain ⟨hk, h | ⟨hkl, z, h⟩⟩ := (hT u₀ hu₀).sameParam_of_core_eq hydom hs₀ hyP
        · exact ⟨0, by rw [add_zero, h], fun s => ⟨hk, Or.inl (add_zero s).symm⟩⟩
        · exact ⟨z, h, fun s => ⟨hk, Or.inr ⟨hkl, z, rfl⟩⟩⟩
      have hcont : Continuous fun z : (ℝ × (S × ℝ)) × ℝ => (z.1.1, z.2 + d) := by fun_prop
      have hN' : N ∈ 𝓝 (u₀, y + d) := hd ▸ hN
      have hev : ∀ᶠ z : (ℝ × (S × ℝ)) × ℝ in 𝓝 ((u₀, core (C u₀) (A u₀) k₀ s₀), y),
          (z.1.1, z.2 + d) ∈ N := hcont.continuousAt.preimage_mem_nhds hN'
      exact hev.mono fun z hz _ _ => ⟨z.2 + d, hsp z.2, hz⟩
    · -- the point of `y` is another point: nearby parameters have points away from `P`
      obtain ⟨O₁, O₂, hO₁, hO₂, hy₁, hP₂, hdisj⟩ := t2_separation hyP
      have hcore := continuousOn_core_of_contMDiff hC hA k (u₀, y) ⟨mem_univ _, hy⟩
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, y), q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 →
          core (C q.1) (A q.1) k q.2 ∈ O₁ :=
        eventually_nhdsWithin_iff.1 (hcore (hO₁.mem_nhds hy₁))
      have hc1 : Continuous fun z : (ℝ × (S × ℝ)) × ℝ => (z.1.1, z.2) := by fun_prop
      have hc2 : Continuous fun z : (ℝ × (S × ℝ)) × ℝ => z.1.2 := by fun_prop
      have h1' : ∀ᶠ z : (ℝ × (S × ℝ)) × ℝ in 𝓝 ((u₀, core (C u₀) (A u₀) k₀ s₀), y),
          (z.1.1, z.2) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 →
            core (C z.1.1) (A z.1.1) k z.2 ∈ O₁ :=
        (hc1.tendsto ((u₀, core (C u₀) (A u₀) k₀ s₀), y)).eventually h1
      have h2 : ∀ᶠ z : (ℝ × (S × ℝ)) × ℝ in 𝓝 ((u₀, core (C u₀) (A u₀) k₀ s₀), y),
          z.1.2 ∈ O₂ := hc2.continuousAt.preimage_mem_nhds (hO₂.mem_nhds hP₂)
      filter_upwards [h1', h2] with z hz1 hz2 hzI hzeq
      exact absurd (hzeq ▸ hz1 ⟨mem_univ _, hzI⟩) (Set.disjoint_right.1 hdisj hz2)
  -- all components at once; a time interval and a neighbourhood of the point
  have key' := eventually_all.2 key
  rw [nhds_prod_eq, eventually_prod_iff] at key'
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := key'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  refine ⟨ε / 2, half_pos hε, {q | pb q}, hpb, fun u hu hδ k s hs hU => ?_⟩
  have hpu : pa u := hball (by rw [Real.dist_eq]; linarith [half_lt_self hε])
  rcases k with i | j
  · -- a closed core: the parameter is brought to `[0, 1]` by the period
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hsame : SameParam (n := n) (m := m) (Sum.inl i) (Sum.inl i) s (Int.fract s) :=
      ⟨rfl, Or.inr ⟨rfl, -⌊s⌋, by rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]⟩⟩
    have hcore := SameParam.core_eq (hT u hu) hsame
    obtain ⟨s', ⟨hk, h⟩, hN'⟩ := hab hpu hU (Sum.inl i) (Int.fract s) hfr hfr hcore.symm
    refine ⟨s', ⟨hk, Or.inr ⟨rfl, ?_⟩⟩, hN'⟩
    rcases h with h | ⟨-, z, h⟩
    · exact ⟨-⌊s⌋, by rw [← h, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]⟩
    · exact ⟨z - ⌊s⌋, by rw [h, Int.cast_sub, ← Int.self_sub_floor]; ring⟩
  · exact hab hpu hU (Sum.inr j) s hs hs rfl

end Skein.KRel
