/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Skein.MullerPosition.NormalField

/-!
# Pieces of generic shadows free of double points

The double points of generic shadows of a germ of a tangle form a countable set, so every core
has a short interval of inner parameters over which there is no other point of the cores.

## Main results

* `Skein.KRel.IsGenericShadows.countable_doubleParams`: countably many double parameters.
* `Skein.KRel.IsGenericShadows.exists_free_interval`: the free interval.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- At an inner parameter a shadow is smooth. -/
theorem IsTangleGerm.contMDiffAt_coreShadow (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerDom k) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (coreShadow c a k) s :=
  (hg.contMDiffOn_coreShadow k).contMDiffAt
    (Filter.mem_of_superset ((isOpen_innerDom k).mem_nhds hs) (innerDom_subset k))

/-- A shadow over a closed core has period `1`. -/
theorem IsTangleGerm.coreShadow_add_int (hg : IsTangleGerm (𝓡∂ 2) X c a) {k : Fin n ⊕ Fin m}
    (hk : k.isLeft) (z : ℤ) (s : ℝ) : coreShadow c a k (s + z) = coreShadow c a k s := by
  rw [coreShadow, coreShadow, SameParam.core_eq hg (s := s + z) (s' := s)
    (show SameParam k k (s + z) s from ⟨Eq.refl k, Or.inr ⟨hk, -z, by simp⟩⟩)]

/-- A parameter over an inner point is inner. -/
theorem IsTangleGerm.mem_innerDom_of_eq (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {k k' : Fin n ⊕ Fin m} {s t : ℝ} (hs : s ∈ innerDom k)
    (ht : t ∈ coreDom (n := n) (m := m) k')
    (he : coreShadow c a k' t = coreShadow c a k s) : t ∈ innerDom k' := by
  rcases mem_innerDom_or_exists ht with h | ⟨j, b, rfl, rfl⟩
  · exact h
  · refine absurd ?_ (hg.notMem_boundary_of_mem_innerDom hs)
    rw [← he]
    refine TangleStack.mem_boundary_prod_real_iff.1
      ((hg.mem_boundary_iff j _ ht 0).2 ?_)
    cases b <;> simp [fromEnd]

/-- **Countably many double parameters.** -/
theorem IsGenericShadows.countable_doubleParams (hgen : IsGenericShadows c a)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (k : Fin n ⊕ Fin m) :
    {s ∈ innerDom k | ∃ k', ∃ t ∈ coreDom (n := n) (m := m) k',
      coreShadow c a k' t = coreShadow c a k s ∧ ¬SameParam k' k t s}.Countable := by
  set P : Fin n ⊕ Fin m → Set (ℝ × ℝ) := fun k' => {q | q.1 ∈ innerDom k ∧ q.2 ∈ innerDom k' ∧
    coreShadow c a k q.1 = coreShadow c a k' q.2 ∧ ¬SameParam k k' q.1 q.2} with hP
  have hPc : ∀ k', (P k').Countable := by
    intro k'
    have hiso : ∀ q ∈ P k', ({q} : Set (ℝ × ℝ)) ∈ 𝓝[P k'] q := by
      rintro ⟨s, t⟩ ⟨hs, ht, he, hne⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := Manifold.exists_nhds_eq_of_transversal
        ((hg.contMDiffAt_coreShadow hs).of_le (by simp))
        ((hg.contMDiffAt_coreShadow ht).of_le (by simp)) he (by
          rw [← shadowDeriv_eq_mfderiv hs, ← shadowDeriv_eq_mfderiv ht]
          exact hgen.transverse k k' s hs t ht he hne)
      filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hU hV), self_mem_nhdsWithin]
        with q hq hqP
      obtain ⟨h1, h2⟩ := hUV q.1 hq.1 q.2 hq.2 hqP.2.2.1
      exact Prod.ext h1 h2
    obtain ⟨T, -, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin hiso
    exact hTc.mono fun q hq => by
      obtain ⟨x, hx, rfl⟩ := mem_iUnion₂.1 (hT hq)
      exact hx
  refine ((countable_iUnion hPc).image Prod.fst).mono ?_
  rintro s ⟨hs, k', t, ht, he, hne⟩
  exact ⟨(s, t), mem_iUnion.2 ⟨k', hs, hg.mem_innerDom_of_eq hs ht he, he.symm,
    fun h => hne h.symm⟩, rfl⟩

/-- **A free interval on every core.**  Over a short interval of inner parameters of every core
there is no other point of the cores. -/
theorem IsGenericShadows.exists_free_interval [T2Space S] (hgen : IsGenericShadows c a)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (k : Fin n ⊕ Fin m) :
    ∃ α β : ℝ, 1 / 4 ≤ α ∧ α < β ∧ β ≤ 3 / 4 ∧ ∀ s ∈ Icc α β, ∀ k', ∀ t ∈ coreDom
      (n := n) (m := m) k', coreShadow c a k' t = coreShadow c a k s → SameParam k' k t s := by
  classical
  have hnc : ¬(Ioo (1 / 3 : ℝ) (2 / 3)).Countable := fun h => by
    rw [Cardinal.Real.Ioo_countable_iff] at h
    norm_num at h
  obtain ⟨s₀, hs₀, hs₀D⟩ := not_subset.1 fun h => hnc ((hgen.countable_doubleParams hg k).mono h)
  have hin : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), s ∈ innerDom (n := n) (m := m) k := by
    intro s hs
    cases k with
    | inl i => exact mem_univ s
    | inr j => exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs₀i : s₀ ∈ innerDom k := hin s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  -- near `s₀` nothing else lies over the core
  have hloc : ∀ k', ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 ((s₀, t) : ℝ × ℝ),
      q.2 ∈ coreDom (n := n) (m := m) k' → coreShadow c a k' q.2 = coreShadow c a k q.1 →
        SameParam k' k q.2 q.1 := by
    intro k' t ht01
    have ht : t ∈ coreDom (n := n) (m := m) k' := by
      cases k' with
      | inl i => exact mem_univ t
      | inr j => exact ht01
    by_cases he : coreShadow c a k' t = coreShadow c a k s₀
    · have hsame : SameParam k' k t s₀ := by
        by_contra hne
        exact hs₀D ⟨hs₀i, k', t, ht, he, hne⟩
      obtain rfl : k' = k := hsame.1
      obtain ⟨U, hU, hinj⟩ := Manifold.exists_nhds_injOn_of_mfderiv_ne_zero
        ((hg.contMDiffAt_coreShadow hs₀i).of_le (by simp)) fun h0 =>
          hgen.immersed k' s₀ (innerDom_subset k' hs₀i) (by
            rw [shadowDeriv_eq_mfderiv hs₀i, h0]
            rfl)
      obtain ⟨z, hz, hzk⟩ : ∃ z : ℤ, s₀ = t + z ∧ (z ≠ 0 → k'.isLeft) := by
        rcases hsame.2 with rfl | ⟨hl, z, hz⟩
        · exact ⟨0, by simp, fun h => absurd rfl h⟩
        · exact ⟨z, hz, fun _ => hl⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := ((s₀, t) : ℝ × ℝ)) hU,
        ((continuous_snd.add continuous_const).tendsto' ((s₀, t) : ℝ × ℝ) (t + z) rfl
          ).eventually (hz ▸ hU)] with q hq1 hq2 _ hqe
      by_cases hz0 : z = 0
      · subst hz0
        have hq2' : q.2 + ((0 : ℤ) : ℝ) ∈ U := hq2
        rw [Int.cast_zero, add_zero] at hq2'
        exact ⟨rfl, Or.inl (hinj hq2' hq1 hqe)⟩
      · rw [← hg.coreShadow_add_int (hzk hz0) z q.2] at hqe
        exact ⟨rfl, Or.inr ⟨hzk hz0, z, (hinj hq2 hq1 hqe).symm⟩⟩
    · have hc1 : ContinuousAt (coreShadow c a k) s₀ :=
        (hg.contMDiffAt_coreShadow hs₀i).continuousAt
      obtain ⟨A, B, hA, hB, hAm, hBm, hAB⟩ := t2_separation he
      have hev : ∀ᶠ r in 𝓝 t, r ∈ coreDom (n := n) (m := m) k' → coreShadow c a k' r ∈ A :=
        eventually_nhdsWithin_iff.1
          (((hg.contMDiffOn_coreShadow k').continuousOn t ht).eventually_mem (hA.mem_nhds hAm))
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := ((s₀, t) : ℝ × ℝ))
          (hc1.preimage_mem_nhds (hB.mem_nhds hBm)),
        (continuous_snd.tendsto ((s₀, t) : ℝ × ℝ)).eventually hev] with q hq1 hq2 hqd hqe
      have h1 : coreShadow c a k' q.2 ∈ A := hq2 hqd
      have h2 : coreShadow c a k q.1 ∈ B := hq1
      exact absurd (hqe ▸ h1) (disjoint_right.1 hAB h2)
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ k', ∀ t ∈ Icc (0 : ℝ) 1, t ∈ coreDom (n := n) (m := m) k' →
      coreShadow c a k' t = coreShadow c a k s → SameParam k' k t s := by
    refine Filter.eventually_all.2 fun k' => ?_
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => hloc k' t ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ : ℝ := min (ε / 2) (1 / 24) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hε) (by norm_num)
  have hρ' : ρ ≤ 1 / 24 := min_le_right _ _
  refine ⟨s₀ - ρ, s₀ + ρ, by linarith [hs₀.1], by linarith, by linarith [hs₀.2],
    fun s hs k' t ht he => ?_⟩
  have hd : dist s s₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    have : ρ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hs.1, hs.2]
  cases k' with
  | inr j => exact hball hd (Sum.inr j) t ht ht he
  | inl i =>
    have hfr : coreShadow c a (Sum.inl i) (Int.fract t) = coreShadow c a (Sum.inl i) t := by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hg.coreShadow_add_int (by rfl)]
    have h := hball hd (Sum.inl i) (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      (mem_univ _) (hfr.trans he)
    refine SameParam.trans ?_ h
    exact ⟨rfl, Or.inr ⟨rfl, -⌊t⌋, by simp [Int.fract, sub_eq_add_neg]⟩⟩

end Skein.KRel
