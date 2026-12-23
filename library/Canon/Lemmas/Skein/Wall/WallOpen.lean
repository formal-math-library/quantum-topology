/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Good position with respect to a wall is an open condition

The cores of a germ of a tangle are in good position with respect to a wall `W` when they cross
`W × ℝ` transversally and their wall points over one connected component of `W` have distinct
heights (`Skein.KRel.IsCoreGood`).  In a smooth family of germs of tangles both conditions hold
at the times near a time at which they hold.

For transversality, a wall point of a core at a nearby time lies near a point of the core at the
given time; if that point is off the wall there is nothing to prove, and if it is a wall point
the derivative of the first coordinate in a wall chart, which is continuous in the time and the
parameter, does not vanish.  For the heights, two wall points over one component with the same
height at a nearby time lie near two such points at the given time, which are the same point of
the tangle; near a transverse wall point a core has only one wall point, so the two wall points
are the same.  In both cases the parameters are taken in the compact interval `[0, 1]`.

## Main results

* `Skein.KRel.SameParam.deriv_comp_core_eq`: the derivative of a function along a core is the
  same at two parameters which are the same point of the tangle.
* `Skein.KRel.IsTangleGermFamily.eventually_isCoreTransverse`,
  `Skein.KRel.IsTangleGermFamily.eventually_isCoreGood`: transversality and good position at a
  time of a family of germs of tangles hold at the nearby times.
* `Skein.KRel.exists_pos_forall_isCoreTransverse`, `Skein.KRel.exists_pos_forall_isCoreGood`:
  the same for a smooth family, with a real parameter, of maps which are germs of tangles for
  the parameters near `0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The derivative of a function along a core of a germ of a tangle is the same at two
parameters which are the same point of the tangle. -/
theorem SameParam.deriv_comp_core_eq {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s')
    (f : S × ℝ → ℝ) :
    deriv (fun t => f (core c a k t)) s = deriv (fun t => f (core c a k' t)) s' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · have hper : ∀ t : ℝ, core c a k t = core c a k (t + z) := fun t =>
      SameParam.core_eq hg ⟨Eq.refl k, Or.inr ⟨hk, z, Eq.refl _⟩⟩
    have h1 : (fun t => f (core c a k t)) = fun t => (fun t' => f (core c a k t')) (t + z) :=
      funext fun t => congrArg f (hper t)
    calc deriv (fun t => f (core c a k t)) s
        = deriv (fun t => (fun t' => f (core c a k t')) (t + z)) s := congrArg (deriv · s) h1
      _ = deriv (fun t' => f (core c a k t')) (s + z) :=
        deriv_comp_add_const (fun t' => f (core c a k t')) (z : ℝ) s

/-- **Transversality to the wall is an open condition on the time.**  If the cores of a family
of germs of tangles cross the wall transversally at the time `u₀`, they do at the nearby
times. -/
theorem IsTangleGermFamily.eventually_isCoreTransverse (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h0 : IsCoreTransverse o W (C u₀) (A u₀)) :
    ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → IsCoreTransverse o W (C u) (A u) := by
  have hg₀ := hG.2.2 u₀ hu₀
  -- near a time and a parameter in `[0, 1]`
  have hloc : ∀ k : Fin n ⊕ Fin m, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, s₀),
      z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ Icc (0 : ℝ) 1 → ∀ e ψ, IsWallChart o W e ψ →
        (core (C z.1) (A z.1) k z.2).1 ∈ e.source → e (core (C z.1) (A z.1) k z.2).1 0 = 0 →
        deriv (fun s' => e (core (C z.1) (A z.1) k s').1 0) z.2 ≠ 0 := by
    intro k s₀ hs₀
    have hdom : s₀ ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₀
    by_cases hW₀ : (core (C u₀) (A u₀) k s₀).1 ∈ W
    · -- near a wall point, which is transverse
      obtain ⟨e₀, ψ₀, hψ₀, hsrc₀⟩ := hchart _ hW₀
      have hint := hψ₀.mem_interior_coreDom hg₀ hdom hsrc₀
      have h00 : e₀ (core (C u₀) (A u₀) k s₀).1 0 = 0 := (hψ₀.mem_wall_iff _ hsrc₀).1 hW₀
      have hd := h0 e₀ ψ₀ hψ₀ k s₀ hdom hsrc₀ h00
      have hne : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀),
          deriv (fun s' => e₀ (core (C q.1) (A q.1) k s').1 0) q.2 ≠ 0 :=
        (hψ₀.continuousAt_deriv_chart_core_family hG k hint hsrc₀).eventually_ne hd
      have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), (core (C q.1) (A q.1) k q.2).1 ∈ e₀.source :=
        (continuous_fst.continuousAt.comp (hG.contMDiffAt_core k hint).continuousAt).eventually
          (e₀.open_source.mem_nhds hsrc₀)
      filter_upwards [hne, hmem] with z hz hzsrc hz1 hz2 e ψ hψ hsrc hwall
      have hzW : (core (C z.1) (A z.1) k z.2).1 ∈ W := (hψ.mem_wall_iff _ hsrc).2 hwall
      exact hψ₀.deriv_ne_zero_of_deriv_ne_zero hψ (hG.2.2 z.1 hz1) (Icc_subset_coreDom k hz2)
        hzsrc hsrc ((hψ₀.mem_wall_iff _ hzsrc).1 hzW) hz
    · -- near a point off the wall
      have hcont : ContinuousWithinAt (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1)
          (univ ×ˢ coreDom (n := n) (m := m) k) (u₀, s₀) :=
        continuous_fst.continuousAt.comp_continuousWithinAt
          (hG.continuousOn_core k (u₀, s₀) ⟨mem_univ _, hdom⟩)
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[univ ×ˢ coreDom (n := n) (m := m) k] (u₀, s₀),
          (core (C q.1) (A q.1) k q.2).1 ∈ Wᶜ :=
        hcont.eventually (hW.isOpen_compl.mem_nhds hW₀)
      filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz hz1 hz2 e ψ hψ hsrc hwall
      exact absurd ((hψ.mem_wall_iff _ hsrc).2 hwall)
        (hz ⟨mem_univ _, Icc_subset_coreDom k hz2⟩)
  -- the parameters in `[0, 1]` form a compact set
  have hall : ∀ᶠ u in 𝓝 u₀, ∀ k : Fin n ⊕ Fin m, ∀ s ∈ Icc (0 : ℝ) 1,
      u ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → ∀ e ψ, IsWallChart o W e ψ →
        (core (C u) (A u) k s).1 ∈ e.source → e (core (C u) (A u) k s).1 0 = 0 →
        deriv (fun s' => e (core (C u) (A u) k s').1 0) s ≠ 0 :=
    eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually (hloc k)
  filter_upwards [hall] with u hu huI e ψ hψ k s hs hsrc hwall
  have hg := hG.2.2 u huI
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k hs
  have hc : core (C u) (A u) k s = core (C u) (A u) k s₁ := hsame.core_eq hg
  rw [hsame.deriv_comp_core_eq hg fun x => e x.1 0]
  rw [hc] at hsrc hwall
  exact hu k s₁ hs₁ huI hs₁ e ψ hψ hsrc hwall

/-- **Good position with respect to the wall is an open condition on the time.**  If the cores
of a family of germs of tangles are in good position at the time `u₀`, they are at the nearby
times. -/
theorem IsTangleGermFamily.eventually_isCoreGood (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h0 : IsCoreGood o W (C u₀) (A u₀)) :
    ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → IsCoreGood o W (C u) (A u) := by
  have hg₀ := hG.2.2 u₀ hu₀
  -- near a time and two parameters in `[0, 1]`
  have hloc : ∀ k k' : Fin n ⊕ Fin m, ∀ p₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (u₀, p₀), z.1 ∈ Icc (0 : ℝ) 1 → z.2.1 ∈ Icc (0 : ℝ) 1 →
        z.2.2 ∈ Icc (0 : ℝ) 1 → (core (C z.1) (A z.1) k z.2.1).1 ∈ W →
        (core (C z.1) (A z.1) k' z.2.2).1 ∈ W →
        connectedComponentIn W (core (C z.1) (A z.1) k z.2.1).1 =
          connectedComponentIn W (core (C z.1) (A z.1) k' z.2.2).1 →
        (core (C z.1) (A z.1) k z.2.1).2 = (core (C z.1) (A z.1) k' z.2.2).2 →
        SameParam k k' z.2.1 z.2.2 := by
    rintro k k' ⟨s₀, s₀'⟩ ⟨hs₀, hs₀'⟩
    -- the closed set of the pairs of wall points over one component with the same height
    set cube : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hcube
    have hcubec : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hc1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => core (C q.1) (A q.1) k q.2.1) cube :=
      (hG.continuousOn_core k).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.1)).continuousOn fun q hq => ⟨mem_univ _, Icc_subset_coreDom k hq.2.1⟩
    have hc2 : ContinuousOn (fun q : ℝ × ℝ × ℝ => core (C q.1) (A q.1) k' q.2.2) cube :=
      (hG.continuousOn_core k').comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.2)).continuousOn fun q hq => ⟨mem_univ _, Icc_subset_coreDom k' hq.2.2⟩
    set Φ : ℝ × ℝ × ℝ → S × S := fun q =>
      ((core (C q.1) (A q.1) k q.2.1).1, (core (C q.1) (A q.1) k' q.2.2).1) with hΦ_def
    have hΦ : ContinuousOn Φ cube :=
      (continuous_fst.comp_continuousOn hc1).prodMk (continuous_fst.comp_continuousOn hc2)
    set R : Set (S × S) := {p | p.1 ∈ W ∧ p.2 ∈ W ∧
      connectedComponentIn W p.1 = connectedComponentIn W p.2} with hR_def
    have hR : IsClosed R := isClosed_setOf_connectedComponentIn_eq_of_isWallChart hW hchart
    set h : ℝ × ℝ × ℝ → ℝ := fun q =>
      (core (C q.1) (A q.1) k q.2.1).2 - (core (C q.1) (A q.1) k' q.2.2).2 with hh_def
    have hh : ContinuousOn h cube :=
      (continuous_snd.comp_continuousOn hc1).sub (continuous_snd.comp_continuousOn hc2)
    have hK₁ : IsClosed (cube ∩ Φ ⁻¹' R) := hΦ.preimage_isClosed_of_isClosed hcubec.isClosed hR
    have hK₀ : IsClosed ((cube ∩ Φ ⁻¹' R) ∩ h ⁻¹' {0}) :=
      (hh.mono inter_subset_left).preimage_isClosed_of_isClosed hK₁ isClosed_singleton
    by_cases hq₀ : ((u₀, s₀, s₀') : ℝ × ℝ × ℝ) ∈ (cube ∩ Φ ⁻¹' R) ∩ h ⁻¹' {0}
    · -- the two parameters are one wall point at the time `u₀`
      obtain ⟨⟨-, hW₁, hW₂, hcomp⟩, hheight⟩ := hq₀
      have hW₁' : (core (C u₀) (A u₀) k s₀).1 ∈ W := hW₁
      have hdom : s₀ ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₀
      obtain ⟨rfl, hss⟩ := h0.2 k k' s₀ hdom s₀' (Icc_subset_coreDom k' hs₀') hW₁ hW₂ hcomp
        (sub_eq_zero.1 hheight)
      obtain ⟨z, hz, hzk⟩ : ∃ z : ℤ, s₀' = s₀ + z ∧ (z = 0 ∨ k.isLeft) := by
        rcases hss with h | ⟨hk, z, hz⟩
        · exact ⟨0, by rw [Int.cast_zero, add_zero, h], Or.inl (Eq.refl 0)⟩
        · exact ⟨z, hz, Or.inr hk⟩
      obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW₁'
      have h00 : e (core (C u₀) (A u₀) k s₀).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW₁'
      have hd := h0.1 e ψ hψ k s₀ hdom hsrc h00
      obtain ⟨ε, hε, huniq⟩ := hψ.exists_pos_forall_eq_of_mem_wall hG k
        (hψ.mem_interior_coreDom hg₀ hdom hsrc) hsrc hd
      have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (u₀, s₀, s₀'), |q.1 - u₀| < ε ∧ |q.2.1 - s₀| < ε ∧
          |q.2.2 - s₀'| < ε := by
        filter_upwards [Metric.ball_mem_nhds ((u₀, s₀, s₀') : ℝ × ℝ × ℝ) hε] with q hq
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          Real.dist_eq, max_lt_iff, max_lt_iff] at hq
        exact hq
      filter_upwards [hev] with q hq hu _ _ hW₁'' hW₂'' _ _
      obtain ⟨hq1, hq2, hq3⟩ := hq
      have hper : SameParam k k (q.2.2 - z) q.2.2 := by
        refine ⟨Eq.refl k, ?_⟩
        rcases hzk with rfl | hk
        · exact Or.inl (by rw [Int.cast_zero, sub_zero])
        · exact Or.inr ⟨hk, z, by ring⟩
      have hW₃ : (core (C q.1) (A q.1) k (q.2.2 - z)).1 ∈ W := by
        rw [hper.core_eq (hG.2.2 q.1 hu)]
        exact hW₂''
      have h3 : |q.2.2 - z - s₀| < ε := by
        have : q.2.2 - z - s₀ = q.2.2 - s₀' := by rw [hz]; ring
        rw [this]
        exact hq3
      have heq := huniq q.1 q.2.1 (q.2.2 - z) hq1 hq2 h3 hW₁'' hW₃
      refine ⟨Eq.refl k, ?_⟩
      rcases hzk with rfl | hk
      · exact Or.inl (by rw [heq, Int.cast_zero, sub_zero])
      · exact Or.inr ⟨hk, z, by rw [heq]; ring⟩
    · -- no such pair of wall points nearby
      filter_upwards [hK₀.isOpen_compl.mem_nhds hq₀] with q hq hu hs hs' hW₁ hW₂ hcomp hheight
      exact absurd ⟨⟨⟨hu, hs, hs'⟩, hW₁, hW₂, hcomp⟩, sub_eq_zero.2 hheight⟩ hq
  -- the pairs of parameters in `[0, 1]` form a compact set
  have hall : ∀ᶠ u in 𝓝 u₀, ∀ k k' : Fin n ⊕ Fin m, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      u ∈ Icc (0 : ℝ) 1 → p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ Icc (0 : ℝ) 1 →
        (core (C u) (A u) k p.1).1 ∈ W → (core (C u) (A u) k' p.2).1 ∈ W →
        connectedComponentIn W (core (C u) (A u) k p.1).1 =
          connectedComponentIn W (core (C u) (A u) k' p.2).1 →
        (core (C u) (A u) k p.1).2 = (core (C u) (A u) k' p.2).2 → SameParam k k' p.1 p.2 :=
    eventually_all.2 fun k => eventually_all.2 fun k' =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (hloc k k')
  filter_upwards [hG.eventually_isCoreTransverse hW hchart hu₀ h0.1, hall] with u hutr hu huI
  refine ⟨hutr huI, fun k k' s hs s' hs' hW₁ hW₂ hcomp hheight => ?_⟩
  have hg := hG.2.2 u huI
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k hs
  obtain ⟨s₁', hs₁', hsame'⟩ := exists_mem_Icc_sameParam k' hs'
  have hc : core (C u) (A u) k s = core (C u) (A u) k s₁ := hsame.core_eq hg
  have hc' : core (C u) (A u) k' s' = core (C u) (A u) k' s₁' := hsame'.core_eq hg
  rw [hc] at hW₁
  rw [hc'] at hW₂
  rw [hc, hc'] at hcomp hheight
  exact (hsame.trans (hu k k' (s₁, s₁') ⟨hs₁, hs₁'⟩ huI hs₁ hs₁' hW₁ hW₂ hcomp hheight)).trans
    hsame'.symm

/-! ### Families with a real parameter near `0` -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A smooth family, with a real parameter, of maps which are germs of tangles for the
parameters `w` with `|w| < δ` is a family of germs of tangles in the time `u = 1 / 2 + w / δ`. -/
theorem isTangleGermFamily_of_abs_lt
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ w : ℝ, |w| < δ → IsTangleGerm I X (C w) (A w)) :
    IsTangleGermFamily I X (fun u => C (δ * (u - 1 / 2))) fun u => A (δ * (u - 1 / 2)) := by
  have hτ : ContDiff ℝ ∞ fun u : ℝ => δ * (u - 1 / 2) := by fun_prop
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (δ * (q.1 - 1 / 2), q.2) :=
    contMDiff_iff_contDiff.2 ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨fun i => (hC i).comp hφ, fun j => (hA j).comp hφ.contMDiffOn fun q hq =>
    ⟨mem_univ _, hq.2⟩, fun u hu => hg _ ?_⟩
  rw [abs_mul, abs_of_pos hδ]
  have h1 : |u - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  nlinarith

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A property of the germs of a family, with a real parameter, which holds at the times near
`1 / 2` of the family in the time `u = 1 / 2 + w / δ` holds for the parameters near `0`. -/
theorem exists_pos_forall_of_eventually_half {δ : ℝ} (hδ : 0 < δ)
    {P : (Fin n → ℝ × ℝ → S × ℝ) → (Fin m → ℝ × ℝ → S × ℝ) → Prop}
    (h : ∀ᶠ u in 𝓝 (1 / 2 : ℝ), u ∈ Icc (0 : ℝ) 1 →
      P (C (δ * (u - 1 / 2))) (A (δ * (u - 1 / 2)))) :
    ∃ ε > 0, ∀ w : ℝ, |w| < ε → P (C w) (A w) := by
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨δ * min η (1 / 2), mul_pos hδ (lt_min hη (by norm_num)), fun w hw => ?_⟩
  have hw' : |w / δ| < min η (1 / 2) := by
    rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, mul_comm]
    exact hw
  have hu : 1 / 2 + w / δ ∈ Metric.ball (1 / 2 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    exact hw'.trans_le (min_le_left _ _)
  have huI : 1 / 2 + w / δ ∈ Icc (0 : ℝ) 1 := by
    have h2 := abs_lt.1 (hw'.trans_le (min_le_right _ _))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hcalc : δ * (1 / 2 + w / δ - 1 / 2) = w := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hδ.ne']
  have h3 := hball _ hu huI
  rwa [hcalc] at h3

/-- **Transversality to the wall is an open condition.**  In a smooth one-parameter family of
maps which are germs of tangles for the parameters near `0`, the cores of the germs near one
whose cores cross the wall transversally cross the wall transversally. -/
theorem exists_pos_forall_isCoreTransverse (o : Manifold.Orientation I S) {W X : Set S}
    (hW : IsClosed W) (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ w : ℝ, |w| < δ → IsTangleGerm I X (C w) (A w))
    (h0 : IsCoreTransverse o W (C 0) (A 0)) :
    ∃ ε > 0, ∀ w : ℝ, |w| < ε → IsCoreTransverse o W (C w) (A w) := by
  refine exists_pos_forall_of_eventually_half hδ
    ((isTangleGermFamily_of_abs_lt hC hA hδ hg).eventually_isCoreTransverse hW hchart
      ⟨by norm_num, by norm_num⟩ ?_)
  rw [sub_self, mul_zero]
  exact h0

/-- **Good position with respect to the wall is an open condition.**  In a smooth one-parameter
family of maps which are germs of tangles for the parameters near `0`, the germs near one in
good position with respect to the wall are in good position. -/
theorem exists_pos_forall_isCoreGood (o : Manifold.Orientation I S) {W X : Set S}
    (hW : IsClosed W) (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ w : ℝ, |w| < δ → IsTangleGerm I X (C w) (A w))
    (h0 : IsCoreGood o W (C 0) (A 0)) :
    ∃ ε > 0, ∀ w : ℝ, |w| < ε → IsCoreGood o W (C w) (A w) := by
  refine exists_pos_forall_of_eventually_half hδ
    ((isTangleGermFamily_of_abs_lt hC hA hδ hg).eventually_isCoreGood hW hchart
      ⟨by norm_num, by norm_num⟩ ?_)
  rw [sub_self, mul_zero]
  exact h0

end Skein.KRel
