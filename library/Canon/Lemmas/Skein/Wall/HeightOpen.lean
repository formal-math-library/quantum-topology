/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallOpen
import Canon.Lemmas.Skein.Wall.WallChart

/-!
# Distinct heights on the wall is an open condition

In a smooth family of germs of tangles, let the wall points of the cores over one connected
component of the wall `W` have distinct heights at the time `u₀`.  If the cores cross the wall
transversally at that time, the same holds at the nearby times
(`Skein.KRel.IsTangleGermFamily.eventually_isCoreGood`).  Here this is proved under the weaker
hypothesis that every wall point at which a core is tangent to the wall is a point at which the
core is not horizontal: near such a point, at the nearby times, the height is injective along
the core, so that two wall points with the same height are the same point.

## Main results

* `Skein.KRel.IsTangleGermFamily.continuousAt_deriv_core_snd`: the derivative of the height
  along a core is continuous in the time and the parameter.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_eq_of_height_eq`: near a point at which a
  core is not horizontal, at the nearby times, the height is injective along the core.
* `Skein.KRel.IsTangleGermFamily.eventually_hasDistinctWallHeights`,
  `Skein.KRel.exists_pos_forall_hasDistinctWallHeights`: distinct heights on the wall at a
  time, with no horizontal tangency with the wall, give distinct heights at the nearby times.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The derivative of the height along a core of a family of germs of tangles is continuous in
the time and the parameter, at the interior parameters. -/
theorem IsTangleGermFamily.continuousAt_deriv_core_snd (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) {u s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun s' => (core (C q.1) (A q.1) k s').2) q.2)
      (u, s) := by
  set g : ℝ × ℝ → ℝ := fun q => (core (C q.1) (A q.1) k q.2).2 with hg_def
  have hg : ContDiffAt ℝ ∞ g (u, s) :=
    contMDiffAt_iff_contDiffAt.1 (hG.contMDiffAt_core k hs).snd
  have hfd : ContinuousAt (fderiv ℝ g) (u, s) := (hg.fderiv_right (m := 0) (by simp)).continuousAt
  have hg1 : ContDiffAt ℝ 1 g (u, s) := hg.of_le (by simp)
  have hev : ∀ᶠ q in 𝓝 (u, s), DifferentiableAt ℝ g q := by
    filter_upwards [hg1.eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  have heq : (fun q : ℝ × ℝ => deriv (fun s' => g (q.1, s')) q.2) =ᶠ[𝓝 (u, s)]
      fun q => fderiv ℝ g q (0, 1) := by
    filter_upwards [hev] with q hq
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hq.hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  exact (hfd.clm_apply continuousAt_const).congr heq.symm

/-- **The height near a point at which a core is not horizontal.**  Let the core of the
component `k` of a family of germs of tangles be not horizontal at the parameter `s` at the
time `u`.  Then at the times near `u` two points of the core with parameters near `s` and the
same height are the same. -/
theorem IsTangleGermFamily.exists_pos_forall_eq_of_height_eq (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) {u s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hd : deriv (fun s' => (core (C u) (A u) k s').2) s ≠ 0) :
    ∃ ε > 0, ∀ u' s₁ s₂ : ℝ, |u' - u| < ε → |s₁ - s| < ε → |s₂ - s| < ε →
      (core (C u') (A u') k s₁).2 = (core (C u') (A u') k s₂).2 → s₁ = s₂ := by
  have hne : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s),
      deriv (fun s' => (core (C q.1) (A q.1) k s').2) q.2 ≠ 0 :=
    (hG.continuousAt_deriv_core_snd k hs).eventually_ne hd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne
  have hbox : ∀ u' s' : ℝ, |u' - u| < ε → |s' - s| < ε →
      deriv (fun s'' => (core (C u') (A u') k s'').2) s' ≠ 0 := by
    intro u' s' hu' hs'
    refine hball (u', s') ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu' hs'
  have key : ∀ u' s₁ s₂ : ℝ, |u' - u| < ε → |s₁ - s| < ε → |s₂ - s| < ε →
      (core (C u') (A u') k s₁).2 = (core (C u') (A u') k s₂).2 → ¬s₁ < s₂ := by
    intro u' s₁ s₂ hu' hs₁ hs₂ hh hlt
    have hin : ∀ s' ∈ Icc s₁ s₂, |s' - s| < ε := fun s' hs' => by
      rw [abs_lt] at hs₁ hs₂ ⊢
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hcont : ContinuousOn (fun s' => (core (C u') (A u') k s').2) (Icc s₁ s₂) :=
      fun s' hs' => (differentiableAt_of_deriv_ne_zero
        (hbox u' s' hu' (hin s' hs'))).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt hcont hh
    exact hbox u' ξ hu' (hin ξ (Ioo_subset_Icc_self hξ)) hξ0
  refine ⟨ε, hε, fun u' s₁ s₂ hu' hs₁ hs₂ hh => ?_⟩
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact absurd h (key u' s₁ s₂ hu' hs₁ hs₂ hh)
  · exact h
  · exact absurd h (key u' s₂ s₁ hu' hs₂ hs₁ hh.symm)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- **Distinct heights on the wall is an open condition on the time.**  Let the wall points of
the cores of a family of germs of tangles over one component of the wall have distinct heights
at the time `u₀`, and let no core be horizontal at a wall point at which it is tangent to the
wall.  Then the wall points over one component of the wall have distinct heights at the nearby
times. -/
theorem IsTangleGermFamily.eventually_hasDistinctWallHeights (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hh : HasDistinctWallHeights W (C u₀) (A u₀))
    (hts : ∀ e ψ, IsWallChart o W e ψ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u₀) (A u₀) k s).1 ∈ e.source → e (core (C u₀) (A u₀) k s).1 0 = 0 →
      deriv (fun s' => e (core (C u₀) (A u₀) k s').1 0) s = 0 →
      deriv (fun s' => (core (C u₀) (A u₀) k s').2) s ≠ 0) :
    ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → HasDistinctWallHeights W (C u) (A u) := by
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
    have hhc : ContinuousOn h cube :=
      (continuous_snd.comp_continuousOn hc1).sub (continuous_snd.comp_continuousOn hc2)
    have hK₁ : IsClosed (cube ∩ Φ ⁻¹' R) := hΦ.preimage_isClosed_of_isClosed hcubec.isClosed hR
    have hK₀ : IsClosed ((cube ∩ Φ ⁻¹' R) ∩ h ⁻¹' {0}) :=
      (hhc.mono inter_subset_left).preimage_isClosed_of_isClosed hK₁ isClosed_singleton
    by_cases hq₀ : ((u₀, s₀, s₀') : ℝ × ℝ × ℝ) ∈ (cube ∩ Φ ⁻¹' R) ∩ h ⁻¹' {0}
    · -- the two parameters are one wall point at the time `u₀`
      obtain ⟨⟨-, hW₁, hW₂, hcomp⟩, hheight⟩ := hq₀
      have hW₁' : (core (C u₀) (A u₀) k s₀).1 ∈ W := hW₁
      have hdom : s₀ ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₀
      obtain ⟨rfl, hss⟩ := hh k k' s₀ hdom s₀' (Icc_subset_coreDom k' hs₀') hW₁ hW₂ hcomp
        (sub_eq_zero.1 hheight)
      obtain ⟨z, hz, hzk⟩ : ∃ z : ℤ, s₀' = s₀ + z ∧ (z = 0 ∨ k.isLeft) := by
        rcases hss with h | ⟨hk, z, hz⟩
        · exact ⟨0, by rw [Int.cast_zero, add_zero, h], Or.inl (Eq.refl 0)⟩
        · exact ⟨z, hz, Or.inr hk⟩
      obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW₁'
      have h00 : e (core (C u₀) (A u₀) k s₀).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW₁'
      have hint := hψ.mem_interior_coreDom hg₀ hdom hsrc
      -- near the wall point two wall points with the same height are the same
      obtain ⟨ε, hε, huniq⟩ : ∃ ε > 0, ∀ u' s₁ s₂ : ℝ, |u' - u₀| < ε → |s₁ - s₀| < ε →
          |s₂ - s₀| < ε → (core (C u') (A u') k s₁).1 ∈ W → (core (C u') (A u') k s₂).1 ∈ W →
          (core (C u') (A u') k s₁).2 = (core (C u') (A u') k s₂).2 → s₁ = s₂ := by
        by_cases hd : deriv (fun s' => e (core (C u₀) (A u₀) k s').1 0) s₀ = 0
        · obtain ⟨ε, hε, hu⟩ := hG.exists_pos_forall_eq_of_height_eq k hint
            (hts e ψ hψ k s₀ hdom hsrc h00 hd)
          exact ⟨ε, hε, fun u' s₁ s₂ hu' hs₁ hs₂ _ _ hheq => hu u' s₁ s₂ hu' hs₁ hs₂ hheq⟩
        · obtain ⟨ε, hε, hu⟩ := hψ.exists_pos_forall_eq_of_mem_wall hG k hint hsrc hd
          exact ⟨ε, hε, fun u' s₁ s₂ hu' hs₁ hs₂ hw₁ hw₂ _ => hu u' s₁ s₂ hu' hs₁ hs₂ hw₁ hw₂⟩
      have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (u₀, s₀, s₀'), |q.1 - u₀| < ε ∧ |q.2.1 - s₀| < ε ∧
          |q.2.2 - s₀'| < ε := by
        filter_upwards [Metric.ball_mem_nhds ((u₀, s₀, s₀') : ℝ × ℝ × ℝ) hε] with q hq
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          Real.dist_eq, max_lt_iff, max_lt_iff] at hq
        exact hq
      filter_upwards [hev] with q hq hu _ _ hW₁'' hW₂'' _ hheight'
      obtain ⟨hq1, hq2, hq3⟩ := hq
      have hper : SameParam k k (q.2.2 - z) q.2.2 := by
        refine ⟨Eq.refl k, ?_⟩
        rcases hzk with rfl | hk
        · exact Or.inl (by rw [Int.cast_zero, sub_zero])
        · exact Or.inr ⟨hk, z, by ring⟩
      have hcore : core (C q.1) (A q.1) k (q.2.2 - z) = core (C q.1) (A q.1) k q.2.2 :=
        hper.core_eq (hG.2.2 q.1 hu)
      have hW₃ : (core (C q.1) (A q.1) k (q.2.2 - z)).1 ∈ W := by
        rw [hcore]
        exact hW₂''
      have h3 : |q.2.2 - z - s₀| < ε := by
        have : q.2.2 - z - s₀ = q.2.2 - s₀' := by rw [hz]; ring
        rw [this]
        exact hq3
      have heq := huniq q.1 q.2.1 (q.2.2 - z) hq1 hq2 h3 hW₁'' hW₃ (by rw [hcore]; exact hheight')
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
  filter_upwards [hall] with u hu huI k k' s hs s' hs' hW₁ hW₂ hcomp hheight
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

/-- **Distinct heights on the wall is an open condition.**  In a family of germs of tangles, at
a time `u₀` of `[0, 1]` at which the wall points of the cores over one component of the wall
curve have distinct heights and no core is horizontal at a wall point at which it is tangent to
the wall, the wall points over one component of the wall have distinct heights at all times of
`[0, 1]` near `u₀`. -/
theorem exists_pos_forall_hasDistinctWallHeights (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) (hG : IsTangleGermFamily I X C A)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hh : HasDistinctWallHeights W (C u₀) (A u₀))
    (hts : ∀ e ψ, IsWallChart o W e ψ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u₀) (A u₀) k s).1 ∈ e.source → e (core (C u₀) (A u₀) k s).1 0 = 0 →
      deriv (fun s' => e (core (C u₀) (A u₀) k s').1 0) s = 0 →
      deriv (fun s' => (core (C u₀) (A u₀) k s').2) s ≠ 0) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| < δ → HasDistinctWallHeights W (C u) (A u) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hG.eventually_hasDistinctWallHeights hW.1 (hW.exists_isWallChart hE o) hu₀ hh hts)
  exact ⟨δ, hδ, fun u hu hlt => hball u (by rwa [Metric.mem_ball, Real.dist_eq]) hu⟩

end Skein.KRel
