/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallFinite
import Canon.Lemmas.Skein.Wall.WallComponents
import Canon.Lemmas.Skein.Fibred.ThickeningFamily

/-!
# A uniform gap between the heights of the wall points of a family of germs

Let `(C u, A u)` be a smooth family of germs of tangles and `F` a closed set of times at which
the cores are in good position with respect to a wall `W`: they cross `W × ℝ` transversally and
their wall points over one connected component of `W` have distinct heights.  Then the heights
of two different wall points over one component of `W` differ by at least a constant `γ > 0`,
the same for all times of `F` in `[0, 1]`.  This is what makes thin bands about the cores have
distinct heights over the wall, for one width at all these times.

## Main results

* `Skein.KRel.IsTangleGermFamily.continuousOn_core`,
  `Skein.KRel.IsTangleGermFamily.contMDiffAt_core`: the cores of a family of germs depend
  continuously, and smoothly at interior parameters, on the time and the parameter.
* `Skein.KRel.IsWallChart.contDiffAt_chart_core_family`,
  `Skein.KRel.IsWallChart.continuousAt_deriv_chart_core_family`: the shadows of the cores read
  in a wall chart are smooth in the time and the parameter, and the derivative of their first
  coordinate along the core is continuous in both.
* `Skein.KRel.IsWallChart.exists_pos_forall_eq_of_mem_wall`: near a transverse wall point of a
  core, at the nearby times, the core has at most one wall point.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_le_abs_wallHeight_sub`: the uniform gap.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] in
/-- Being the same point of the tangle is transitive. -/
theorem SameParam.trans {k k' k'' : Fin n ⊕ Fin m} {s s' s'' : ℝ} (h : SameParam k k' s s')
    (h' : SameParam k' k'' s' s'') : SameParam k k'' s s'' := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨Eq.refl k, ?_⟩
  rcases h with rfl | ⟨hk, z, rfl⟩
  · exact h'
  · rcases h' with rfl | ⟨-, z', rfl⟩
    · exact Or.inr ⟨hk, z, Eq.refl _⟩
    · exact Or.inr ⟨hk, z + z', by push_cast; ring⟩

omit [TopologicalSpace S] in
/-- Every parameter of a core is the same point of the tangle as a parameter in `[0, 1]`. -/
theorem exists_mem_Icc_sameParam (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) : ∃ s₀ ∈ Icc (0 : ℝ) 1, SameParam k k s s₀ := by
  rcases k with i | j
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, Eq.refl _,
      Or.inr ⟨Eq.refl _, -⌊s⌋, ?_⟩⟩
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  · exact ⟨s, hs, SameParam.rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The cores of a family of germs of tangles depend continuously on the time and the
parameter. -/
theorem IsTangleGermFamily.continuousOn_core (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) :
    ContinuousOn (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2)
      (univ ×ˢ coreDom (n := n) (m := m) k) := by
  have hι : Continuous fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)) := by fun_prop
  rcases k with i | j
  · exact ((hG.1 i).continuous.comp hι).continuousOn
  · exact (hG.2.1 j).continuousOn.comp hι.continuousOn fun q hq =>
      ⟨mem_univ _, hq.2, mem_univ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The cores of a family of germs of tangles depend smoothly on the time and the parameter, at
the interior parameters. -/
theorem IsTangleGermFamily.contMDiffAt_core (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) {u s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) (u, s) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  rcases k with i | j
  · exact (hG.1 i).contMDiffAt.comp (u, s) hι.contMDiffAt
  · rw [coreDom_inr, interior_Icc] at hs
    have hnhds : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, s, (0 : ℝ)) :=
      prod_mem_nhds univ_mem (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem)
    exact ((hG.2.1 j).contMDiffAt hnhds).comp (u, s) hι.contMDiffAt

variable {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The shadows of the cores of a family of germs of tangles, read in the base chart of a wall
chart, are smooth in the time and the parameter. -/
theorem IsWallChart.contDiffAt_chart_core_family (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u) (A u) k s).1 ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e (core (C q.1) (A q.1) k q.2).1) (u, s) :=
  hψ.isFibreChart.contDiffAt_chart_proj_comp (hG.contMDiffAt_core k hs)
    (isInteriorPoint_prod_real_iff.2 (hψ.isInteriorPoint hsrc)) hsrc

/-- The derivative along the core of the first coordinate, in a wall chart, of the shadow of a
core of a family of germs of tangles is continuous in the time and the parameter. -/
theorem IsWallChart.continuousAt_deriv_chart_core_family (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u) (A u) k s).1 ∈ e.source) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun s' => e (core (C q.1) (A q.1) k s').1 0) q.2)
      (u, s) := by
  set g : ℝ × ℝ → ℝ := fun q => e (core (C q.1) (A q.1) k q.2).1 0 with hg_def
  have hproj : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hg : ContDiffAt ℝ ∞ g (u, s) :=
    hproj.contDiffAt.comp (u, s) (hψ.contDiffAt_chart_core_family hG k hs hsrc)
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

/-- **Wall points near a transverse wall point.**  Let the core of the component `k` of a family
of germs of tangles cross the wall transversally at the parameter `s` at the time `u`.  Then at
the times near `u` the core has at most one wall point with parameter near `s`. -/
theorem IsWallChart.exists_pos_forall_eq_of_mem_wall (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u) (A u) k s).1 ∈ e.source)
    (hd : deriv (fun s' => e (core (C u) (A u) k s').1 0) s ≠ 0) :
    ∃ ε > 0, ∀ u' s₁ s₂ : ℝ, |u' - u| < ε → |s₁ - s| < ε → |s₂ - s| < ε →
      (core (C u') (A u') k s₁).1 ∈ W → (core (C u') (A u') k s₂).1 ∈ W → s₁ = s₂ := by
  have hne : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s),
      deriv (fun s' => e (core (C q.1) (A q.1) k s').1 0) q.2 ≠ 0 :=
    (hψ.continuousAt_deriv_chart_core_family hG k hs hsrc).eventually_ne hd
  have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s), (core (C q.1) (A q.1) k q.2).1 ∈ e.source :=
    (continuous_fst.continuousAt.comp (hG.contMDiffAt_core k hs).continuousAt).eventually
      (e.open_source.mem_nhds hsrc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hne.and hmem)
  have hbox : ∀ u' s' : ℝ, |u' - u| < ε → |s' - s| < ε →
      deriv (fun s'' => e (core (C u') (A u') k s'').1 0) s' ≠ 0 ∧
        (core (C u') (A u') k s').1 ∈ e.source := by
    intro u' s' hu' hs'
    refine hball (u', s') ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu' hs'
  have key : ∀ u' s₁ s₂ : ℝ, |u' - u| < ε → |s₁ - s| < ε → |s₂ - s| < ε →
      (core (C u') (A u') k s₁).1 ∈ W → (core (C u') (A u') k s₂).1 ∈ W → ¬s₁ < s₂ := by
    intro u' s₁ s₂ hu' hs₁ hs₂ hW₁ hW₂ hlt
    have hin : ∀ s' ∈ Icc s₁ s₂, |s' - s| < ε := fun s' hs' => by
      rw [abs_lt] at hs₁ hs₂ ⊢
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hcont : ContinuousOn (fun s' => e (core (C u') (A u') k s').1 0) (Icc s₁ s₂) :=
      fun s' hs' => (differentiableAt_of_deriv_ne_zero
        (hbox u' s' hu' (hin s' hs')).1).continuousAt.continuousWithinAt
    have h1 : e (core (C u') (A u') k s₁).1 0 = 0 :=
      (hψ.mem_wall_iff _ (hbox u' s₁ hu' hs₁).2).1 hW₁
    have h2 : e (core (C u') (A u') k s₂).1 0 = 0 :=
      (hψ.mem_wall_iff _ (hbox u' s₂ hu' hs₂).2).1 hW₂
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt hcont (h1.trans h2.symm)
    exact (hbox u' ξ hu' (hin ξ (Ioo_subset_Icc_self hξ))).1 hξ0
  refine ⟨ε, hε, fun u' s₁ s₂ hu' hs₁ hs₂ hW₁ hW₂ => ?_⟩
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact absurd h (key u' s₁ s₂ hu' hs₁ hs₂ hW₁ hW₂)
  · exact h
  · exact absurd h (key u' s₂ s₁ hu' hs₂ hs₁ hW₂ hW₁)

/-- The uniform gap between the heights of the wall points, for two components and parameters in
`[0, 1]`. -/
theorem IsTangleGermFamily.exists_pos_forall_le_abs_wallHeight_sub_of_mem_Icc (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) {F : Set ℝ} (hF : IsClosed F)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u))
    (k k' : Fin n ⊕ Fin m) :
    ∃ γ > 0, ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (core (C u) (A u) k s).1 ∈ W → (core (C u) (A u) k' s').1 ∈ W →
      connectedComponentIn W (core (C u) (A u) k s).1 =
        connectedComponentIn W (core (C u) (A u) k' s').1 →
      ¬SameParam k k' s s' →
      γ ≤ |(core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2| := by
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
  set K₀ : Set (ℝ × ℝ × ℝ) := (cube ∩ Prod.fst ⁻¹' F) ∩ Φ ⁻¹' R with hK₀_def
  have hcF : IsClosed (cube ∩ Prod.fst ⁻¹' F) :=
    hcubec.isClosed.inter (hF.preimage continuous_fst)
  have hK₀cl : IsClosed K₀ :=
    (hΦ.mono inter_subset_left).preimage_isClosed_of_isClosed hcF hR
  have hK₀c : IsCompact K₀ :=
    hcubec.of_isClosed_subset hK₀cl fun q hq => hq.1.1
  set K : Set (ℝ × ℝ × ℝ) := K₀ ∩ {q | ¬SameParam k k' q.2.1 q.2.2} with hK_def
  have hKcl : IsClosed K := by
    refine isClosed_iff_frequently.2 fun q₀ hfreq => ?_
    have hq₀ : q₀ ∈ K₀ := isClosed_iff_frequently.1 hK₀cl q₀ (hfreq.mono fun q hq => hq.1)
    refine ⟨hq₀, fun hsame => ?_⟩
    obtain ⟨rfl, hss⟩ := hsame
    obtain ⟨⟨⟨hu₀, hs₀, hs₀'⟩, hu₀F⟩, hW₀, -, -⟩ := hq₀
    have hu₀F' : q₀.1 ∈ F := hu₀F
    have hW₀' : (core (C q₀.1) (A q₀.1) k q₀.2.1).1 ∈ W := hW₀
    obtain ⟨z, hz, hzk⟩ : ∃ z : ℤ, q₀.2.2 = q₀.2.1 + z ∧ (z = 0 ∨ k.isLeft) := by
      rcases hss with h | ⟨hk, z, hz⟩
      · exact ⟨0, by rw [Int.cast_zero, add_zero, h], Or.inl (Eq.refl 0)⟩
      · exact ⟨z, hz, Or.inr hk⟩
    have hg₀ := hG.2.2 q₀.1 hu₀
    obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW₀'
    have h0 : e (core (C q₀.1) (A q₀.1) k q₀.2.1).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW₀'
    have hdom : q₀.2.1 ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₀
    have hd := (hgood q₀.1 hu₀ hu₀F').1 e ψ hψ k q₀.2.1 hdom hsrc h0
    obtain ⟨ε, hε, huniq⟩ := hψ.exists_pos_forall_eq_of_mem_wall hG k
      (hψ.mem_interior_coreDom hg₀ hdom hsrc) hsrc hd
    have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, |q.1 - q₀.1| < ε ∧ |q.2.1 - q₀.2.1| < ε ∧
        |q.2.2 - q₀.2.2| < ε := by
      filter_upwards [Metric.ball_mem_nhds q₀ hε] with q hq
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, max_lt_iff, max_lt_iff] at hq
      exact hq
    obtain ⟨q, ⟨⟨⟨⟨hu, -, -⟩, -⟩, hW₁, hW₂, -⟩, hnot⟩, hq1, hq2, hq3⟩ :=
      (hfreq.and_eventually hev).exists
    have hW₁' : (core (C q.1) (A q.1) k q.2.1).1 ∈ W := hW₁
    have hW₂' : (core (C q.1) (A q.1) k q.2.2).1 ∈ W := hW₂
    have hper : SameParam k k (q.2.2 - z) q.2.2 := by
      refine ⟨Eq.refl k, ?_⟩
      rcases hzk with rfl | hk
      · exact Or.inl (by rw [Int.cast_zero, sub_zero])
      · exact Or.inr ⟨hk, z, by ring⟩
    have hW₃ : (core (C q.1) (A q.1) k (q.2.2 - z)).1 ∈ W := by
      rw [hper.core_eq (hG.2.2 q.1 hu)]
      exact hW₂'
    have h3 : |q.2.2 - z - q₀.2.1| < ε := by
      have : q.2.2 - z - q₀.2.1 = q.2.2 - q₀.2.2 := by rw [hz]; ring
      rw [this]
      exact hq3
    have heq := huniq q.1 q.2.1 (q.2.2 - z) hq1 hq2 h3 hW₁' hW₃
    refine hnot ⟨Eq.refl k, ?_⟩
    rcases hzk with rfl | hk
    · exact Or.inl (by rw [heq, Int.cast_zero, sub_zero])
    · exact Or.inr ⟨hk, z, by rw [heq]; ring⟩
  have hKc : IsCompact K := hK₀c.of_isClosed_subset hKcl inter_subset_left
  have hh : ContinuousOn (fun q : ℝ × ℝ × ℝ =>
      |(core (C q.1) (A q.1) k q.2.1).2 - (core (C q.1) (A q.1) k' q.2.2).2|) K :=
    (((continuous_snd.comp_continuousOn hc1).sub (continuous_snd.comp_continuousOn hc2)).abs).mono
      fun q hq => hq.1.1.1
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun u hu huF s hs s' hs' hW₁ hW₂ hcomp hnot => ?_⟩
    have : ((u, s, s') : ℝ × ℝ × ℝ) ∈ K := ⟨⟨⟨⟨hu, hs, hs'⟩, huF⟩, hW₁, hW₂, hcomp⟩, hnot⟩
    rw [hempty] at this
    exact this.elim
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hh
    obtain ⟨⟨⟨⟨hu, hs, hs'⟩, huF⟩, hW₁, hW₂, hcomp⟩, hnot⟩ := hq
    have huF' : q.1 ∈ F := huF
    refine ⟨|(core (C q.1) (A q.1) k q.2.1).2 - (core (C q.1) (A q.1) k' q.2.2).2|,
      abs_pos.2 (sub_ne_zero.2 fun heq => hnot ?_), fun u' hu' huF'' s₁ hs₁ s₂ hs₂
      hW₁' hW₂' hcomp' hnot' => ?_⟩
    · exact (hgood q.1 hu huF').2 k k' q.2.1 (Icc_subset_coreDom k hs) q.2.2
        (Icc_subset_coreDom k' hs') hW₁ hW₂ hcomp heq
    · have hmem : ((u', s₁, s₂) : ℝ × ℝ × ℝ) ∈ K :=
        ⟨⟨⟨⟨hu', hs₁, hs₂⟩, huF''⟩, hW₁', hW₂', hcomp'⟩, hnot'⟩
      exact hmin hmem

/-- **The uniform gap between the heights of the wall points.**  Let `(C u, A u)` be a smooth
family of germs of tangles whose cores are in good position with respect to the wall `W` at the
times of a closed set `F`.  Then there is `γ > 0` such that, at every time of `F` in `[0, 1]`,
the heights of two different wall points of the cores over one connected component of `W` differ
by at least `γ`. -/
theorem IsTangleGermFamily.exists_pos_forall_le_abs_wallHeight_sub (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) {F : Set ℝ} (hF : IsClosed F)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u)) :
    ∃ γ > 0, ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u) (A u) k s).1 ∈ W → (core (C u) (A u) k' s').1 ∈ W →
      connectedComponentIn W (core (C u) (A u) k s).1 =
        connectedComponentIn W (core (C u) (A u) k' s').1 →
      ¬SameParam k k' s s' →
      γ ≤ |(core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2| := by
  choose γ hγ hgap using fun p : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m) =>
    hG.exists_pos_forall_le_abs_wallHeight_sub_of_mem_Icc hW hchart hF hgood p.1 p.2
  obtain ⟨γ₀, hγ₀, hle⟩ : ∃ γ₀ > 0, ∀ p, γ₀ ≤ γ p := by
    rcases isEmpty_or_nonempty ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)) with h | h
    · exact ⟨1, one_pos, fun p => (h.false p).elim⟩
    · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ γ Finset.univ_nonempty
      exact ⟨γ p₀, hγ p₀, fun p => hp₀ p (Finset.mem_univ p)⟩
  refine ⟨γ₀, hγ₀, fun u hu huF k k' s hs s' hs' hW₁ hW₂ hcomp hnot => ?_⟩
  have hg := hG.2.2 u hu
  obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
  obtain ⟨s₀', hs₀', hsame'⟩ := exists_mem_Icc_sameParam k' hs'
  have hc : core (C u) (A u) k s = core (C u) (A u) k s₀ := hsame.core_eq hg
  have hc' : core (C u) (A u) k' s' = core (C u) (A u) k' s₀' := hsame'.core_eq hg
  rw [hc] at hW₁
  rw [hc'] at hW₂
  rw [hc, hc'] at hcomp ⊢
  exact (hle (k, k')).trans (hgap (k, k') u hu huF s₀ hs₀ s₀' hs₀' hW₁ hW₂ hcomp
    fun h => hnot ((hsame.trans h).trans hsame'.symm))

end Skein.KRel
