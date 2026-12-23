/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactIsotopy
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.TransverseParam
import Canon.Lemmas.Skein.Wall.Framing

/-!
# Thin bands about a free box

Let the cores of a germ of a tangle be in good position with respect to a wall, the germ exactly
vertical at the wall, and let a box of a wall chart about a window of one core contain no other
point of the cores.  Then for all small widths the thin bands of the germ are a tangle in
vertical position at the wall, their points in a smaller box belong to the open window, and
their wall points off the window keep the gap of heights of the wall points of the cores.

## Main statement

* `Skein.KRel.exists_pos_forall_thinBand_freeBox`: thin bands about a free box.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **Thin bands about a free box.**  Let the cores of the germ `(c, a)` be in good position, the
germ exactly vertical at the wall, the core of the component `k₀` run from `ψ (-L, 0, z₀)` to
`ψ (L, 0, z₀)` along the window `|x| ≤ L`, the box `|x| ≤ L`, `|y| ≤ 2`, `|z - z₀| ≤ H` of the
wall chart contain no point of the cores off the window, and no wall point of the cores off the
window, over the component of the wall through the chart, have its height within `H` of `z₀`.
Then for all small widths the thin bands are a tangle in vertical position at the wall; their
points in the smaller box `|x| ≤ R`, `|y| ≤ 3/2`, `|z - z₀| ≤ H'` are points of the open window;
and their points over the wall off the window, over the component of the wall through the
chart, have heights which differ from `z₀` by more than `H'`. -/
theorem exists_pos_forall_thinBand_freeBox [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k₀ : Fin n ⊕ Fin m} {s₀ ℓ L R τ z₀ H H' : ℝ} (hτ : 0 < τ)
    (hR : R < L) (hH : H' < H) (hex : IsExactAtWall W c a τ)
    (hend₁ : core c a k₀ (s₀ - ℓ * L) = ψ !₂[-L, 0, z₀])
    (hend₂ : core c a k₀ (s₀ + ℓ * L) = ψ !₂[L, 0, z₀])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | |q 0| ≤ L ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x))
    (hgap : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      (¬∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x)) →
      connectedComponentIn W (core c a k s).1 = connectedComponentIn W (e.symm 0) →
      (core c a k s).2 ∉ Icc (z₀ - H) (z₀ + H)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      IsTangleParam I (I.boundary S) (thinBand w c) (thinBand w a) ∧
      IsWallVertical I W (thinBand w c) (thinBand w a) ∧
      (∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
        Sum.elim (thinBand w c) (thinBand w a) k p ∈
          ψ '' {q | |q 0| ≤ R ∧ |q 1| ≤ 3 / 2 ∧ |q 2 - z₀| ≤ H'} →
        ∃ x ∈ Ioo (-L) L, SameParam k k₀ p.1 (s₀ + ℓ * x)) ∧
      ∀ k, ∀ p : ℝ × ℝ, p.1 ∈ coreDom (n := n) (m := m) k → p.2 ∈ Icc (-1 : ℝ) 1 →
        (¬∃ x ∈ Icc (-L) L, SameParam k k₀ p.1 (s₀ + ℓ * x)) →
        (Sum.elim (thinBand w c) (thinBand w a) k p).1 ∈ W →
        connectedComponentIn W (Sum.elim (thinBand w c) (thinBand w a) k p).1 =
          connectedComponentIn W (e.symm 0) →
        H' < |(Sum.elim (thinBand w c) (thinBand w a) k p).2 - z₀| := by
  have hfam := hg.isTangleGermFamily_const
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the thin bands are a tangle in vertical position
  obtain ⟨wa, hwa, hiso⟩ := hfam.exists_pos_forall_isVerticalCrossing hE o hW
    (fun _ _ => hgood) hτ fun _ _ => hex
  -- the wall points of the thin bands lie on the transversals at the wall parameters
  obtain ⟨wb, hwb, hwall⟩ := hfam.exists_pos_forall_core_mem_wall_of_isExactAtWall hW.isClosed
    (hW.exists_isWallChart hE o) (fun _ _ => hgood.1) hτ fun _ _ => hex
  -- the heights along thin transversals
  obtain ⟨wc, hwc, hheight⟩ := hfam.exists_pos_forall_abs_height_sub_lt (sub_pos.2 hH)
  -- the two boxes
  set Ksmall : Set (S × ℝ) := ψ '' {q | |q 0| ≤ R ∧ |q 1| ≤ 3 / 2 ∧ |q 2 - z₀| ≤ H'} with hKs
  set Obig : Set (S × ℝ) := ψ '' {q | |q 0| < L ∧ |q 1| < 2 ∧ |q 2 - z₀| < H} with hOb
  have hcoord : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hKclosed : IsClosed Ksmall := by
    refine (IsCompact.image ?_ hψ.isFibreChart.contMDiff.continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact ((isClosed_le (continuous_abs.comp (hcoord 0)) continuous_const).inter
        ((isClosed_le (continuous_abs.comp (hcoord 1)) continuous_const).inter
          (isClosed_le (continuous_abs.comp ((hcoord 2).sub continuous_const))
            continuous_const)))
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|R| + 3 / 2 + (|z₀| + |H'|), ?_⟩
      rintro q ⟨h0, h1, h2⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 ≤ (|R| + 3 / 2 + (|z₀| + |H'|)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have e0 : q 0 ^ 2 ≤ |R| ^ 2 := by
          rw [← sq_abs (q 0)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h0.trans (le_abs_self R)) 2
        have e1 : q 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs (q 1)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have e2 : q 2 ^ 2 ≤ (|z₀| + |H'|) ^ 2 := by
          rw [← sq_abs (q 2)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |q 2| = |q 2 - z₀ + z₀| := by rw [sub_add_cancel]
            _ ≤ |q 2 - z₀| + |z₀| := abs_add_le _ _
            _ ≤ |z₀| + |H'| := by linarith [le_abs_self H']
        nlinarith [abs_nonneg R, abs_nonneg z₀, abs_nonneg H']
      exact le_of_sq_le_sq hsq (by positivity)
  have hOopen : IsOpen Obig := by
    refine hψ.isFibreChart.isLocalDiffeomorph.isOpenMap _ ?_
    exact ((isOpen_lt (continuous_abs.comp (hcoord 0)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (hcoord 1)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((hcoord 2).sub continuous_const)) continuous_const)))
  have hKO : Ksmall ⊆ Obig := by
    rintro _ ⟨q, ⟨h0, h1, h2⟩, rfl⟩
    exact ⟨q, ⟨lt_of_le_of_lt h0 hR, lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 hH⟩, rfl⟩
  -- the tube lemma: parameters whose core point is off the open big box
  have htube : ∀ k : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      core c a k s ∉ Obig → ∀ t : ℝ, |t| ≤ ε → Sum.elim c a k (s, t) ∉ Ksmall := by
    intro k
    have hc : ContinuousOn (fun q : ℝ × ℝ => core c a k q.2)
        (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      (hfam.continuousOn_core k).mono fun q hq => ⟨mem_univ _, Icc_subset_coreDom k hq.2⟩
    have hQ : IsCompact ((({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => core c a k q.2) ⁻¹' Obigᶜ) :=
      (isCompact_singleton.prod isCompact_Icc).of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed (isClosed_singleton.prod isClosed_Icc)
          hOopen.isClosed_compl) inter_subset_left
    obtain ⟨ε, hε, h⟩ := hfam.exists_pos_forall_mem_of_isCompact k (F := id) continuous_id
      hKclosed.isOpen_compl hQ (fun q hq => Icc_subset_coreDom k hq.1.2)
      fun q hq hqK => hq.2 (hKO hqK)
    exact ⟨ε, hε, fun s hs hsO t ht => h (0, s) ⟨⟨rfl, hs⟩, hsO⟩ t ht⟩
  choose εk hεk htube' using htube
  obtain ⟨wd, hwd, hwdle⟩ := exists_pos_forall_le_of_finite hεk
  refine ⟨min (min wa wb) (min (min wc wd) τ),
    lt_min (lt_min hwa hwb) (lt_min (lt_min hwc hwd) hτ), fun w hw hww => ?_⟩
  have hwwa : w ≤ wa := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwwb : w ≤ wb := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwwc : w ≤ wc :=
    hww.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hwwd : w ≤ wd :=
    hww.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwτ : w ≤ τ := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  obtain ⟨hT, hV⟩ := hiso w hw hwwa 0 h01
  refine ⟨hT, hV, ?_, ?_⟩
  · -- the points in the small box
    rintro k ⟨s, t⟩ hs ht hmem
    change s ∈ coreDom (n := n) (m := m) k at hs
    change t ∈ Icc (-1 : ℝ) 1 at ht
    rw [elim_thinBand_apply] at hmem
    obtain ⟨s', hs', hsame⟩ := exists_mem_Icc_sameParam k hs
    rw [hsame.sumElim_eq hg] at hmem
    have hcO : core c a k s' ∈ Obig := by
      by_contra hcon
      exact htube' k s' hs' hcon (w * t) ((habs t ht).trans (hwwd.trans (hwdle k))) hmem
    obtain ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ := hcO
    obtain ⟨x, hx, hxs⟩ := hfree k s' (Icc_subset_coreDom k hs')
      ⟨q, ⟨hq0.le, hq1.le, hq2.le⟩, hq⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun hxL => ?_, lt_of_le_of_ne hx.2 fun hxL => ?_⟩,
      hsame.trans hxs⟩
    · have h1 : ψ q = ψ !₂[-L, 0, z₀] := by
        rw [hq, hxs.core_eq hg, ← hxL, mul_neg, ← sub_eq_add_neg, hend₁]
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
        (hψ.isFibreChart.injective h1)
      simp only [Matrix.cons_val_zero] at h2
      have h3 : q 0 = -L := by simpa using h2
      rw [h3, abs_neg] at hq0
      exact absurd (le_abs_self L) (not_le.2 hq0)
    · have h1 : ψ q = ψ !₂[L, 0, z₀] := by
        rw [hq, hxs.core_eq hg, hxL, hend₂]
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
        (hψ.isFibreChart.injective h1)
      have h3 : q 0 = L := by simpa using h2
      rw [h3] at hq0
      exact absurd (le_abs_self L) (not_le.2 hq0)
  · -- the wall points off the window
    rintro k ⟨s, t⟩ hs ht hoff hpW hcomp
    change s ∈ coreDom (n := n) (m := m) k at hs
    change t ∈ Icc (-1 : ℝ) 1 at ht
    change ¬∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x) at hoff
    rw [elim_thinBand_apply] at hpW hcomp ⊢
    obtain ⟨hcW, -⟩ := hwall 0 h01 k s hs (w * t) ((habs t ht).trans hwwb) hpW
    obtain ⟨hvert, -⟩ := hex k s hs hcW
    rw [hvert _ ((habs t ht).trans hwτ)] at hcomp
    have h1 := hgap k s hs hcW hoff hcomp
    have h2 := abs_lt.1 (hheight 0 h01 k s hs (w * t) ((habs t ht).trans hwwc))
    rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1
    · exact lt_of_lt_of_le (by linarith [h2.2]) (neg_le_abs _)
    · exact lt_of_lt_of_le (by linarith [h2.1]) (le_abs_self _)

end Skein.KRel
