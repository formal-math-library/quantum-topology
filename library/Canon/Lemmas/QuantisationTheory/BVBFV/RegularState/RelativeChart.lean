/-
A ball in a chart of an embedded manifold with smooth relative positions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Chart
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.LastPoint

/-!
# Balls in charts of an embedded manifold

Near each point of an embedded closed manifold there is a ball in the chart on which the chart
extends to the ambient space with smooth relative positions, the sign of its frame is constant and
the embedding is Lipschitz.

## Main definitions

* `QuantisationTheory.BVBFV.RelativeChart`: these data.

## Main results

* `QuantisationTheory.BVBFV.nonempty_relativeChart`: they exist.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Metric
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A ball in the chart at `c` of an embedded manifold with smooth relative positions. -/
structure RelativeChart (oN : Manifold.Orientation (𝓡 n) N) (ε : N → EuclideanSpace ℝ (Fin D))
    (c : N) where
  /-- The domain of the extended chart. -/
  domain : Set (EuclideanSpace ℝ (Fin D))
  /-- It is open. -/
  isOpen_domain : IsOpen domain
  /-- The extended chart. -/
  chart : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)
  /-- It extends the chart. -/
  chart_apply : ∀ x, ε x ∈ domain →
    x ∈ (extChartAt (𝓡 n) c).source ∧ chart (ε x) = extChartAt (𝓡 n) c x
  /-- The relative positions. -/
  rel : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)
  /-- They are smooth. -/
  contDiff_rel : ContDiff ℝ ∞ rel
  /-- They are the relative positions of the extended chart. -/
  chart_add_smul : ∀ e t v, e ∈ domain → e + t • v ∈ domain →
    chart (e + t • v) = chart e + t • rel (e, t, v)
  /-- Half the radius of the ball. -/
  radius : ℝ
  /-- It is positive. -/
  radius_pos : 0 < radius
  /-- The ball lies in the chart. -/
  ball_subset : ball (extChartAt (𝓡 n) c c) (2 * radius) ⊆ (extChartAt (𝓡 n) c).target
  /-- The sign of the frame of the chart. -/
  sign : ℝ
  /-- It is constant on the ball. -/
  chartSign_eq : ∀ u ∈ ball (extChartAt (𝓡 n) c c) (2 * radius),
    chartSign oN c ((extChartAt (𝓡 n) c).symm u) = sign
  /-- A closed set in the domain that contains the embedded ball. -/
  core : Set (EuclideanSpace ℝ (Fin D))
  /-- It is closed. -/
  isClosed_core : IsClosed core
  /-- It lies in the domain. -/
  core_subset : core ⊆ domain
  /-- It contains the embedded ball. -/
  mem_core : ∀ u ∈ ball (extChartAt (𝓡 n) c c) (2 * radius),
    ε ((extChartAt (𝓡 n) c).symm u) ∈ core
  /-- A Lipschitz constant. -/
  slope : ℝ
  /-- The embedding is Lipschitz on the ball. -/
  norm_sub_le : ∀ u ∈ ball (extChartAt (𝓡 n) c c) (2 * radius),
    ∀ u' ∈ ball (extChartAt (𝓡 n) c c) (2 * radius),
      ‖ε ((extChartAt (𝓡 n) c).symm u) - ε ((extChartAt (𝓡 n) c).symm u')‖ ≤ slope * ‖u - u'‖

variable [CompactSpace N] [T2Space N]

/-- **Such balls exist** around each point. -/
theorem nonempty_relativeChart (oN : Manifold.Orientation (𝓡 n) N)
    {ε : N → EuclideanSpace ℝ (Fin D)} (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (c : N) :
    Nonempty (RelativeChart oN ε c) := by
  obtain ⟨P, O, W, HP, Hg, hO, hcO, -, -, -, hHP, -, hPε, -, hP1, -⟩ := exists_localData h₁ h₂ h₃ c
  set u₀ := extChartAt (𝓡 n) c c
  have hT : (extChartAt (𝓡 n) c).target ∈ 𝓝 u₀ :=
    (isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c)
  have hg : ContDiffAt ℝ ∞ (chartImmersion (n := n) ε c) u₀ :=
    (contDiffOn_chartImmersion h₁ c).contDiffAt hT
  have hgc : chartImmersion (n := n) ε c u₀ = ε c := by simp [chartImmersion, u₀]
  have hgO : chartImmersion ε c ⁻¹' O ∈ 𝓝 u₀ :=
    hg.continuousAt.preimage_mem_nhds (hgc.symm ▸ hO.mem_nhds hcO)
  obtain ⟨L, t, ht, hL⟩ := (hg.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hsign : ∀ᶠ u in 𝓝 u₀, chartSign oN c ((extChartAt (𝓡 n) c).symm u) = chartSign oN c c := by
    have hc : ContinuousAt (fun u => chartSign oN c ((extChartAt (𝓡 n) c).symm u)) u₀ :=
      ((continuousOn_chartSign oN c).comp (continuousOn_extChartAt_symm c)
        fun u hu => (extChartAt (𝓡 n) c).map_target hu).continuousAt hT
    have habs : ∀ x, |chartSign oN c x| = 1 := fun x => _root_.BVBFV.abs_frameSign _ _
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ one_pos)] with u hu
    simp only [u₀, extChartAt_to_inv] at hu
    rcases abs_eq zero_le_one |>.1 (habs ((extChartAt (𝓡 n) c).symm u)) with h | h <;>
      rcases abs_eq zero_le_one |>.1 (habs c) with h' | h' <;>
      simp only [h, h', Real.dist_eq] at hu ⊢ <;> norm_num at hu
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hT hgO) (inter_mem ht hsign))
  have hball : ball u₀ (2 * (r / 2)) ⊆ closedBall u₀ r := by
    rw [mul_div_cancel₀ r two_ne_zero]
    exact ball_subset_closedBall
  exact ⟨{
    domain := O
    isOpen_domain := hO
    chart := P
    chart_apply := hPε
    rel := HP
    contDiff_rel := hHP
    chart_add_smul := hP1
    radius := r / 2
    radius_pos := half_pos hr
    ball_subset := fun u hu => (hsub (hball hu)).1.1
    sign := chartSign oN c c
    chartSign_eq := fun u hu => (hsub (hball hu)).2.2
    core := chartImmersion ε c '' closedBall u₀ r
    isClosed_core := ((isCompact_closedBall u₀ r).image_of_continuousOn
      ((contDiffOn_chartImmersion h₁ c).continuousOn.mono fun u hu => (hsub hu).1.1)).isClosed
    core_subset := image_subset_iff.2 fun u hu => (hsub hu).1.2
    mem_core := fun u hu => mem_image_of_mem _ (hball hu)
    slope := L
    norm_sub_le := fun u hu u' hu' => hL.norm_sub_le (hsub (hball hu)).2.1 (hsub (hball hu')).2.1 }⟩

end QuantisationTheory.BVBFV

end
