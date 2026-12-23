/-
Countably many coordinate balls of small mass covering the complement of the concentration points.
-/
import Canon.Lemmas.MeasureTheory.EnergyConcentration
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Coordinate balls of small mass

For measures of bounded mass on a compact metric space with finitely many charts and a positive
threshold for each, a subsequence converges weakly and, off finitely many points, the space is
covered by the quarters of countably many coordinate balls on which the mass is eventually below
the threshold of their chart.  In Uhlenbeck's compactness theorem these are the balls on which
epsilon-regularity gives the local gauges.

## Main results

* `MeasureTheory.FiniteMeasure.exists_small_ball_cover`: the subsequence, the points and the balls.
-/

open Filter Metric Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {E : Type*} [NormedAddCommGroup E]

/-- A coordinate ball: a chart, a centre and a radius. -/
abbrev ChartBall (α E : Type*) := α × E × ℝ

/-- **Coordinate balls of small mass.**  Off finitely many points of positive limit mass countably
many coordinate balls of radius at most one, inside the given balls of the charts, have eventually
small mass, and their quarters cover. -/
theorem exists_small_ball_cover {α : Type*} [Finite α] (e : α → OpenPartialHomeomorph X E)
    (R : α → ℝ) (hcover : ∀ x, ∃ a, x ∈ (e a).source ∧ e a x ∈ ball 0 (R a))
    (htarget : ∀ a, ball 0 (R a) ⊆ (e a).target) (ε : α → ℝ≥0) (hε : ∀ a, 0 < ε a)
    (μs : ℕ → FiniteMeasure X) {C : ℝ≥0} (hC : ∀ n, (μs n).mass ≤ C) :
    ∃ (μ : FiniteMeasure X) (φ : ℕ → ℕ) (S : Finset X) (J : Set (ChartBall α E)),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) ∧ μ.mass ≤ C ∧
      (∀ x ∈ S, 0 < (μ : Measure X) {x}) ∧ J.Countable ∧
      (∀ j ∈ J, 0 < j.2.2 ∧ j.2.2 ≤ 1 ∧ closedBall j.2.1 j.2.2 ⊆ ball 0 (R j.1) ∧
        (∀ x ∈ S, x ∈ (e j.1).source → e j.1 x ∉ closedBall j.2.1 j.2.2) ∧
        ∀ᶠ n in atTop, (μs (φ n) : Measure X)
          ((e j.1).source ∩ e j.1 ⁻¹' closedBall j.2.1 j.2.2) < (ε j.1 : ℝ≥0∞)) ∧
      ∀ x ∉ S, ∃ j ∈ J, x ∈ (e j.1).source ∧ e j.1 x ∈ ball j.2.1 (j.2.2 / 4) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- a common threshold
  obtain ⟨ε₀, hε₀, hε₀le⟩ : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ a, ε₀ ≤ ε a := by
    rcases isEmpty_or_nonempty α with h | h
    · exact ⟨1, one_pos, fun a => (h.false a).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε,
        (Finset.lt_inf'_iff _).2 fun a _ => hε a, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  obtain ⟨μ, φ, S, hφ, hlim, hμ, -, hS, hsmall⟩ := exists_concentration_finset μs hC hε₀
  -- a ball about each other point
  have hball : ∀ x, ∃ j : ChartBall α E, x ∉ S → 0 < j.2.2 ∧ j.2.2 ≤ 1 ∧
      closedBall j.2.1 j.2.2 ⊆ ball 0 (R j.1) ∧
      (∀ y ∈ S, y ∈ (e j.1).source → e j.1 y ∉ closedBall j.2.1 j.2.2) ∧
      (∀ᶠ n in atTop, (μs (φ n) : Measure X)
        ((e j.1).source ∩ e j.1 ⁻¹' closedBall j.2.1 j.2.2) < (ε j.1 : ℝ≥0∞)) ∧
      x ∈ (e j.1).source ∧ e j.1 x ∈ ball j.2.1 (j.2.2 / 4) := by
    intro x
    obtain ⟨a, hxs, hxR⟩ := hcover x
    by_cases hx : x ∈ S
    · exact ⟨(a, 0, 0), fun h => absurd hx h⟩
    obtain ⟨r₀, hr₀, hev⟩ := hsmall x hx
    have hsub : ∀ᶠ z in 𝓝 (e a x), z ∈ ball 0 (R a) ∧
        (e a).symm z ∈ closedBall x r₀ ∧ ∀ y ∈ S, y ≠ (e a).symm z := by
      refine (isOpen_ball.eventually_mem hxR).and (Eventually.and ?_ ?_)
      · refine ((e a).continuousAt_symm (htarget a hxR)).preimage_mem_nhds ?_
        rw [(e a).left_inv hxs]
        exact closedBall_mem_nhds x hr₀
      · have hc : ContinuousAt (e a).symm (e a x) := (e a).continuousAt_symm (htarget a hxR)
        have hS' : (S : Set X)ᶜ ∈ 𝓝 ((e a).symm (e a x)) := by
          rw [(e a).left_inv hxs]
          exact S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
        filter_upwards [hc.preimage_mem_nhds hS'] with z hz y hy hyz
        exact hz (hyz ▸ hy)
    obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hsub
    set r' := min (r / 2) 1
    have hr' : 0 < r' := lt_min (half_pos hr) one_pos
    have hin : closedBall (e a x) r' ⊆ ball (e a x) r :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))
    refine ⟨(a, e a x, r'), fun _ => ⟨hr', min_le_right _ _, fun z hz => (hrball z (hin hz)).1,
      fun y hy hys hyball => ?_, ?_, hxs, mem_ball_self (by positivity)⟩⟩
    · exact (hrball _ (hin hyball)).2.2 y hy ((e a).left_inv hys).symm
    · filter_upwards [hev] with n hn
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_)
        (hn.trans_le (ENNReal.coe_le_coe.2 (hε₀le a)))
      have := (hrball _ (hin hy.2)).2.1
      rwa [(e a).left_inv hy.1] at this
  choose j hj using hball
  -- countably many of them
  set O : X → Set X := fun x =>
    if x ∈ S then ∅ else (e (j x).1).source ∩ e (j x).1 ⁻¹' ball (j x).2.1 ((j x).2.2 / 4)
  obtain ⟨T, hT, hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable O fun x => by
    simp only [O]
    split_ifs
    · exact isOpen_empty
    · exact (e _).isOpen_inter_preimage isOpen_ball
  refine ⟨μ, φ, S, j '' {x ∈ T | x ∉ S}, hφ, hlim, hμ, fun x hx => ?_,
    (hT.mono fun x hx => hx.1).image j, ?_, fun x hx => ?_⟩
  · exact lt_of_lt_of_le (ENNReal.coe_pos.2 hε₀) ((hS x).1 hx)
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hj x hx
    exact ⟨h1, h2, h3, h4, h5⟩
  · have hmem : x ∈ ⋃ y ∈ T, O y := by
      rw [hTcover]
      exact mem_iUnion.2 ⟨x, by simp only [O, if_neg hx]; exact (hj x hx).2.2.2.2.2⟩
    obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 hmem
    have hy : y ∉ S := fun h => by simp [O, h] at hxy
    simp only [O, if_neg hy] at hxy
    exact ⟨j y, ⟨y, ⟨hyT, hy⟩, rfl⟩, hxy⟩

end MeasureTheory.FiniteMeasure
