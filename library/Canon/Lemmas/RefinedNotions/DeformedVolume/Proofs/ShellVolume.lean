/-
Thin shells of balls and about the singular locus have little volume.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeCover
import Canon.Lemmas.RefinedNotions.DeformedVolume.FiniteVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Shells
import Canon.Manifold3.GromovNorm.Proofs.Smearing.CutVolume

/-!
# Thin shells have little volume

## Main results

* `RefinedNotions.exists_measure_ball_le`: some balls about a point of hyperbolic space have thin
  shells of small volume about their boundaries.
* `RefinedNotions.exists_measure_shell_lt`: the points of a compact cone manifold near the singular
  locus have little of the volume.
-/

noncomputable section

open Set Metric MeasureTheory Topology Filter Hyperbolic Hyperbolic.Branched
open Hyperbolic.Branched.LiftedSpace
open Canon.UpperHalfSpace3 (hyperbolicMeasure)
open scoped ENNReal

namespace RefinedNotions

/-- Some balls about a point have thin shells of small volume about their boundaries. -/
theorem exists_measure_ball_le (q : Canon.UpperHalfSpace3) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ ∈ Ioo 0 ρ₀, ∀ ε > 0, ∃ s ∈ Ioo 0 ρ,
      hyperbolicMeasure.real (ball q (ρ + s)) ≤ hyperbolicMeasure.real (ball q (ρ - s)) + ε := by
  have := Manifold3.GromovThurston.isFiniteMeasureOnCompacts_hyperbolicMeasure
  have hmono : Monotone fun r => hyperbolicMeasure.real (ball q r) := fun r r' h =>
    measureReal_mono (ball_subset_ball h)
      ((measure_mono ball_subset_closedBall).trans_lt
        (ProperSpace.isCompact_closedBall q r').measure_lt_top).ne
  obtain ⟨ρ, hcont, hρ⟩ :=
    (hmono.countable_not_continuousAt.dense_compl ℝ).exists_between hρ₀
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (not_not.1 hcont) (ε / 2) (half_pos hε)
  have hs : 0 < min δ ρ / 2 := half_pos (lt_min hδ hρ.1)
  have hsδ : min δ ρ / 2 < δ := (half_lt_self (lt_min hδ hρ.1)).trans_le (min_le_left _ _)
  have hsρ : min δ ρ / 2 < ρ := (half_lt_self (lt_min hδ hρ.1)).trans_le (min_le_right _ _)
  refine ⟨min δ ρ / 2, ⟨hs, hsρ⟩, ?_⟩
  have h₁ := h (x := ρ + min δ ρ / 2) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs])
  have h₂ := h (x := ρ - min δ ρ / 2) (by
    rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs])
  rw [Real.dist_eq] at h₁ h₂
  linarith [(abs_lt.1 h₁).2, (abs_lt.1 h₂).1]

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)}

/-- The points near the singular locus have little of the volume. -/
theorem exists_measure_shell_lt [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {α : N → ℝ}
    (hN : IsConeManifold N K α) (hpos : ∀ p, 0 < depth h p) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s > 0, (μHE[3] : Measure N) (shell h (Iio s)) < ε := by
  have hfin : (μHE[3] : Measure N) univ < ⊤ := by
    have := metricVolume_lt_top hN
    rw [deformedVolume.metricVolume] at this
    borelize N
    exact this
  have hanti : Antitone fun n : ℕ => shell h (Iio (1 / (n + 1 : ℝ))) := fun m n hmn =>
    image_mono (preimage_mono (f := depth h) (Iio_subset_Iio (Nat.one_div_le_one_div hmn)))
  have hempty : ⋂ n : ℕ, shell h (Iio (1 / (n + 1 : ℝ))) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := mem_iInter.1 hy 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos p)
    exact hn.not_gt ((base_mem_shell_iff (range_coverMap S)).1 (mem_iInter.1 hy n))
  have h := tendsto_measure_iInter_atTop (μ := (μHE[3] : Measure N))
    (fun n => (isOpen_shell isOpen_Iio).measurableSet.nullMeasurableSet) hanti
    ⟨0, (measure_mono (subset_univ _)).trans_lt hfin |>.ne⟩
  rw [hempty, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const (pos_iff_ne_zero.2 hε)).exists
  exact ⟨_, Nat.one_div_pos_of_nat, hn⟩

end RefinedNotions
