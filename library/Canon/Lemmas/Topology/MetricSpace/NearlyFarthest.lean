/-
Points that are nearly farthest from a set.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Points nearly farthest from a set

If the distances of the points of a set from another one are bounded, then one of the points is
nearly farthest.

## Main result

* `Metric.exists_half_le_dist`
-/

open Set

namespace Metric

/-- Among points at bounded distances from a set, one that is nearly farthest from it. -/
theorem exists_half_le_dist {S M : Type*} [PseudoMetricSpace M] {F : S → M} {A B : Set S}
    {c C : ℝ} (hc : 0 < c) (hB : ∀ p ∈ B, ∃ q ∈ A, dist (F p) (F q) ≤ C)
    (h : ∃ p ∈ B, ∀ q ∈ A, c < dist (F p) (F q)) :
    ∃ δ, c ≤ δ ∧ (∃ p ∈ B, ∀ q ∈ A, δ / 2 ≤ dist (F p) (F q)) ∧
      ∀ p ∈ B, ∃ q ∈ A, dist (F p) (F q) ≤ δ := by
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨q, hq, -⟩ := hB p hp
  have hA : (F '' A).Nonempty := ⟨F q, mem_image_of_mem F hq⟩
  let D := (fun p => infDist (F p) (F '' A)) '' B
  have hD : BddAbove D := ⟨C, by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hB p hp
    exact (infDist_le_dist_of_mem (mem_image_of_mem F hq)).trans hpq⟩
  have h2 : c ≤ sSup D := ((le_infDist hA).2 (by
    rintro _ ⟨q, hq, rfl⟩
    exact (h1 q hq).le)).trans (le_csSup hD (mem_image_of_mem _ hp))
  have h3 : 3 / 4 * sSup D < sSup D := by linarith
  obtain ⟨_, ⟨p', hp', rfl⟩, h3⟩ := exists_lt_of_lt_csSup ⟨_, mem_image_of_mem _ hp⟩ h3
  refine ⟨3 / 2 * sSup D, by linarith, ⟨p', hp', fun q hq => ?_⟩, fun p hp => ?_⟩
  · linarith [infDist_le_dist_of_mem (x := F p') (mem_image_of_mem F hq)]
  · obtain ⟨_, ⟨q, hq, rfl⟩, h4⟩ := (infDist_lt_iff (r := 3 / 2 * sSup D) hA).1
      ((le_csSup hD (mem_image_of_mem _ hp)).trans_lt (by linarith))
    exact ⟨q, hq, h4.le⟩

end Metric
