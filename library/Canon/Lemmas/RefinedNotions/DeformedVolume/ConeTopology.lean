/-
The topology of the model cone, its compact balls and its segments.
-/
import Canon.Lemmas.FurtherTheory.ConeManifoldChart
import Canon.Lemmas.Hyperbolic.WedgeDoubling
import Canon.Lemmas.RefinedNotions.DeformedVolume.ChartMetric
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The topology of the model cone

The model cone has the topology of its coordinates, its closed balls are compact, and if its angle
is less than `2π` its points are joined by segments.

## Main definitions

* `RefinedNotions.coneCoords`: the coordinates of the model cone as a homeomorphism.

## Main results

* `RefinedNotions.hasSegments_cone`, `RefinedNotions.hasSegments_upperHalfSpace`.
-/

open Set Metric Topology Filter Real
open Hyperbolic Hyperbolic.ConeModel

noncomputable section

namespace RefinedNotions

variable {α : ℝ} [hα : Fact (0 < α)]

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_ofCoords : Continuous (ConeSpace.ofCoords α) :=
  continuous_iff_continuousAt.2 fun c =>
    tendsto_iff_dist_tendsto_zero.2 (FurtherTheory.tendsto_rawDist α c)

/-- The coordinates of the points of a ball about the origin of the cone are bounded. -/
theorem norm_le_of_dist_le {c : ℂ × ℝ} {R : ℝ}
    (h : dist (ConeSpace.ofCoords α c) (ConeSpace.ofCoords α (0, 0)) ≤ R) : ‖c‖ ≤ R := by
  have hR : 0 ≤ R := dist_nonneg.trans h
  have h1 : coshDist α c (0, 0) ≤ cosh R := by
    rw [← cosh_rawDist, cosh_le_cosh, abs_of_nonneg hR, abs_of_nonneg (rawDist_nonneg ..)]
    exact h
  rw [coshDist_axis_right, sub_zero] at h1
  refine max_le ?_ ?_
  · have := (le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _)).trans h1
    rwa [cosh_le_cosh, abs_of_nonneg hR, abs_of_nonneg (norm_nonneg _)] at this
  · have := (le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)).trans h1
    rwa [cosh_le_cosh, abs_of_nonneg hR] at this

/-- The coordinates of the points of a compact set of the cone form a compact set. -/
theorem isProperMap_ofCoords : IsProperMap (ConeSpace.ofCoords α) := by
  have h (K : Set (ConeSpace α)) (hK : IsCompact K) :
      IsCompact (ConeSpace.ofCoords α ⁻¹' K) := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (ConeSpace.ofCoords α (0, 0))
    exact (isCompact_closedBall 0 R).of_isClosed_subset (hK.isClosed.preimage continuous_ofCoords)
      fun c hc => mem_closedBall_zero_iff.2 (norm_le_of_dist_le (hR hc))
  have h' := @isProperMap_iff_isCompact_preimage (ℂ × ℝ) (ConeSpace α) _ _ _ _
    (ConeSpace.ofCoords α)
  exact h'.2 ⟨continuous_ofCoords, fun K hK => h K hK⟩

variable (α) in
/-- **The model cone has the topology of its coordinates.** -/
def coneCoords : ConeSpace α ≃ₜ ℂ × ℝ :=
  (Equiv.toHomeomorphOfContinuousClosed
    (⟨ConeSpace.ofCoords α, ConeSpace.coords, ConeSpace.coords_ofCoords,
      ConeSpace.ofCoords_coords⟩ : ℂ × ℝ ≃ ConeSpace α)
    continuous_ofCoords isProperMap_ofCoords.isClosedMap).symm

/-- The closed balls of the model cone are compact. -/
instance : ProperSpace (ConeSpace α) :=
  .of_isCompact_closedBall_of_le 0 fun c r _ => by
    obtain ⟨R, hR⟩ := (isBounded_closedBall (x := c) (r := r)).subset_closedBall
      (ConeSpace.ofCoords α (0, 0))
    exact ((isCompact_closedBall 0 R).image continuous_ofCoords).of_isClosed_subset
      isClosed_closedBall fun p hp => ⟨p.coords, mem_closedBall_zero_iff.2
        (norm_le_of_dist_le (hR hp)), rfl⟩

/-- The model cones of angles below `2π` have segments. -/
theorem hasSegments_cone (h : α < 2 * π) (c : ConeSpace α) (r : ℝ) : HasSegments c r := by
  obtain ⟨θ, rfl⟩ : ∃ θ, α = 2 * θ := ⟨α / 2, by ring⟩
  exact fun a _ b _ => ConeSpace.exists_segment (by linarith [hα.out]) (by linarith) a b

/-- Hyperbolic space has segments. -/
theorem hasSegments_upperHalfSpace (c : Hyperbolic.UpperHalfSpace) (r : ℝ) : HasSegments c r :=
  fun a _ b _ => exists_segment_upperHalfSpace a b

end RefinedNotions
