/-
The meridians of the slice of a plat exterior.
-/
import Canon.Lemmas.Braid.PlatExterior.SliceLoops
import Canon.Published3.Topology.HoleMeridian

/-!
# The meridians of the slice of a plat exterior

The slice of the exterior of a plat is a rectangle without round open discs. Its meridians run
straight to the lowest point of a circle and once around it.

## Main results

* `Published3.Links.PlatExterior.sliceMeridian_eq`: they are the meridians of the holes along
  these straight paths.
-/

open Braid.PlatExterior

namespace Published3.Links.PlatExterior

variable {n : ℕ}

/-- The circle about the place `k` surrounds one hole of the slice. -/
theorem surroundsHole (k : Fin n) : SurroundsHole (slice n) (k : ℕ) (1 / 8) := by
  refine ⟨fun p hp => mem_slice_of_norm_sub_eq k (by rwa [← dist_eq_norm]), ?_⟩
  have h : Metric.closedBall ((k : ℕ) : ℂ) (1 / 8) \ slice n =
      Metric.ball ((k : ℕ) : ℂ) (1 / 8) := by
    ext p
    rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm]
    refine ⟨fun h => h.1.lt_of_ne fun he => h.2 (mem_slice_of_norm_sub_eq k he), fun h =>
      ⟨h.le, fun hs => (hs.2 k).not_gt h⟩⟩
  rw [h]
  exact (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by norm_num))

/-- **The meridian of the hole `k` of the slice** is the meridian of this hole along the straight
path from the base point to the lowest point of its circle. -/
theorem sliceMeridian_eq (hn : 1 ≤ n) (k : Fin n) :
    sliceMeridian hn k = holeMeridian (surroundsHole k) (approach k)
      ((dist_eq_norm _ _).trans (norm_lowPoint_sub k)) := by
  have h : Braid.PlatExterior.circleLoop k = Published3.circleLoop (surroundsHole k)
      (lowPointSlice k) ((dist_eq_norm _ _).trans (norm_lowPoint_sub k)) := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    change Braid.Straighten.slotCircle k (1 / 8) t = _ + _ * (lowPoint k - _)
    rw [Braid.Straighten.slotCircle_apply, lowPoint]
    push_cast
    ring
  rw [sliceMeridian, holeMeridian, h]

end Published3.Links.PlatExterior
