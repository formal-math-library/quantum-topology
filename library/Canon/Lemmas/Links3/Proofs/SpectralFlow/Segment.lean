/-
The flows along segments are the spectral flows of the segments.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Segment

/-!
# Flows along segments

Two families of operators have an integer for each segment of their parameters, picked as one of its
spectral flows: the affine families, whose differences are bounded, and the continuous families with
compact resolvent on a convex set.  Since every segment of these families has a spectral flow, and
only one, the integer picked is the spectral flow.

## Main results

* `Published3.Links.SegmentFlow.isSpectralFlow_iff_flow`: affine families.
* `Published3.Links.SegmentFlow.isSpectralFlow_iff_segmentFlow`: families with compact resolvent.
-/

open AffineMap SpectralFlow

namespace Published3.Links.SegmentFlow

/-- **Affine families.** The integer of a segment is its spectral flow. -/
theorem isSpectralFlow_iff_flow {X S V : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [AddCommGroup V] [Module ℝ V]
    (F : AffineFamily X S V) (x y : X) (n : ℤ) :
    IsSpectralFlow (fun t => F.operator (lineMap x y t)) 0 1 n ↔ F.flow x y = n :=
  ⟨F.flow_eq, fun h => h ▸ F.isSpectralFlow_flow x y⟩

/-- **Families with compact resolvent.** On a convex set on which the family is continuous and has
compact resolvents the integer of a segment is its spectral flow. -/
theorem isSpectralFlow_iff_segmentFlow {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : X →L[ℝ] H} {S : Y → X →L[ℝ] H} {C : Set Y}
    (hC : Convex ℝ C) (hS : ContinuousOn S C) (hr : ∀ p ∈ C, CompactResolvent j (S p)) {x y : Y}
    (hx : x ∈ C) (hy : y ∈ C) (n : ℤ) :
    IsSpectralFlow (fun t => CompactResolvent.toPMap j (S (lineMap x y t))) 0 1 n ↔
      segmentFlow j S x y = n :=
  ⟨segmentFlow_eq, fun h => h ▸ CompactResolvent.isSpectralFlow_segmentFlow hC hS hr hx hy⟩

end Published3.Links.SegmentFlow
