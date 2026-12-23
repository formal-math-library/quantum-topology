/-
Two orientation-preserving charts of an oriented surface at its boundary which run along the same
segment of the boundary have the same first point and the same last point on it.
-/
import Canon.Lemmas.Skein.BoundaryDirection

/-!
# Segments of the boundary of an oriented surface

An orientation-preserving chart `ψ` of an oriented surface at its boundary
(`Skein.IsOrientedHalfDisc`) carries the segment from `(0, 0)` to `(0, -1)` of the edge of the
half-plane onto a segment of the boundary of the surface, and gives this segment a first point
`ψ (0, 0)` and a last point `ψ (0, -1)`.  These two points depend only on the segment and on the
orientation of the surface, not on the chart.

## Main statements

* `Skein.BoundaryDirection.isEmbedding_edge`: the restriction of the chart to the edge segment
  is a topological embedding of the unit interval.
* `Skein.BoundaryDirection.eq_of_range_eq`: two charts with the same image of the edge segment
  have the same first point and the same last point.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace BoundaryDirection

open HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart at the boundary to the
unit interval is a topological embedding. -/
theorem isEmbedding_edge {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) :
    Topology.IsEmbedding fun t : unitInterval => ψ (bpt (-(t : ℝ))) := by
  have hc : Continuous fun t : unitInterval => ψ (bpt (-(t : ℝ))) :=
    hψ.1.continuous.comp (continuous_bpt.comp continuous_subtype_val.neg)
  refine (hc.isClosedEmbedding fun s t h => ?_).isEmbedding
  have hs : bpt (-(s : ℝ)) ∈ standardHalfDisc :=
    bpt_mem_standardHalfDisc (by rw [abs_neg, abs_of_nonneg s.2.1]; linarith [s.2.2])
  have ht : bpt (-(t : ℝ)) ∈ standardHalfDisc :=
    bpt_mem_standardHalfDisc (by rw [abs_neg, abs_of_nonneg t.2.1]; linarith [t.2.2])
  have e := hψ.2.2.1 hs ht h
  have e1 : (bpt (-(s : ℝ))).1 1 = (bpt (-(t : ℝ))).1 1 := by rw [e]
  rw [bpt_val_one, bpt_val_one] at e1
  exact Subtype.ext (neg_injective e1)

/-- **The ends of a segment of the boundary are determined.**  Two orientation-preserving charts
of an oriented surface at its boundary whose edge segments, from `(0, 0)` to `(0, -1)`, have the
same image start at the same point and stop at the same point. -/
theorem eq_of_range_eq {ψ ψ' : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hψ' : IsOrientedHalfDisc o ψ')
    (h : range (fun t : unitInterval => ψ (bpt (-(t : ℝ)))) =
      range fun t : unitInterval => ψ' (bpt (-(t : ℝ)))) :
    ψ (bpt 0) = ψ' (bpt 0) ∧ ψ (bpt (-1)) = ψ' (bpt (-1)) := by
  let e := (isEmbedding_edge hψ).toHomeomorph
  let e' := (isEmbedding_edge hψ').toHomeomorph
  let φ : unitInterval ≃ₜ unitInterval := (e'.trans (Homeomorph.setCongr h.symm)).trans e.symm
  have hφ : ∀ t : unitInterval, ψ' (bpt (-(t : ℝ))) = ψ (bpt (-(φ t : ℝ))) := by
    intro t
    have h1 : e (φ t) = Homeomorph.setCongr h.symm (e' t) := e.apply_symm_apply _
    exact (congrArg Subtype.val h1).symm
  have hm : StrictMono φ := strictMono_of_forall_eq hψ hψ' hφ
  let θ : unitInterval ≃o unitInterval := hm.orderIsoOfSurjective φ φ.surjective
  have h0 : φ 0 = 0 := θ.map_bot
  have h1 : φ 1 = 1 := θ.map_top
  have a := hφ 0
  have b := hφ 1
  rw [h0] at a
  rw [h1] at b
  have c0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have c1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [c0, neg_zero] at a
  rw [c1] at b
  exact ⟨a.symm, b.symm⟩

end BoundaryDirection

end Skein

end
