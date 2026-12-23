/-
Every embedded closed ball in a three-manifold bounds: invariance of domain.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Manifold3.Irreducible

/-!
# Spheres that bound a ball

## Main results

* `Manifold3.boundsBall_iff_isEmbedding`: the sets that bound a 3-ball are the boundary spheres of
  the embedded closed balls.
-/

open Set Metric Topology
open scoped Manifold

namespace Manifold3

/-- **A subset of a three-manifold, with or without boundary, bounds a 3-ball exactly when it is the
boundary sphere of an embedded closed ball**: the interior of the ball is then open in the manifold,
by invariance of domain. -/
theorem boundsBall_iff_isEmbedding {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) [ChartedSpace H M] {S : Set M} :
    BoundsBall S ↔ ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = S := by
  refine ⟨fun ⟨f, hf, _, hS⟩ => ⟨f, hf, hS⟩, fun ⟨f, hf, hS⟩ => ⟨f, hf, ?_, hS⟩⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  have : Nonempty U := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have hU := Brouwer.isOpenMap_of_continuous_of_injective (N := U) rfl I.continuous I.injective
    (fun p => ⟨U.openPartialHomeomorphSubtypeCoe this, mem_univ p⟩)
    (fun q => ⟨chartAt H q, mem_chart_source H q⟩) (g := fun x => f ⟨x, ball_subset_closedBall x.2⟩)
    (hf.continuous.comp (by fun_prop)) fun x y h =>
      Subtype.ext (Subtype.mk.inj (hf.injective h))
  convert hU.isOpen_range
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall x.2⟩, mem_ball_zero_iff.1 x.2, rfl⟩

end Manifold3
