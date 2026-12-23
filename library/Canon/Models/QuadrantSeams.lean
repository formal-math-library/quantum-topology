import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Canon.Models.QuadrantSeams

/-- A ball with its centre removed, in a real normed space of rank greater than `1`, is the image
of the space with `0` removed under `OpenPartialHomeomorph.univBall`. Ours. Witness: uncited. -/
theorem univBall_image_compl_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E)
    {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph.univBall c r '' {0}ᶜ = Metric.ball c r \ {c} := by
  have hsrc : ∀ z, z ∈ (OpenPartialHomeomorph.univBall c r).source := fun z => by
    rw [OpenPartialHomeomorph.univBall_source]; exact Set.mem_univ z
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, fun h => hz ?_⟩
    · rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact (OpenPartialHomeomorph.univBall c r).map_source (hsrc z)
    · refine (OpenPartialHomeomorph.univBall c r).injOn (hsrc z) (hsrc 0) ?_
      rw [OpenPartialHomeomorph.univBall_apply_zero]
      exact h
  · rintro ⟨hy, hyc⟩
    rw [← OpenPartialHomeomorph.univBall_target c hr] at hy
    refine ⟨(OpenPartialHomeomorph.univBall c r).symm y, fun h => hyc ?_,
      (OpenPartialHomeomorph.univBall c r).right_inv hy⟩
    rw [← (OpenPartialHomeomorph.univBall c r).right_inv hy]
    have h0 : (OpenPartialHomeomorph.univBall c r).symm y = 0 := h
    rw [h0, OpenPartialHomeomorph.univBall_apply_zero]
    rfl

/-- In a real normed space of rank greater than `1`, a ball with its centre removed is
preconnected. Ours. Witness: uncited. -/
theorem isPreconnected_ball_diff_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  rw [← univBall_image_compl_zero c hr]
  exact (isConnected_compl_singleton_of_one_lt_rank h 0).isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

/-- The punctured disc `ball 0 r \ {0}` of the plane `EuclideanSpace ℝ (Fin 2)` is preconnected.
Ours. Witness: uncited. -/
theorem isPreconnected_plane_ball_diff_zero {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) := by
  refine isPreconnected_ball_diff_center ?_ 0 hr
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact Nat.one_lt_ofNat

end Canon.Models.QuadrantSeams
