/-
Rotation loops of frames of the closed ball, in the trivialisation of its frame bundle.
-/
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.RotationLoop

/-!
# Rotation loops of the closed ball

The trivialisation `Manifold.ClosedBall.frameHomeomorph` of the oriented frame bundle of the
closed unit ball carries the rotation loops of the frame bundle to the rotation loops of the
positive frames of `ℝⁿ`, at a fixed point of the ball.

## Main results

* `Manifold.ClosedBall.frameHomeomorph_rotationLoop`
* `Manifold.ClosedBall.frameHomeomorph_symm_rotationLoop`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ} [NeZero n]

/-- The trivialisation of the frame bundle of the ball carries the rotation loop of a frame `q`
to the rotation loop of the positive frame of `ℝⁿ` given by `q`, at the base point of `q`. -/
theorem frameHomeomorph_rotationLoop (q : OrientedFrameBundle (orientation n))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) (z : Circle) :
    frameHomeomorph n (OrientedFrameBundle.rotationLoop q i j h z) =
      (q.1.1, PositiveFrames.rotationLoop (frameHomeomorph n q).2
        (finCongr finrank_euclideanSpace_fin i) (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) z) := by
  refine Prod.ext rfl (Subtype.ext (funext fun k => ?_))
  rw [frameHomeomorph_apply_snd, PositiveFrames.coe_rotationLoop]
  change mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) q.1.1
    (OrientedFrameBundle.rotatedVec q i j z (finCongr finrank_euclideanSpace_fin.symm k)) = _
  unfold OrientedFrameBundle.rotatedVec PositiveFrames.rotate
  have hk : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      finCongr finrank_euclideanSpace_fin.symm k = l ↔ k = finCongr finrank_euclideanSpace_fin l :=
    fun l => ⟨fun hl => by rw [← hl]; exact Fin.ext rfl, fun hl => by rw [hl]; exact Fin.ext rfl⟩
  have hv : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) q.1.1
        (OrientedFrameBundle.vec q l) =
      (frameHomeomorph n q).2.1 (finCongr finrank_euclideanSpace_fin l) := fun l => by
    rw [frameHomeomorph_apply_snd]
    congr 2
  simp only [hk]
  split_ifs
  · rw [map_add, map_smul, map_smul, hv, hv]
  · rw [map_add, map_smul, map_smul, hv, hv]
  · rw [frameHomeomorph_apply_snd]

/-- The inverse of the trivialisation carries a rotation loop of positive frames of `ℝⁿ`, at a
point `x` of the ball, to a rotation loop of the frame bundle. -/
theorem frameHomeomorph_symm_rotationLoop (x : ClosedBall n) (w : PositiveFrames n)
    (i j : Fin n) (h : i ≠ j) (z : Circle) :
    (frameHomeomorph n).symm (x, PositiveFrames.rotationLoop w i j h z) =
      OrientedFrameBundle.rotationLoop ((frameHomeomorph n).symm (x, w))
        (finCongr finrank_euclideanSpace_fin.symm i) (finCongr finrank_euclideanSpace_fin.symm j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin.symm).injective hij)) z := by
  rw [Homeomorph.symm_apply_eq, frameHomeomorph_rotationLoop]
  have hq : frameHomeomorph n ((frameHomeomorph n).symm (x, w)) = (x, w) :=
    (frameHomeomorph n).apply_symm_apply _
  refine Prod.ext ?_ ?_
  · exact (congrArg Prod.fst hq).symm
  · change PositiveFrames.rotationLoop w i j h z = PositiveFrames.rotationLoop
      (frameHomeomorph n ((frameHomeomorph n).symm (x, w))).2 _ _ _ z
    rw [hq]
    rfl

end ClosedBall

end Manifold
