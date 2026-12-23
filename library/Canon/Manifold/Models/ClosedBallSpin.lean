/-
A spin structure of the closed unit ball of dimension four.
-/
import Canon.Manifold.Models.ClosedBallRotation
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# A spin structure of the four-ball

The oriented frame bundle of the closed unit ball of `ℝ⁴` is the product of the ball and the
space of positive frames of `ℝ⁴`.  The homomorphism from the fundamental group of the space of
positive frames to `{1, -1}` that is `-1` on the rotation loops, composed with the projection,
is a spin structure of the ball.

## Main definitions and results

* `Manifold.ClosedBall.frameVectors n`: the projection of the frame bundle of the ball to the
  space of positive frames of `ℝⁿ`.
* `Manifold.ClosedBall.nonempty_spinStructure_four`: the closed unit ball of `ℝ⁴` has a spin
  structure at every base frame.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ} [NeZero n]

variable (n) in
/-- The projection of the oriented frame bundle of the closed ball to the space of positive
frames of `ℝⁿ`: a frame goes to the images of its vectors under the differential of the
inclusion. -/
def frameVectors : C(OrientedFrameBundle (orientation n), PositiveFrames n) :=
  ⟨fun q => (frameHomeomorph n q).2, continuous_snd.comp (frameHomeomorph n).continuous⟩

theorem frameVectors_apply (q : OrientedFrameBundle (orientation n)) :
    frameVectors n q = (frameHomeomorph n q).2 :=
  rfl

/-- The projection to the positive frames carries rotation loops to rotation loops. -/
theorem frameVectors_comp_rotationLoop (q : OrientedFrameBundle (orientation n))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (h : i ≠ j) :
    (frameVectors n).comp (OrientedFrameBundle.rotationLoop q i j h) =
      PositiveFrames.rotationLoop (frameVectors n q)
        (finCongr finrank_euclideanSpace_fin i) (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) :=
  ContinuousMap.ext fun z => congrArg Prod.snd (frameHomeomorph_rotationLoop q i j h z)

/-- The closed unit ball of `ℝ⁴`, with its standard orientation, has a spin structure at every
base frame. -/
theorem nonempty_spinStructure_four (q₀ : OrientedFrameBundle (orientation 4)) :
    Nonempty (SpinStructureB (orientation 4) q₀) := by
  obtain ⟨ξ, hξ⟩ := PositiveFrames.exists_monoidHom_four (frameVectors 4 q₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map (frameVectors 4) q₀), fun q i j h g hg => ?_⟩⟩
  rw [MonoidHom.comp_apply]
  have h1 := hg.map (frameVectors 4)
  rw [frameVectors_comp_rotationLoop] at h1
  exact hξ _ _ _ _ _ h1

end ClosedBall

end Manifold
