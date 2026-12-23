import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The standard orientation of the closed unit ball

The proofs chart the closed unit ball of `ℝⁿ`, `n ≥ 1`, by two inversions, as `Manifold.ClosedBall`.
The charts of `Published2.ClosedBall` are all smooth parametrisations of its pieces by pieces of the
half-space.  The identity is a diffeomorphism between the two, and it carries the standard
orientation of the first to that of the second.

## Main definitions and results

* `Published.Links.ClosedBallOrientation.diffeomorph`: the identity of the ball.
* `Published.Links.ClosedBallOrientation.preserves_diffeomorph_iff`: the orientations.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace Published.Links.ClosedBallOrientation

variable (n : ℕ) [NeZero n]

/-- The identity of the closed unit ball of `ℝⁿ`, from the charts given by inversions to those given
by the smooth parametrisations of its pieces. -/
def diffeomorph : Manifold.ClosedBall n ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ Published2.ClosedBall n where
  toFun x := Published2.ClosedBall.mk x.val x.norm_val_le
  invFun x := Manifold.ClosedBall.mk x.val (mem_closedBall_zero_iff.1 x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := Published2.ClosedBall.isSmoothDomain.contMDiff_of_comp
    Manifold.ClosedBall.contMDiff_val
  contMDiff_invFun := Manifold.ClosedBall.contMDiff_mk (m := ⊤)
    Published2.ClosedBall.isSmoothDomain.contMDiff fun x => mem_closedBall_zero_iff.1 x.2

/-- The identity preserves the standard orientations. -/
theorem preserves_diffeomorph :
    (Manifold.ClosedBall.orientation n).Preserves (Published2.ClosedBall.orientation n)
      (diffeomorph n) := fun x =>
  Orientation.PreservesAt.of_comp_left (Published2.ClosedBall.preserves_val (diffeomorph n x))
    (Manifold.ClosedBall.preserves_val x)
    ((Published2.ClosedBall.isSmoothDomain.contMDiff _).mdifferentiableAt (by simp))
    (((diffeomorph n).contMDiff x).mdifferentiableAt (by simp))

/-- **The standard orientation of the closed unit ball.**  The orientation of `Manifold.ClosedBall`
is the one that the identity carries to the standard orientation of the ball. -/
theorem preserves_diffeomorph_iff (o : Manifold.Orientation (𝓡∂ n) (Manifold.ClosedBall n)) :
    o.Preserves (Published2.ClosedBall.orientation n) (diffeomorph n) ↔
      o = Manifold.ClosedBall.orientation n :=
  ⟨fun h => h.eq_left (preserves_diffeomorph n), fun h => h ▸ preserves_diffeomorph n⟩

end Published.Links.ClosedBallOrientation
