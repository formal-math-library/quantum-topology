import Canon.Published3.Knot.RolfsenTwist.Witnesses.Sphere
import Canon.Surgery.Witnesses.UnknotTwist

/-!
# The twists of the exterior of the unknot are Rolfsen twists

The proofs use the twist of order `q` of the exterior of a tube around a great circle of the
3-sphere.  It is the restriction of a Rolfsen twist of order `q` along this circle.

## Main result

* `exists_isRolfsenTwist`
-/

namespace Published3.Links.TubeTwist

open Metric RolfsenTwist Surgery.Unknot

/-- **The twist of the exterior of the unknot.**  In the chart by stereographic projection, where
the unit circle of the horizontal plane is the great circle, a Rolfsen twist of order `q` of the
3-sphere acts on the exterior of the tube as the twist of the proofs. -/
theorem exists_isRolfsenTwist (q : ℤ) :
    ∃ T : Equiv.Perm (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsRolfsenTwist (fun p : ℂ × ℝ => Knot.stereoInv !₂[p.1.re, p.1.im, p.2]) q T ∧
        ∀ x : (Knot.SphereTube.tube 0).exterior, T x = tubeTwist q x := by
  refine ⟨sphereTwist q, isRolfsenTwist_sphereTwist q, fun x => ?_⟩
  let y : Exterior := Homeomorph.setCongr exterior_tube_zero x
  have hw : Complex.exp (Complex.arg (sndCoord x) * Complex.I) = y.dir := by
    have h0 : (‖sndCoord x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 y.norm_wCoord_pos.ne'
    refine (eq_div_iff h0).2 ?_
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  refine Subtype.ext ?_
  change mulFst (Complex.exp (Complex.arg (sndCoord x) * Complex.I) ^ q) x =
    !₂[(y.twistCoord q).re, (y.twistCoord q).im, y.1.1 2, y.1.1 3]
  rw [hw, Exterior.twistCoord, Circle.coe_zpow, mul_comm]
  rfl

end Published3.Links.TubeTwist
