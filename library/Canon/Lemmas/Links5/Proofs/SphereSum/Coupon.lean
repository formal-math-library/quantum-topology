/-
The legs of the coupons in the sums of the proofs are straight.
-/
import Canon.Lemmas.Links5.Proofs.SphereSum.Row
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon

/-!
# Balls with one coupon

A ball of a sum can hold one coupon with radial legs, which lie below the coupon in the first ball
and above it in the second. These legs are straight.

## Main results

* `Links5.SphereSum.isStraightInBall_of_bottom`, `Links5.SphereSum.isStraightInBall_of_top`: **the
  legs of a coupon are straight** in the ball.
* `Links5.SphereSum.showsRowInCollar_of_bottom`: they cross the collar in a row.
-/

open Set Metric
open Canon (ColouredTriple UnrolledWeightModule TangleEnd CouponColour CouponLabel collarShell)
open Canon.Skein
open Canon.Skein.RibbonTangle (IsEnd)
open scoped Manifold

noncomputable section

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The legs of a coupon in the capped ball are straight and framed to the left in the plane. -/
theorem couponPicture_straight
    (l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} (hd : d ∈ (couponPicture l).ribbons) :
    IsFramedLeft d ∧ ∃ p : l.Port, ∃ s > (0 : ℝ), ∃ c : ℝ,
      d.framed.proj = s • legDirection (l.portPoint p) ∧ IsEnd d (l.portEnd p) ∧
        (d.direction.2 : E3) = c • legDirection (l.portPoint p) := by
  obtain ⟨p, s, c, hs, -, hc, rfl⟩ := hd
  have hs : 0 < s := by linarith
  set w := legDirection (l.portPoint p) with hw
  have hw1 : w 1 = 2 * (l.portPoint p).2 - 1 := by simp [w, legDirection]
  rw [← hw1] at hc
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hc
  refine ⟨⟨by simp [coord, couponLegFraming], ?_⟩, p, s, hs, c, rfl, ⟨rfl, ?_⟩, rfl⟩
  · have hθ := legBend_nonneg (‖s • w‖ ^ 2 / (‖s • w‖ ^ 2 + 4))
    have h : 0 < c * w 1 * -leftSign (l.portEnd p).2 * (s * ((1 + ‖w‖) / ‖w‖)) *
        (1 + w 0 ^ 2 * legBend (‖s • w‖ ^ 2 / (‖s • w‖ ^ 2 + 4))) := by positivity
    simp [coord, couponLegFraming]
    linear_combination h
  · rcases hb : (l.portEnd p).2 <;> simp [hb, leftSign, coord] at hc ⊢ <;> linarith

variable {Y : ColouredTriple r} {φ : E3 → Y.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))}

/-- The legs below a coupon are straight. -/
theorem isStraightInBall_of_bottom {f : CouponColour (UnrolledWeightModule r) t []}
    (h : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map φ) :
    IsStraightInBall Y φ t (radialPlace t.length) (-1) := by
  refine ⟨_, h, fun d hd => ?_⟩
  obtain ⟨hl, j | j, s, hs, c, h1, h2, h3⟩ := couponPicture_straight _ hd
  · have hw : legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel _ _) (.inl j)) =
        !₂[radialPlace t.length j, -1, 0] := by
      simp [legDirection, CouponLabel.portPoint, radialPlace]
    rw [hw] at h1 h3
    exact ⟨hl, fun _ => ⟨j, s, hs, c, h1, h2, h3⟩⟩
  · exact j.elim0

/-- The legs above a coupon are straight. -/
theorem isStraightInBall_of_top {g : CouponColour (UnrolledWeightModule r) [] t}
    (h : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map φ) :
    IsStraightInBall Y φ t (radialPlace t.length) 1 := by
  refine ⟨_, h, fun d hd => ?_⟩
  obtain ⟨hl, j | j, s, hs, c, h1, h2, h3⟩ := couponPicture_straight _ hd
  · exact j.elim0
  · have hw : legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel _ _) (.inr j)) =
        !₂[radialPlace t.length j, 1, 0] := by
      simp [legDirection, CouponLabel.portPoint, radialPlace]
      norm_num
    rw [hw] at h1 h3
    exact ⟨hl, fun _ => ⟨j, s, hs, c, h1, h2, h3⟩⟩

/-- Below a coupon the ribbons cross the collar in a row. -/
theorem showsRowInCollar_of_bottom (hφ : Function.Injective φ)
    {f : CouponColour (UnrolledWeightModule r) t []}
    (h : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map φ) :
    Y.ShowsRowInCollar φ t (radialPlace t.length) := by
  have hs : φ '' collarShell ⊆ φ '' closedBall 0 4 := image_mono fun v hv =>
    mem_closedBall_zero_iff.2 (le_of_lt hv.2)
  refine ⟨_, isRadialRow_couponPicture f, ?_⟩
  nth_rw 2 [← preimage_image_eq collarShell hφ]
  rw [← RibbonPicture.restrict_map, ← h]
  exact Prod.ext (Set.ext fun d => ⟨fun hd => ⟨⟨hd.1, hs hd.2⟩, hd.2⟩, fun hd => ⟨hd.1.1, hd.2⟩⟩)
    (Set.ext fun c => ⟨fun ⟨hc, q, hq⟩ => ⟨⟨hc, q, hs hq⟩, q, hq⟩, fun hc => ⟨hc.1.1, hc.2⟩⟩)

end Links5.SphereSum
