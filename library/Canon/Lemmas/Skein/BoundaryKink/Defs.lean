/-
A kink of a returning arc next to the boundary of the half-plane: the curves and the heights.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Skein.MarkedHalfPlane

/-!
# A kink at the boundary of the half-plane: definitions

The map `(a, b) ↦ (exp (-exp (-κ a) cos (κ b)), exp (-κ a) sin (κ b))`, with `κ = π / 32`, wraps
the plane around the point `(1, 0)` of the open half-plane `x₀ > 0`: the coordinate `b` is an
angle, of period `64`, and the coordinate `a` is minus the logarithm of a radius
(`Skein.BoundaryKink.cyl`).  In these coordinates an arc with one kink is the graph `a = zag b`
of a smooth triangle wave over `-8 ≤ b ≤ 71`: it passes twice over the point `a = 0`, `b ≡ 0`,
going once around the centre in between.  This file defines the kink, the two arcs and the loop
of its two smoothings, and the coordinate ball in which the three pictures differ by the
standard crossing of ribbons and its two smoothings.  Nothing is proved here beyond the first
properties of the functions.

## Main definitions

* `Skein.BoundaryKink.zag`: the smooth triangle wave of period `128`, the identity near `0`.
* `Skein.BoundaryKink.cylX`, `Skein.BoundaryKink.cylY`, `Skein.BoundaryKink.cyl`: the wrapping.
* `Skein.BoundaryKink.kinkX`, `Skein.BoundaryKink.kinkY`, `Skein.BoundaryKink.kinkH`: the kink
  and its heights; `Skein.BoundaryKink.slideP`, `Skein.BoundaryKink.slideQ`: the ends of the
  shorter and shorter pieces of the kink which join it to an arc without double point.
* `Skein.BoundaryKink.outX`, `Skein.BoundaryKink.outY`, `Skein.BoundaryKink.outH`: the arc of the
  `A`-smoothing, lowered by `1`.
* `Skein.BoundaryKink.loopCurve`, `Skein.BoundaryKink.loopHeight`: the loop of the
  `A`-smoothing.
* `Skein.BoundaryKink.turnB`, `Skein.BoundaryKink.turnX`, `Skein.BoundaryKink.turnY`,
  `Skein.BoundaryKink.turnH`: the arc of the `B`-smoothing.
* `Skein.BoundaryKink.kinkBall`: the coordinate ball
  `(u, v, z) ↦ (cyl (u - v) (u + v), z + v - u)`.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand

/-! ### The triangle wave -/

/-- The smooth triangle wave at the scale `32`: a smooth odd function which is the identity on
`[-64/3, 64/3]` and changes sign under the shift by `64`. -/
def zag (b : ℝ) : ℝ :=
  32 * triangleWave (b / 32)

/-- The triangle wave is smooth. -/
theorem contDiff_zag : ContDiff ℝ ∞ zag :=
  contDiff_const.mul (contDiff_triangleWave.comp (contDiff_id.div_const 32))

/-- The derivative of the triangle wave is the square wave. -/
theorem hasDerivAt_zag (b : ℝ) : HasDerivAt zag (squareWave (b / 32)) b := by
  have h1 : HasDerivAt (fun b : ℝ => b / 32) (1 / 32) b := (hasDerivAt_id b).div_const 32
  have h2 := ((hasDerivAt_triangleWave (b / 32)).comp b h1).const_mul 32
  have e : 32 * (squareWave (b / 32) * (1 / 32)) = squareWave (b / 32) := by ring
  rw [e] at h2
  exact h2

/-- The triangle wave is the identity on `[-64/3, 64/3]`. -/
theorem zag_of_abs_le {b : ℝ} (h : |b| ≤ 64 / 3) : zag b = b := by
  unfold zag
  rw [triangleWave_of_abs_le]
  · ring
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), div_le_iff₀ (by norm_num)]
    linarith

/-- The triangle wave is odd. -/
theorem zag_neg (b : ℝ) : zag (-b) = -zag b := by
  unfold zag
  rw [neg_div, triangleWave_neg]
  ring

/-- The triangle wave changes sign under the shift by `64`. -/
theorem zag_add (b : ℝ) : zag (b + 64) = -zag b := by
  unfold zag
  have e : (b + 64) / 32 = b / 32 + 2 := by ring
  rw [e, triangleWave_add_two]
  ring

/-- The triangle wave is symmetric about `32`. -/
theorem zag_sub (b : ℝ) : zag (64 - b) = zag b := by
  have e : 64 - b = -b + 64 := by ring
  rw [e, zag_add, zag_neg, neg_neg]

/-- On `[128/3, 256/3]` the triangle wave is `b ↦ 64 - b`. -/
theorem zag_of_abs_sub_le {b : ℝ} (h : |b - 64| ≤ 64 / 3) : zag b = 64 - b := by
  have e : b = (b - 64) + 64 := by ring
  rw [e, zag_add, zag_of_abs_le h]
  ring

/-- The triangle wave is bounded by the absolute value of its argument. -/
theorem abs_zag_le (b : ℝ) : |zag b| ≤ |b| := by
  unfold zag
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  have h := abs_triangleWave_le (b / 32)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h
  linarith

/-- Between `64/3` and `32` in absolute value, the triangle wave is at least `64/3` in absolute
value. -/
theorem le_abs_zag {b : ℝ} (h1 : 64 / 3 ≤ |b|) (h2 : |b| ≤ 32) : 64 / 3 ≤ |zag b| := by
  unfold zag
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  have h := two_thirds_le_abs_triangleWave (x := b / 32)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), le_div_iff₀ (by norm_num)]
        linarith)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), div_le_iff₀ (by norm_num)]
        linarith)
  linarith

/-- On `[3, 61]` the triangle wave is at least `3`. -/
theorem three_le_zag {b : ℝ} (h1 : 3 ≤ b) (h2 : b ≤ 61) : 3 ≤ zag b := by
  have key : ∀ c : ℝ, 3 ≤ c → c ≤ 32 → 3 ≤ zag c := by
    intro c hc1 hc2
    by_cases hc : c ≤ 64 / 3
    · rw [zag_of_abs_le (by rw [abs_of_nonneg (by linarith)]; exact hc)]
      exact hc1
    · have hc' : 64 / 3 ≤ |c| := by rw [abs_of_nonneg (by linarith)]; linarith
      have h := le_abs_zag hc' (by rw [abs_of_nonneg (by linarith)]; exact hc2)
      have hmono : zag 0 ≤ zag c := by
        unfold zag
        have := monotoneOn_triangleWave (a := 0 / 32) (b := c / 32)
          ⟨by norm_num, by norm_num⟩
          ⟨by rw [le_div_iff₀ (by norm_num)]; linarith,
            by rw [div_le_iff₀ (by norm_num)]; linarith⟩
          (by rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith)
        linarith
      rw [zag_of_abs_le (by norm_num)] at hmono
      rw [abs_of_nonneg hmono] at h
      linarith
  by_cases hb : b ≤ 32
  · exact key b h1 hb
  · rw [← zag_sub]
    exact key (64 - b) (by linarith) (by linarith)

/-! ### The wrapping of the plane around a point of the half-plane -/

/-- The first coordinate of the point of the half-plane with cylinder coordinates `(a, b)`. -/
def cylX (a b : ℝ) : ℝ :=
  exp (-(exp (-(π / 32 * a)) * cos (π / 32 * b)))

/-- The second coordinate of the point of the half-plane with cylinder coordinates `(a, b)`. -/
def cylY (a b : ℝ) : ℝ :=
  exp (-(π / 32 * a)) * sin (π / 32 * b)

/-- The point of the open half-plane with cylinder coordinates `(a, b)`: in the plane with
coordinates `(log x₀, x₁)` it lies at the distance `exp (-π a / 32)` from the origin, in the
direction of the angle `π - π b / 32`. -/
def cyl (a b : ℝ) : EuclideanHalfSpace 2 :=
  pt (cylX a b) (cylY a b)

/-- The first coordinate is positive. -/
theorem cylX_pos (a b : ℝ) : 0 < cylX a b :=
  exp_pos _

/-- The first coordinate of a point given in cylinder coordinates. -/
theorem cyl_val_zero (a b : ℝ) : (cyl a b).val 0 = cylX a b := by
  rw [cyl, pt_val_zero, max_eq_left (cylX_pos a b).le]

/-- The second coordinate of a point given in cylinder coordinates. -/
theorem cyl_val_one (a b : ℝ) : (cyl a b).val 1 = cylY a b := by
  rw [cyl, pt_val_one]

/-- The first coordinate is a smooth function of the cylinder coordinates. -/
theorem contDiff_cylX : ContDiff ℝ ∞ fun p : ℝ × ℝ => cylX p.1 p.2 := by
  unfold cylX
  fun_prop

/-- The second coordinate is a smooth function of the cylinder coordinates. -/
theorem contDiff_cylY : ContDiff ℝ ∞ fun p : ℝ × ℝ => cylY p.1 p.2 := by
  unfold cylY
  fun_prop

/-! ### The kink -/

/-- The first coordinate of the kink: the point of parameter `b` has the cylinder coordinates
`(zag b, b)`. -/
def kinkX (b : ℝ) : ℝ :=
  cylX (zag b) b

/-- The second coordinate of the kink. -/
def kinkY (b : ℝ) : ℝ :=
  cylY (zag b) b

/-- The height of the kink: the first passage over the double point, at `b = 0`, is at the
height `1`, the second, at `b = 64`, at the height `-1`. -/
def kinkH (b : ℝ) : ℝ :=
  -zag b + hill b - hill (b - 64)

/-- The first parameter of the piece of the kink at the time `τ` of the slide. -/
def slideP (τ : ℝ) : ℝ :=
  -8 + 17 / 2 * τ

/-- The last parameter of the piece of the kink at the time `τ` of the slide. -/
def slideQ (τ : ℝ) : ℝ :=
  71 - 8 * τ

/-- The first coordinate of the kink is smooth. -/
theorem contDiff_kinkX : ContDiff ℝ ∞ kinkX :=
  contDiff_cylX.comp (contDiff_zag.prodMk contDiff_id)

/-- The second coordinate of the kink is smooth. -/
theorem contDiff_kinkY : ContDiff ℝ ∞ kinkY :=
  contDiff_cylY.comp (contDiff_zag.prodMk contDiff_id)

/-- The height of the kink is smooth. -/
theorem contDiff_kinkH : ContDiff ℝ ∞ kinkH :=
  (contDiff_zag.neg.add contDiff_hill).sub (contDiff_hill.comp (contDiff_id.sub contDiff_const))

/-- The first coordinate of the kink is positive. -/
theorem kinkX_pos (b : ℝ) : 0 < kinkX b :=
  cylX_pos _ _

/-! ### The arc of the `A`-smoothing -/

/-- The first coordinate of the arc of the `A`-smoothing: the point of parameter `b` has the
cylinder coordinates `(-smoothAbs b, b)`. -/
def outX (b : ℝ) : ℝ :=
  cylX (-smoothAbs b) b

/-- The second coordinate of the arc of the `A`-smoothing. -/
def outY (b : ℝ) : ℝ :=
  cylY (-smoothAbs b) b

/-- The height of the arc of the `A`-smoothing, lowered by `1`. -/
def outH (b : ℝ) : ℝ :=
  smoothAbs b - 1

/-- The first coordinate of the arc of the `A`-smoothing is smooth. -/
theorem contDiff_outX : ContDiff ℝ ∞ outX :=
  contDiff_cylX.comp (contDiff_smoothAbs.neg.prodMk contDiff_id)

/-- The second coordinate of the arc of the `A`-smoothing is smooth. -/
theorem contDiff_outY : ContDiff ℝ ∞ outY :=
  contDiff_cylY.comp (contDiff_smoothAbs.neg.prodMk contDiff_id)

/-- The height of the arc of the `A`-smoothing is smooth. -/
theorem contDiff_outH : ContDiff ℝ ∞ outH :=
  contDiff_smoothAbs.sub contDiff_const

/-- The first coordinate of the arc of the `A`-smoothing is positive. -/
theorem outX_pos (b : ℝ) : 0 < outX b :=
  cylX_pos _ _

/-! ### The loop of the `A`-smoothing -/

/-- The loop of the `A`-smoothing: the point of parameter `s` has the cylinder coordinates
`(smoothAbs (zag b), b)` with `b = 32 - 64 s`, so that it lies in the direction of the angle
`2 π s` from the centre, at a distance less than `1`. -/
def loopCurve (s : ℝ) : EuclideanHalfSpace 2 :=
  cyl (smoothAbs (zag (32 - 64 * s))) (32 - 64 * s)

/-- The height of the loop of the `A`-smoothing. -/
def loopHeight (s : ℝ) : ℝ :=
  -smoothAbs (zag (32 - 64 * s))

/-! ### The arc of the `B`-smoothing -/

/-- The second cylinder coordinate of the arc of the `B`-smoothing: it is `t` on the first tail,
`-smoothAbs t` where the arc first turns, `-t` along the loop, which is run through backwards,
`smoothAbs (t - 64) - 64` where the arc turns again, and `t - 128` on the last tail. -/
def turnB (t : ℝ) : ℝ :=
  -smoothAbs t + smoothAbs (t - 64) + t - 64

/-- The first coordinate of the arc of the `B`-smoothing: the point of parameter `t` has the
cylinder coordinates `(zag t, turnB t)`. -/
def turnX (t : ℝ) : ℝ :=
  cylX (zag t) (turnB t)

/-- The second coordinate of the arc of the `B`-smoothing. -/
def turnY (t : ℝ) : ℝ :=
  cylY (zag t) (turnB t)

/-- The height of the arc of the `B`-smoothing. -/
def turnH (t : ℝ) : ℝ :=
  -zag t

/-- The second cylinder coordinate of the arc of the `B`-smoothing is smooth. -/
theorem contDiff_turnB : ContDiff ℝ ∞ turnB :=
  ((contDiff_smoothAbs.neg.add (contDiff_smoothAbs.comp (contDiff_id.sub contDiff_const))).add
    contDiff_id).sub contDiff_const

/-- The first coordinate of the arc of the `B`-smoothing is smooth. -/
theorem contDiff_turnX : ContDiff ℝ ∞ turnX :=
  contDiff_cylX.comp (contDiff_zag.prodMk contDiff_turnB)

/-- The second coordinate of the arc of the `B`-smoothing is smooth. -/
theorem contDiff_turnY : ContDiff ℝ ∞ turnY :=
  contDiff_cylY.comp (contDiff_zag.prodMk contDiff_turnB)

/-- The height of the arc of the `B`-smoothing is smooth. -/
theorem contDiff_turnH : ContDiff ℝ ∞ turnH :=
  contDiff_zag.neg

/-- The first coordinate of the arc of the `B`-smoothing is positive. -/
theorem turnX_pos (t : ℝ) : 0 < turnX t :=
  cylX_pos _ _

/-! ### The coordinate ball -/

/-- The coordinate ball of the kink: the point `(u, v, z)` goes to the point over
`cyl (u - v) (u + v)` at the height `z + v - u`.  The first coordinate axis goes to the first
passage of the kink through its double point and the second axis to the second passage. -/
def kinkBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (cyl (p 0 - p 1) (p 0 + p 1), p 2 + (p 1 - p 0))

end Skein.BoundaryKink
