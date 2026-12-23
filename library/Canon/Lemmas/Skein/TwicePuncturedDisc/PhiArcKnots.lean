/-
The shrinkings of the thickened twice-punctured disc and the pushed-in copies of the curves
`Φ₀`, `Φ₁`, `Φ₃`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.StripPush
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShrink

/-!
# The shrinkings and the knots for the curves `Φ₀`, `Φ₁`, `Φ₃`

The curve `Φ_i` on the boundary of the thickened twice-punctured disc is the boundary of the
band over the standard arc `α_i`: it runs over the upper face above the arc, down the wall at
one end of the arc, over the lower face below the arc and up the wall at the other end.  Pushed
into the thickened disc it becomes an ellipse in a steep plane through the arc, a thin ellipse
around the arc seen from above, which passes from the heights above all links to the heights
below them next to the two ends of the arc; it is recorded with the vertical framing, which is
the framing of the disc that it bounds.

* For `α₀`, the segment from `(-1, 0)` to `(1, 0)` between the two holes, the ellipse has the
  half-axes `15 / 16` and `1 / 4` about the origin, at the height `2 sin θ`.
* For `α₁`, the segment from `(-4, 0)` to `(-3, 0)` between the outer circle and the left hole,
  the ellipse has the half-axes `7 / 16` and `1 / 8` about `(-7 / 2, 0)`, at the height
  `2 sin θ`.
* For `α₃`, the segment from `(0, -4)` to `(0, 4)`, the ellipse has the half-axes `1 / 4` and
  `63 / 16` about the origin, at the height `2 cos θ`.

The links next to which a curve is inserted are first moved out of its way by a shrinking: all
heights are squeezed into `(-1 / 4, 1 / 4)`, and the points near the two ends of the arc are
pushed away from the walls, along the arc.

## Main definitions

* `Skein.TwicePuncturedDisc.ellipseKnot`: the vertically framed knot over an ellipse.
* `Skein.TwicePuncturedDisc.phiZeroShrink`, `phiOneShrink`, `phiThreeShrink`: the shrinkings.
* `Skein.TwicePuncturedDisc.phiZeroBand`, `phiOneBand`, `phiThreeBand`: the bands of the
  pushed-in curves, with `isBandFamily_phiZeroBand`, `isBandFamily_phiOneBand`,
  `isBandFamily_phiThreeBand`.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Knots over ellipses -/

/-- The vertically framed knot over the ellipse with centre `(a, 0)` and half-axes `p` along the
first coordinate and `q` along the second, at the height `h t` over the point of parameter `t`:
the point of parameter `t` lies over `(a + p cos 2πt, q sin 2πt)`. -/
def ellipseKnot (a p q : ℝ) (h : ℝ → ℝ) : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[a + p * cos (angle t), q * sin (angle t)]) h (1 / 4)

/-- The point of the plane under a point of the knot over an ellipse in the interior of the
disc. -/
theorem coe_ellipseKnot_fst {a p q : ℝ} (h : ℝ → ℝ)
    (hmem : ∀ θ : ℝ, !₂[a + p * cos θ, q * sin θ] ∈ Opens.interior twicePuncturedDisc)
    (t s : ℝ) :
    ((ellipseKnot a p q h (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[a + p * cos (2 * π * t), q * sin (2 * π * t)] :=
  coe_toDisc (hmem _)

/-- The height of a point of the knot over an ellipse. -/
theorem ellipseKnot_snd (a p q : ℝ) (h : ℝ → ℝ) (t s : ℝ) :
    (ellipseKnot a p q h (t, s)).2 = h t + 1 / 4 * s :=
  rfl

/-- The vertically framed knot over an ellipse in the interior of the twice-punctured disc, with
a smooth height of period `1`, is a family of bands with one member. -/
theorem isBandFamily_ellipseKnot {a p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1)
    (hmem : ∀ θ : ℝ, !₂[a + p * cos θ, q * sin θ] ∈ Opens.interior twicePuncturedDisc) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => ellipseKnot a p q h := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[a + p * cos (angle t), q * sin (angle t)])
    (c' := fun t => !₂[p * (-sin (2 * π * t) * (2 * π)), q * (cos (2 * π * t) * (2 * π))])
    (h := h) (fun _ => hmem _)
    (contDiff_euclidean_two (by unfold angle; fun_prop) (by unfold angle; fun_prop))
    hh (fun t => ?_) hhp (fun t => ?_) (fun t h0 => ?_) (fun t t' heq => Or.inl ?_)
  · simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul p).const_add a)
      ((hasDerivAt_two_pi_mul t).sin.const_mul q)
  · have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    have hs : sin (2 * π * t) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left hp)).resolve_right hpi
      linarith
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left hq)).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · rw [euclidean_two_eq_iff] at heq
    simp only [angle] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ hp (by linarith [heq.1])) (mul_left_cancel₀ hq heq.2)

/-! ### The three ellipses -/

/-- The ellipse with half-axes `15 / 16` and `1 / 4` about the origin lies in the interior of
the twice-punctured disc, between the two holes. -/
theorem phiZeroEllipse_mem (θ : ℝ) :
    !₂[0 + 15 / 16 * cos θ, 1 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ, neg_one_le_sin θ, sin_le_one θ]

/-- The ellipse with half-axes `7 / 16` and `1 / 8` about `(-7 / 2, 0)` lies in the interior of
the twice-punctured disc, between the outer circle and the left hole. -/
theorem phiOneEllipse_mem (θ : ℝ) :
    !₂[-7 / 2 + 7 / 16 * cos θ, 1 / 8 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ, neg_one_le_sin θ, sin_le_one θ]

/-- The ellipse with half-axes `1 / 4` and `63 / 16` about the origin lies in the interior of
the twice-punctured disc, between the two holes. -/
theorem phiThreeEllipse_mem (θ : ℝ) :
    !₂[0 + 1 / 4 * cos θ, 63 / 16 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ, neg_one_le_sin θ, sin_le_one θ]

/-! ### The bands of the pushed-in curves -/

/-- The band of the curve `Φ₀` pushed into the thickened twice-punctured disc: the knot over the
ellipse with half-axes `15 / 16` and `1 / 4` about the origin, a thin ellipse around the arc
`α₀` between the two holes, at the height `2 sin θ` over the point of angle `θ`, with the
vertical framing.  The upper half of the ellipse is at positive heights and the lower half at
negative heights; near the two points `(± 15 / 16, 0)` of the ellipse, next to the walls of the
two holes, the knot passes from the one to the other. -/
def phiZeroBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ellipseKnot 0 (15 / 16) (1 / 4) fun t => 2 * sin (angle t)

/-- The band of the curve `Φ₁` pushed into the thickened twice-punctured disc: the knot over the
ellipse with half-axes `7 / 16` and `1 / 8` about `(-7 / 2, 0)`, a thin ellipse around the arc
`α₁` between the outer circle and the left hole, at the height `2 sin θ` over the point of angle
`θ`, with the vertical framing.  Near the two points `(-7 / 2 ± 7 / 16, 0)` of the ellipse, next
to the wall of the left hole and next to the outer wall, the knot passes from positive to
negative heights. -/
def phiOneBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ellipseKnot (-7 / 2) (7 / 16) (1 / 8) fun t => 2 * sin (angle t)

/-- The band of the curve `Φ₃` pushed into the thickened twice-punctured disc: the knot over the
ellipse with half-axes `1 / 4` and `63 / 16` about the origin, a thin ellipse around the arc
`α₃` on the vertical axis, at the height `2 cos θ` over the point of angle `θ`, with the vertical
framing.  The right half of the ellipse is at positive heights and the left half at negative
heights; near the two points `(0, ± 63 / 16)` of the ellipse, next to the outer wall, the knot
passes from the one to the other. -/
def phiThreeBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ellipseKnot 0 (1 / 4) (63 / 16) fun t => 2 * cos (angle t)

/-- The point of the plane under a point of the band of `Φ₀`. -/
theorem coe_phiZeroBand_fst (t s : ℝ) :
    ((phiZeroBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[15 / 16 * cos (2 * π * t), 1 / 4 * sin (2 * π * t)] := by
  rw [phiZeroBand, coe_ellipseKnot_fst _ phiZeroEllipse_mem, zero_add]

/-- The height of a point of the band of `Φ₀`. -/
theorem phiZeroBand_snd (t s : ℝ) : (phiZeroBand (t, s)).2 = 2 * sin (2 * π * t) + 1 / 4 * s :=
  rfl

/-- The point of the plane under a point of the band of `Φ₁`. -/
theorem coe_phiOneBand_fst (t s : ℝ) :
    ((phiOneBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-7 / 2 + 7 / 16 * cos (2 * π * t), 1 / 8 * sin (2 * π * t)] := by
  rw [phiOneBand, coe_ellipseKnot_fst _ phiOneEllipse_mem]

/-- The height of a point of the band of `Φ₁`. -/
theorem phiOneBand_snd (t s : ℝ) : (phiOneBand (t, s)).2 = 2 * sin (2 * π * t) + 1 / 4 * s :=
  rfl

/-- The point of the plane under a point of the band of `Φ₃`. -/
theorem coe_phiThreeBand_fst (t s : ℝ) :
    ((phiThreeBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[1 / 4 * cos (2 * π * t), 63 / 16 * sin (2 * π * t)] := by
  rw [phiThreeBand, coe_ellipseKnot_fst _ phiThreeEllipse_mem, zero_add]

/-- The height of a point of the band of `Φ₃`. -/
theorem phiThreeBand_snd (t s : ℝ) :
    (phiThreeBand (t, s)).2 = 2 * cos (2 * π * t) + 1 / 4 * s :=
  rfl

/-- The band of the pushed-in curve `Φ₀` is a family of bands with one member. -/
theorem isBandFamily_phiZeroBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => phiZeroBand :=
  isBandFamily_ellipseKnot (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, sin_add_two_pi]) phiZeroEllipse_mem

/-- The band of the pushed-in curve `Φ₁` is a family of bands with one member. -/
theorem isBandFamily_phiOneBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => phiOneBand :=
  isBandFamily_ellipseKnot (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, sin_add_two_pi]) phiOneEllipse_mem

/-- The band of the pushed-in curve `Φ₃` is a family of bands with one member. -/
theorem isBandFamily_phiThreeBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => phiThreeBand :=
  isBandFamily_ellipseKnot (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, cos_add_two_pi]) phiThreeEllipse_mem

/-! ### The shrinkings -/

/-- The reparametrisation of the horizontal axis for the curve `Φ₀`: it pushes the points next
to `1 / 2` on the right to within `1 / 4` of `1 / 2` and the points next to `-1 / 2` on the
left to within `1 / 4` of `-1 / 2`, and fixes the points of `[-1 / 2, 1 / 2]` and the points
outside `(-5 / 2, 5 / 2)`. -/
def phiZeroProfile (x : ℝ) : ℝ := pushLeft (1 / 2) (pushRight (-1 / 2) x)

/-- The reparametrisation of the horizontal axis for the curve `Φ₁`: it pushes the points next
to `-7 / 2` on either side to within `1 / 4` of `-7 / 2`, and fixes `-7 / 2` and the points
outside `(-11 / 2, -3 / 2)`. -/
def phiOneProfile (x : ℝ) : ℝ := pushLeft (-7 / 2) (pushRight (-7 / 2) x)

/-- The reparametrisation of the vertical axis for the curve `Φ₃`: it pushes the points next to
`7 / 2` from above to within `1 / 4` of `7 / 2` and the points next to `-7 / 2` from below to
within `1 / 4` of `-7 / 2`, and fixes the points of `[-7 / 2, 7 / 2]` and the points outside
`(-11 / 2, 11 / 2)`. -/
def phiThreeProfile (y : ℝ) : ℝ := pushLeft (7 / 2) (pushRight (-7 / 2) y)

/-- The exchange of the two coordinates of the plane. -/
def coordSwap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[p 1, p 0]

/-- The shrinking of the thickened twice-punctured disc that makes room for the curve `Φ₀`: the
point at the height `z` over the point `(x, y)` goes to the point at the height
`arctan z / (2π)` over the point `(x + β(y) (P x - x), y)`.  Here `β` is the cut-off function
of the strip `|y| < 3 / 4`, equal to `1` for `|y| ≤ 5 / 8`, and `P = phiZeroProfile` pushes the
points next to the walls of the two holes at `(1, 0)` and `(-1, 0)` away from these walls. -/
def phiZeroShrink :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap (fun p => stripPush phiZeroProfile (1, p)) fun z => heightSquash (1, z)

/-- The shrinking of the thickened twice-punctured disc that makes room for the curve `Φ₁`: the
point at the height `z` over the point `(x, y)` goes to the point at the height
`arctan z / (2π)` over the point `(x + β(y) (P x - x), y)`.  Here `β` is the cut-off function
of the strip `|y| < 3 / 4`, equal to `1` for `|y| ≤ 5 / 8`, and `P = phiOneProfile` pushes the
points next to the outer wall at `(-4, 0)` and next to the wall of the left hole at `(-3, 0)`
away from these walls. -/
def phiOneShrink :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap (fun p => stripPush phiOneProfile (1, p)) fun z => heightSquash (1, z)

/-- The shrinking of the thickened twice-punctured disc that makes room for the curve `Φ₃`: the
point at the height `z` over the point `(x, y)` goes to the point at the height
`arctan z / (2π)` over the point `(x, y + β(x) (P y - y))`.  Here `β` is the cut-off function
of the strip `|x| < 3 / 4`, equal to `1` for `|x| ≤ 5 / 8`, and `P = phiThreeProfile` pushes the
points next to the outer wall at `(0, 4)` and at `(0, -4)` away from this wall.  It is the push
along the first coordinate carried over by the exchange of the two coordinates. -/
def phiThreeShrink :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap (fun p => coordSwap (stripPush phiThreeProfile (1, coordSwap p)))
    fun z => heightSquash (1, z)

end Skein.TwicePuncturedDisc
