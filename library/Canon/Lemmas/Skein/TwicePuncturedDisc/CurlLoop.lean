/-
The outer loop of the twice-punctured disc with one kink, drawn as a limaçon.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Skein.TwicePuncturedDisc.Loops

/-!
# The kinked outer loop

The loop around both holes of the twice-punctured disc with one kink is drawn here as a limaçon:
in polar coordinates `(r, φ)` about the point `X = (0, -3 / 2)` it is the curve
`r = 12 / 5 + 3 sin φ`, where a negative `r` is measured backwards.  The curve passes twice
through `X`, at the two angles with `sin φ = -4 / 5`; its big loop (`r > 0`) goes once around
both holes, counterclockwise, and its small loop (`r < 0`) lies inside the big one, between the
holes and below them.  The square of the distance to the centre of the disc is
`801 / 100 + 36 / 5 sin φ`.

The framed knot `Skein.TwicePuncturedDisc.curlLoop` is the vertically framed knot over this
curve at the height `-cos φ`: at the double point the branch which ends the big loop is at
height `3 / 5` and passes over the branch which ends the small loop, at height `-3 / 5`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.curlCurve`, `Skein.TwicePuncturedDisc.curlLoop`: the limaçon and the
  framed knot over it.
* `Skein.TwicePuncturedDisc.curlCurve_mem_interior`: the limaçon lies in the interior of the
  twice-punctured disc.
* `Skein.TwicePuncturedDisc.curlCurve_eq_iff`: its only double point is `X`.
-/

open Real TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The limaçon `r = 12 / 5 + 3 sin φ` about the point `(0, -3 / 2)` of the plane, as a closed
curve of period `1`: the point of parameter `t` has the polar angle `φ = 2πt` about
`(0, -3 / 2)`. -/
def curlCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(12 / 5 + 3 * sin (angle t)) * cos (angle t),
    -(3 / 2) + (12 / 5 + 3 * sin (angle t)) * sin (angle t)]

/-- The square of the distance from the centre of the disc to the point of the limaçon of polar
angle `φ` is `801 / 100 + 36 / 5 sin φ`. -/
theorem curlCurve_sq_add_sq (t : ℝ) :
    curlCurve t 0 ^ 2 + curlCurve t 1 ^ 2 = 801 / 100 + 36 / 5 * sin (angle t) := by
  have h := sin_sq_add_cos_sq (angle t)
  simp only [curlCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (12 / 5 + 3 * sin (angle t)) ^ 2 * h

/-- The limaçon lies in the interior of the twice-punctured disc. -/
theorem curlCurve_mem_interior (t : ℝ) : curlCurve t ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq (angle t)
  have hs := sin_le_one (angle t)
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · nlinarith
  · nlinarith [sq_nonneg (sin (angle t) + cos (angle t) + 7 / 10),
      sq_nonneg (sin (angle t) - cos (angle t) - 3 / 2)]
  · nlinarith [sq_nonneg (sin (angle t) - cos (angle t) + 7 / 10),
      sq_nonneg (sin (angle t) + cos (angle t) - 3 / 2)]

/-- The point of the limaçon as a point of the interior of the twice-punctured disc. -/
theorem coe_toDisc_curlCurve (t : ℝ) :
    (toDisc (curlCurve t) : EuclideanSpace ℝ (Fin 2)) = curlCurve t :=
  coe_toDisc (curlCurve_mem_interior t)

/-- The limaçon has period `1`. -/
theorem curlCurve_add_one (t : ℝ) : curlCurve (t + 1) = curlCurve t := by
  have e : angle (t + 1) = angle t + 2 * π := by
    simp only [angle]
    ring
  simp only [curlCurve, e, sin_add_two_pi, cos_add_two_pi]

/-- **The double point of the limaçon.**  Two parameters with the same point of the limaçon
differ by an integer, or they are the two parameters of the double point `(0, -3 / 2)`: there
`sin φ = -4 / 5` and the two values of `cos φ` are opposite, so that the heights `-cos φ` of the
kinked loop differ by `6 / 5`. -/
theorem curlCurve_eq_iff {t t' : ℝ} (h : curlCurve t = curlCurve t') :
    (∃ k : ℤ, t' = t + k) ∨
      (sin (angle t) = -(4 / 5) ∧ sin (angle t') = -(4 / 5) ∧
        cos (angle t') = -cos (angle t) ∧ |cos (angle t)| = 3 / 5) := by
  have h0 : curlCurve t 0 = curlCurve t' 0 := by rw [h]
  have h1 : curlCurve t 1 = curlCurve t' 1 := by rw [h]
  have hsq := curlCurve_sq_add_sq t
  have hsq' := curlCurve_sq_add_sq t'
  rw [h0, h1, hsq'] at hsq
  have hs : sin (angle t') = sin (angle t) := by linarith
  have hc2 : cos (angle t') ^ 2 = cos (angle t) ^ 2 := by
    have e := sin_sq_add_cos_sq (angle t)
    have e' := sin_sq_add_cos_sq (angle t')
    rw [hs] at e'
    linarith
  simp only [curlCurve, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  rw [hs] at h0
  rcases eq_or_ne (cos (angle t')) (cos (angle t)) with hc | hc
  · left
    exact exists_int_eq_add_of_cos_eq_of_sin_eq hc.symm hs.symm
  · right
    have hneg : cos (angle t') = -cos (angle t) := by
      have e : (cos (angle t') - cos (angle t)) * (cos (angle t') + cos (angle t)) = 0 := by
        linear_combination hc2
      rcases mul_eq_zero.1 e with e | e
      · exact absurd (sub_eq_zero.1 e) hc
      · linarith
    have hc0 : cos (angle t) ≠ 0 := by
      intro e
      rw [e, neg_zero] at hneg
      exact hc (hneg.trans e.symm)
    have hr : 12 / 5 + 3 * sin (angle t) = 0 := by
      rw [hneg] at h0
      have e : (12 / 5 + 3 * sin (angle t)) * cos (angle t) = 0 := by linarith
      exact (mul_eq_zero.1 e).resolve_right hc0
    have hs' : sin (angle t) = -(4 / 5) := by linarith
    refine ⟨hs', hs.trans hs', hneg, ?_⟩
    have e := sin_sq_add_cos_sq (angle t)
    rw [hs'] at e
    have e2 : |cos (angle t)| = |(3 / 5 : ℝ)| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] at e2

/-- The outer loop with one kink, as a framed knot in the thickened twice-punctured disc: the
knot with the vertical framing over the limaçon `curlCurve`, at the height `-cos φ` over the
point of polar angle `φ`.  At the double point the branch which arrives from the big loop is at
height `3 / 5`, above the branch which arrives from the small loop, at height `-3 / 5`. -/
def curlLoop : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc (curlCurve t)) (fun t => -cos (angle t)) (1 / 4)

end Skein.TwicePuncturedDisc
