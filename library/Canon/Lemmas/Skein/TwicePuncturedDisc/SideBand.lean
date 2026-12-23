/-
A loop around the right hole of the twice-punctured disc and its shrunk copy.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourKnot

/-!
# The loop around the right hole and its shrunk copy

The loop around the right hole of the twice-punctured disc is taken over the circle of radius
`7 / 4` about `(2, 0)`, which the shrinking `Skein.TwicePuncturedDisc.phiFourShrink` moves only
vertically.

## Main definitions and results

* `Skein.TwicePuncturedDisc.sideBand`, `Skein.TwicePuncturedDisc.isBandFamily_sideBand`: the band
  of the loop around the right hole.
* `Skein.TwicePuncturedDisc.coe_phiFourShrink_sideBand_fst`,
  `Skein.TwicePuncturedDisc.phiFourShrink_sideBand_snd`: the shrunk copy of the band.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The circle of radius `7 / 4` about `(2, 0)` lies in the interior of the twice-punctured
disc. -/
theorem sideCircle_mem (θ : ℝ) :
    !₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The band of a loop around the right hole: the knot with the vertical framing, at the height
`0`, over the circle of radius `7 / 4` about `(2, 0)`. -/
def sideBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[2 + 7 / 4 * cos (angle t), 7 / 4 * sin (angle t)])
    (fun _ => 0) (1 / 4)

/-- The point of the plane under a point of the band `sideBand`. -/
theorem coe_sideBand_fst (t s : ℝ) :
    ((sideBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 7 / 4 * cos (2 * π * t), 7 / 4 * sin (2 * π * t)] :=
  coe_toDisc (sideCircle_mem _)

/-- The height of a point of the band `sideBand`. -/
theorem sideBand_snd (t s : ℝ) : (sideBand (t, s)).2 = 1 / 4 * s := by
  simp [sideBand, verticalBand]

/-- The band `sideBand` is a family of bands with one member. -/
theorem isBandFamily_sideBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => sideBand := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[2 + 7 / 4 * cos (angle t), 7 / 4 * sin (angle t)])
    (c' := fun t => !₂[7 / 4 * (-sin (2 * π * t) * (2 * π)),
      7 / 4 * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => sideCircle_mem _)
    (contDiff_euclidean_two (by unfold angle; fun_prop) (by unfold angle; fun_prop))
    contDiff_const (fun t => ?_) (fun _ => rfl) (fun t => ?_) (fun t h0 => ?_)
    (fun t t' heq => Or.inl ?_)
  · simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (7 / 4)).const_add 2)
      ((hasDerivAt_two_pi_mul t).sin.const_mul (7 / 4))
  · have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    have hs : sin (2 * π * t) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left (by norm_num))).resolve_right hpi
      linarith
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left (by norm_num))).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · rw [euclidean_two_eq_iff] at heq
    simp only [angle] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])

/-- The pushes of the plane by the profile of the curve `Φ₄` fix the circle of radius `7 / 4`
about `(2, 0)`: inside the strip `|y| < 3 / 4` its points have `x < 1 / 2` or `x > 7 / 2`. -/
theorem stripPush_sideCircle (u θ : ℝ) :
    stripPush phiFourProfile (u, !₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ]) =
      !₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ] := by
  have hcs := sin_sq_add_cos_sq θ
  have h0 : (!₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ] : EuclideanSpace ℝ (Fin 2)) 0 =
      2 + 7 / 4 * cos θ := rfl
  have h1 : (!₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ] : EuclideanSpace ℝ (Fin 2)) 1 =
      7 / 4 * sin θ := rfl
  rcases le_or_gt (3 / 4) |7 / 4 * sin θ| with hy | hy
  · exact stripPush_of_le_abs _ _ (by rw [h1]; exact hy)
  · rw [abs_lt] at hy
    have hs : sin θ ^ 2 < 9 / 49 := by nlinarith
    have hc : 40 / 49 < cos θ ^ 2 := by linarith
    rcases le_or_gt (cos θ) 0 with hneg | hpos
    · have hc' : cos θ < -6 / 7 := by nlinarith
      refine stripPush_phiFourProfile_of_mem u ?_
      rw [h0]
      exact ⟨by linarith [neg_one_le_cos θ], by linarith⟩
    · have hc' : 6 / 7 < cos θ := by nlinarith
      refine stripPush_of_eq u ?_
      rw [h0, phiFourProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]

/-- The point of the plane under the shrunk band of the loop around the right hole. -/
theorem coe_phiFourShrink_sideBand_fst (t s : ℝ) :
    ((phiFourShrink (sideBand (t, s))).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 7 / 4 * cos (2 * π * t), 7 / 4 * sin (2 * π * t)] := by
  rw [coe_phiFourShrink_fst, coe_sideBand_fst, stripPush_sideCircle]

/-- The height of a point of the shrunk band of the loop around the right hole. -/
theorem phiFourShrink_sideBand_snd (t s : ℝ) :
    (phiFourShrink (sideBand (t, s))).2 = heightSquash (1, 1 / 4 * s) := by
  rw [phiFourShrink_snd, sideBand_snd]

/-- The squeezed height `1 / 4` is positive and less than `1 / 4`. -/
theorem heightSquash_one_quarter :
    0 < heightSquash (1, 1 / 4 * 1) ∧ heightSquash (1, 1 / 4 * 1) < 1 / 4 ∧
      heightSquash (1, 1 / 4 * -1) = -heightSquash (1, 1 / 4 * 1) := by
  have hpi := pi_pos
  have h1 : 0 < arctan (1 / 4 * 1) := arctan_pos.2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [heightSquash_one]
    positivity
  · have := abs_heightSquash_one_lt (1 / 4 * 1)
    exact (abs_lt.1 this).2
  · rw [heightSquash_one, heightSquash_one, mul_neg, arctan_neg, neg_div]

end Skein.TwicePuncturedDisc
