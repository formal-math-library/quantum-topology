/-
The shrinking of the thickened twice-punctured disc and the pushed-in copy of the curve `Φ₄`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourPush
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShrink

/-!
# The shrinking and the tilted circles for the curve `Φ₄`

The curve `Φ₄` on the boundary of the thickened twice-punctured disc runs over the upper face
above the left hole, down the wall of the right hole at `(1, 0)`, over the lower face below the
left hole and up the outer wall at `(-4, 0)`.  Pushed into the thickened disc it becomes a
tilted round circle about the left hole: a knot over the circle of radius `39 / 16` about
`(-3 / 2, 0)`, with the vertical framing.  This file treats the knots over this circle at an
arbitrary smooth height of period `1`.

The links next to which the curve is inserted are first moved out of its way by the shrinking
`Skein.TwicePuncturedDisc.phiFourShrink`: all heights are squeezed into `(-1 / 4, 1 / 4)`, and
the points near the two places where the curve changes faces are pushed away from the walls.
The shrinking is a smooth orientation-preserving embedding of the thickened disc into itself,
isotopic to the identity, and its range does not meet a knot over the circle that comes close to
the height `0` only next to the two walls.

## Main definitions and results

* `Skein.TwicePuncturedDisc.phiFourShrink`: the shrinking.
* `Skein.TwicePuncturedDisc.map_phiFourShrink`: it induces the identity of the skein module.
* `Skein.TwicePuncturedDisc.isBandFamily_phiFourCircle`: a knot over the circle is a family of
  bands.
* `Skein.TwicePuncturedDisc.disjoint_range_phiFourShrink_of_height`: the range of the shrinking
  does not meet a knot over the circle whose height is small only where the circle is close to
  the horizontal axis.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The shrinking -/

/-- The shrinking of the thickened twice-punctured disc that makes room for the curve `Φ₄`: the
point at the height `z` over the point `(x, y)` goes to the point at the height
`arctan z / (2π)` over the point `(x + β(y) (P x - x), y)`.  Here `β` is the cut-off function
of the strip `|y| < 3 / 4`, equal to `1` for `|y| ≤ 5 / 8`, and `P` pushes the points next to
`1 / 2` on the right to within `1 / 4` of `1 / 2` and the points next to `-7 / 2` on the left to
within `1 / 4` of `-7 / 2`. -/
def phiFourShrink :
    Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ofPlaneMap (fun p => stripPush phiFourProfile (1, p)) fun z => heightSquash (1, z)

/-- The parameter `1` of the families of pushes lies in `[0, 1]`. -/
theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The point of the plane under the image of a point by the shrinking. -/
theorem coe_phiFourShrink_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    ((phiFourShrink q).1 : EuclideanSpace ℝ (Fin 2)) = stripPush phiFourProfile (1, q.1) :=
  coe_ofPlaneMap_fst (fun _ hp => stripPush_phiFourProfile_mem one_mem_Icc hp) _ q

/-- The height of the image of a point by the shrinking. -/
theorem phiFourShrink_snd (q : Opens.interior twicePuncturedDisc × ℝ) :
    (phiFourShrink q).2 = heightSquash (1, q.2) :=
  rfl

/-- The shrinking is smooth. -/
theorem contMDiff_phiFourShrink :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ phiFourShrink :=
  contMDiff_ofPlaneMap
    ((contDiff_stripPush contDiff_phiFourProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiFourProfile_mem one_mem_Icc hp)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))

/-- The shrinking is injective. -/
theorem injective_phiFourShrink : Injective phiFourShrink :=
  injective_ofPlaneMap (fun _ hp => stripPush_phiFourProfile_mem one_mem_Icc hp)
    (injective_stripPush strictMono_phiFourProfile one_mem_Icc).injOn
    (strictMono_heightSquash one_mem_Icc).injective

/-- The shrinking preserves the orientation of the thickened disc. -/
theorem preserves_phiFourShrink :
    (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      phiFourShrink :=
  preserves_ofPlaneMap
    ((contDiff_stripPush contDiff_phiFourProfile).comp (contDiff_const.prodMk contDiff_id))
    (fun _ hp => stripPush_phiFourProfile_mem one_mem_Icc hp)
    (fun p _ => det_fderiv_stripPush_pos contDiff_phiFourProfile deriv_phiFourProfile_pos
      one_mem_Icc p)
    (contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id))
    (deriv_heightSquash_pos one_mem_Icc)

/-- **The shrinking is isotopic to the identity**: it induces the identity of the skein module
of the thickened twice-punctured disc. -/
theorem map_phiFourShrink (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
      phiFourShrink = LinearMap.id := by
  have key := map_ofPlaneMap_eq_of_family A (contDiff_stripPush contDiff_phiFourProfile)
    contDiff_heightSquash (fun u hu _ hp => stripPush_phiFourProfile_mem hu hp)
    (fun u hu => (injective_stripPush strictMono_phiFourProfile hu).injOn)
    (fun u hu p _ => det_fderiv_stripPush_pos contDiff_phiFourProfile deriv_phiFourProfile_pos
      hu p)
    (fun u hu => deriv_heightSquash_pos hu)
  have e : ofPlaneMap (fun p => stripPush phiFourProfile (0, p)) (fun z => heightSquash (0, z)) =
      id := by
    funext q
    refine Prod.ext (Subtype.ext ?_) (heightSquash_zero q.2)
    rw [coe_ofPlaneMap_fst (fun p hp => by rwa [stripPush_zero]), stripPush_zero]
    rfl
  rw [e, SkeinModule.map_id] at key
  exact key.symm

/-- The image of the shrinking lies at heights of absolute value less than `1 / 4`. -/
theorem abs_phiFourShrink_snd_lt (q : Opens.interior twicePuncturedDisc × ℝ) :
    |(phiFourShrink q).2| < 1 / 4 :=
  abs_heightSquash_one_lt q.2

/-! ### The tilted circle -/

/-- The circle of radius `39 / 16` about `(-3 / 2, 0)` lies in the interior of the
twice-punctured disc. -/
theorem phiFourCircle_mem (θ : ℝ) :
    !₂[-3 / 2 + 39 / 16 * cos θ, 39 / 16 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The vertically framed knot over the circle of radius `39 / 16` about `(-3 / 2, 0)`, at a
smooth height of period `1`, is a family of bands with one member. -/
theorem isBandFamily_phiFourCircle {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hp : ∀ t, h (t + 1) = h t) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 =>
      verticalBand
        (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
          h (1 / 4) := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
    (c' := fun t => !₂[39 / 16 * (-sin (2 * π * t) * (2 * π)),
      39 / 16 * (cos (2 * π * t) * (2 * π))])
    (h := h) (fun _ => phiFourCircle_mem _)
    (contDiff_euclidean_two (by unfold angle; fun_prop) (by unfold angle; fun_prop))
    hh (fun t => ?_) hp (fun t => ?_) (fun t h0 => ?_)
    (fun t t' heq => Or.inl ?_)
  · simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (39 / 16)).const_add (-3 / 2))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (39 / 16))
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

/-- The point of the plane under a point of a knot over the circle. -/
theorem coe_verticalKnot_phiFourCircle_fst (h : ℝ → ℝ) (t s : ℝ) :
    ((verticalBand
        (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)]) h (1 / 4)
          (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-3 / 2 + 39 / 16 * cos (2 * π * t), 39 / 16 * sin (2 * π * t)] :=
  coe_toDisc (phiFourCircle_mem _)

/-- **The range of the shrinking does not meet a knot over the circle that changes faces next
to the walls.**  Let the height `h` of the knot have absolute value less than `1 / 2` only over
points of angle `θ` with `|sin θ| < 1 / 4`.  A point of its band at a height of absolute value
less than `1 / 4` then lies over a point `(x, y)` with `|y| ≤ 5 / 8` and `3 / 4 ≤ x < 2` or
`x ≤ -15 / 4`, and the shrinking sends no point over such a point. -/
theorem disjoint_range_phiFourShrink_of_height {h : ℝ → ℝ}
    (hh : ∀ t, |h t| < 1 / 2 → |sin (angle t)| < 1 / 4) :
    Disjoint (range phiFourShrink) (bandSet fun _ : Fin 1 => verticalBand
      (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
        h (1 / 4)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨_, t, s, hs, hq⟩
  have hz := abs_phiFourShrink_snd_lt q
  have hx := coe_phiFourShrink_fst q
  rw [← hq] at hz hx
  rw [coe_verticalKnot_phiFourCircle_fst] at hx
  have hz' : |h t + 1 / 4 * s| < 1 / 4 := hz
  have hx0 : stripPush phiFourProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 0 =
      -3 / 2 + 39 / 16 * cos (2 * π * t) := by
    rw [← hx]
    rfl
  have hx1 : stripPush phiFourProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1 =
      39 / 16 * sin (2 * π * t) := by
    rw [← hx]
    rfl
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  rw [abs_lt] at hz'
  rw [abs_le] at hs
  have hsin : |sin (2 * π * t)| < 1 / 4 := hh t (by rw [abs_lt]; constructor <;> linarith)
  have hsin2 : sin (2 * π * t) ^ 2 < 1 / 16 := by
    have := abs_nonneg (sin (2 * π * t))
    rw [← sq_abs]
    nlinarith
  have hy : |stripPush phiFourProfile (1, (q.1 : EuclideanSpace ℝ (Fin 2))) 1| ≤ 5 / 8 := by
    rw [hx1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 39 / 16)]
    linarith
  obtain ⟨h1, h2⟩ := stripPush_phiFourProfile_notMem q.1.2 hy
  rw [hx0] at h1 h2
  have hcos2 : 15 / 16 < cos (2 * π * t) ^ 2 := by linarith
  rcases le_or_gt 0 (cos (2 * π * t)) with hc | hc
  · refine h1 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith [cos_le_one (2 * π * t)]
  · nlinarith

end Skein.TwicePuncturedDisc
