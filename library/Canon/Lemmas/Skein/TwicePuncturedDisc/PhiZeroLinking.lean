/-
The pushed-in curve `Φ₀` is linked, in Euclidean 3-space, with a loop around either hole.
-/
import Canon.Lemmas.Analysis.GaussLinking.TiltedEllipse
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiZeroShrink

/-!
# The curve `Φ₀` is linked with the loops around the two holes

The curve `Φ₀`, pushed into the thickened twice-punctured disc, is a tilted ellipse between the
two holes, about the arc that joins them.  A loop around one of the holes crosses that arc once.
Inserted next to such a loop, the curve passes above the loop on one side of the horizontal axis
and below it on the other side: in Euclidean 3-space the two knots form a Hopf link.  This file
computes the total linking integral of the two bands, `8π` for the loop around the right hole and
`-8π` for the loop around the left hole, and from it the value of the linking functional of `ℝ³`
at twelfth roots of unity.

The loops are taken over the circles of radius `7 / 4` about `(2, 0)` and `(-2, 0)`, which the
shrinking `Skein.TwicePuncturedDisc.phiZeroShrink` moves only vertically.

## Main definitions and results

* `Skein.TwicePuncturedDisc.leftSideBand`: the band of the loop around the left hole; the band
  `sideBand` of the loop around the right hole is in `PhiFourLinking`.
* `Skein.TwicePuncturedDisc.phiZeroPair`, `isBandFamily_phiZeroPair`: the shrunk loop around the
  right hole together with the pushed-in curve; `phiZeroLeftPair`, `isBandFamily_phiZeroLeftPair`
  for the loop around the left hole.
* `Skein.TwicePuncturedDisc.totalLinkingIntegral_phiZeroPair`,
  `totalLinkingIntegral_phiZeroLeftPair`: the total linking integrals `8π` and `-8π`.
* `Skein.TwicePuncturedDisc.linkingFunctional_mk_phiZeroPair`,
  `linkingFunctional_mk_phiZeroLeftPair`: the values of the linking functional.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The loop around the left hole -/

/-- The circle of radius `7 / 4` about `(-2, 0)` lies in the interior of the twice-punctured
disc. -/
theorem leftSideCircle_mem (θ : ℝ) :
    !₂[-2 + 7 / 4 * cos θ, 7 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The band of a loop around the left hole: the knot with the vertical framing, at the height
`0`, over the circle of radius `7 / 4` about `(-2, 0)`. -/
def leftSideBand : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[-2 + 7 / 4 * cos (angle t), 7 / 4 * sin (angle t)])
    (fun _ => 0) (1 / 4)

/-- The point of the plane under a point of the band `leftSideBand`. -/
theorem coe_leftSideBand_fst (t s : ℝ) :
    ((leftSideBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + 7 / 4 * cos (2 * π * t), 7 / 4 * sin (2 * π * t)] :=
  coe_toDisc (leftSideCircle_mem _)

/-- The height of a point of the band `leftSideBand`. -/
theorem leftSideBand_snd (t s : ℝ) : (leftSideBand (t, s)).2 = 1 / 4 * s := by
  simp [leftSideBand, verticalBand]

/-- The band `leftSideBand` is a family of bands with one member. -/
theorem isBandFamily_leftSideBand :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => leftSideBand := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[-2 + 7 / 4 * cos (angle t), 7 / 4 * sin (angle t)])
    (c' := fun t => !₂[7 / 4 * (-sin (2 * π * t) * (2 * π)),
      7 / 4 * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => leftSideCircle_mem _)
    (contDiff_euclidean_two (by unfold angle; fun_prop) (by unfold angle; fun_prop))
    contDiff_const (fun t => ?_) (fun _ => rfl) (fun t => ?_) (fun t h0 => ?_)
    (fun t t' heq => Or.inl ?_)
  · simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (7 / 4)).const_add (-2))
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

/-! ### The shrinking moves the two loops only vertically -/

/-- The pushes of the plane by the profile of the curve `Φ₀` fix the circle of radius `7 / 4`
about `(2, 0)`: inside the strip `|y| < 3 / 4` its points have `1 / 4 ≤ x < 1 / 2` or
`7 / 2 < x`. -/
theorem stripPush_phiZeroProfile_sideCircle (u θ : ℝ) :
    stripPush phiZeroProfile (u, !₂[2 + 7 / 4 * cos θ, 7 / 4 * sin θ]) =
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
    refine stripPush_of_eq u ?_
    rw [h0]
    rcases le_or_gt (cos θ) 0 with hneg | hpos
    · have hc' : cos θ < -6 / 7 := by nlinarith
      exact phiZeroProfile_of_mem ⟨by linarith [neg_one_le_cos θ], by linarith⟩
    · have hc' : 6 / 7 < cos θ := by nlinarith
      rw [phiZeroProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]

/-- The pushes of the plane by the profile of the curve `Φ₀` fix the circle of radius `7 / 4`
about `(-2, 0)`: inside the strip `|y| < 3 / 4` its points have `x < -7 / 2` or
`-1 / 2 < x ≤ -1 / 4`. -/
theorem stripPush_phiZeroProfile_leftSideCircle (u θ : ℝ) :
    stripPush phiZeroProfile (u, !₂[-2 + 7 / 4 * cos θ, 7 / 4 * sin θ]) =
      !₂[-2 + 7 / 4 * cos θ, 7 / 4 * sin θ] := by
  have hcs := sin_sq_add_cos_sq θ
  have h0 : (!₂[-2 + 7 / 4 * cos θ, 7 / 4 * sin θ] : EuclideanSpace ℝ (Fin 2)) 0 =
      -2 + 7 / 4 * cos θ := rfl
  have h1 : (!₂[-2 + 7 / 4 * cos θ, 7 / 4 * sin θ] : EuclideanSpace ℝ (Fin 2)) 1 =
      7 / 4 * sin θ := rfl
  rcases le_or_gt (3 / 4) |7 / 4 * sin θ| with hy | hy
  · exact stripPush_of_le_abs _ _ (by rw [h1]; exact hy)
  · rw [abs_lt] at hy
    have hs : sin θ ^ 2 < 9 / 49 := by nlinarith
    have hc : 40 / 49 < cos θ ^ 2 := by linarith
    refine stripPush_of_eq u ?_
    rw [h0]
    rcases le_or_gt (cos θ) 0 with hneg | hpos
    · have hc' : cos θ < -6 / 7 := by nlinarith
      rw [phiZeroProfile_of_le (by linarith), pushRight_of_le (by linarith)]
    · have hc' : 6 / 7 < cos θ := by nlinarith
      exact phiZeroProfile_of_mem ⟨by linarith, by linarith [cos_le_one θ]⟩

/-- The point of the plane under the shrunk band of the loop around the right hole. -/
theorem coe_phiZeroShrink_sideBand_fst (t s : ℝ) :
    ((phiZeroShrink (sideBand (t, s))).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 7 / 4 * cos (2 * π * t), 7 / 4 * sin (2 * π * t)] := by
  rw [coe_phiZeroShrink_fst, coe_sideBand_fst, stripPush_phiZeroProfile_sideCircle]

/-- The height of a point of the shrunk band of the loop around the right hole. -/
theorem phiZeroShrink_sideBand_snd (t s : ℝ) :
    (phiZeroShrink (sideBand (t, s))).2 = heightSquash (1, 1 / 4 * s) := by
  rw [phiZeroShrink_snd, sideBand_snd]

/-- The point of the plane under the shrunk band of the loop around the left hole. -/
theorem coe_phiZeroShrink_leftSideBand_fst (t s : ℝ) :
    ((phiZeroShrink (leftSideBand (t, s))).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + 7 / 4 * cos (2 * π * t), 7 / 4 * sin (2 * π * t)] := by
  rw [coe_phiZeroShrink_fst, coe_leftSideBand_fst, stripPush_phiZeroProfile_leftSideCircle]

/-- The height of a point of the shrunk band of the loop around the left hole. -/
theorem phiZeroShrink_leftSideBand_snd (t s : ℝ) :
    (phiZeroShrink (leftSideBand (t, s))).2 = heightSquash (1, 1 / 4 * s) := by
  rw [phiZeroShrink_snd, leftSideBand_snd]

/-! ### The shrunk loops and the pushed-in curve -/

/-- The shrunk band of the loop around the right hole together with the band of the pushed-in
curve `Φ₀`. -/
def phiZeroPair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiZeroShrink (sideBand p)) fun _ : Fin 1 => phiZeroBand

/-- The shrunk band of the loop around the left hole together with the band of the pushed-in
curve `Φ₀`. -/
def phiZeroLeftPair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiZeroShrink (leftSideBand p))
    fun _ : Fin 1 => phiZeroBand

/-- The set swept out by the two bands: the image of the loop around the right hole under the
shrinking, and the pushed-in curve. -/
theorem bandSet_phiZeroPair :
    bandSet phiZeroPair = phiZeroShrink '' bandSet (fun _ : Fin 1 => sideBand) ∪
      bandSet fun _ : Fin 1 => phiZeroBand := by
  rw [phiZeroPair, bandSet_append, bandSet_comp]

/-- The set swept out by the two bands: the image of the loop around the left hole under the
shrinking, and the pushed-in curve. -/
theorem bandSet_phiZeroLeftPair :
    bandSet phiZeroLeftPair = phiZeroShrink '' bandSet (fun _ : Fin 1 => leftSideBand) ∪
      bandSet fun _ : Fin 1 => phiZeroBand := by
  rw [phiZeroLeftPair, bandSet_append, bandSet_comp]

/-- The shrunk loop around the right hole and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiZeroPair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiZeroPair := by
  refine (isBandFamily_sideBand.comp_of_preserves contMDiff_phiZeroShrink
    injective_phiZeroShrink preserves_phiZeroShrink).append isBandFamily_phiZeroBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiZeroShrink.mono_left (image_subset_range _ _)

/-- The shrunk loop around the left hole and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiZeroLeftPair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiZeroLeftPair := by
  refine (isBandFamily_leftSideBand.comp_of_preserves contMDiff_phiZeroShrink
    injective_phiZeroShrink preserves_phiZeroShrink).append isBandFamily_phiZeroBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiZeroShrink.mono_left (image_subset_range _ _)

/-! ### The bands in Euclidean 3-space -/

/-- In `ℝ³` the edges of the shrunk band of the loop around the right hole are level circles. -/
theorem edgeCurve_phiZeroPair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiZeroPair i p)) (Fin.castAdd 1 0) ε =
      tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiZeroPair, Fin.append_left, coords3_toSpace,
    coe_phiZeroShrink_sideBand_fst, phiZeroShrink_sideBand_snd, tiltedCircle, zero_mul, zero_add]
  rfl

/-- In `ℝ³` the edges of the band of the pushed-in curve, next to the loop around the right
hole, are tilted ellipses. -/
theorem edgeCurve_phiZeroPair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiZeroPair i p)) (Fin.natAdd 1 0) ε =
      tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiZeroPair, Fin.append_right, coords3_toSpace, coe_phiZeroBand_fst,
    phiZeroBand_snd, tiltedEllipse, zero_add]
  rfl

/-- In `ℝ³` the edges of the shrunk band of the loop around the left hole are level circles. -/
theorem edgeCurve_phiZeroLeftPair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiZeroLeftPair i p)) (Fin.castAdd 1 0) ε =
      tiltedCircle (-2) (7 / 4) 0 (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiZeroLeftPair, Fin.append_left, coords3_toSpace,
    coe_phiZeroShrink_leftSideBand_fst, phiZeroShrink_leftSideBand_snd, tiltedCircle, zero_mul,
    zero_add]
  rfl

/-- In `ℝ³` the edges of the band of the pushed-in curve, next to the loop around the left hole,
are tilted ellipses. -/
theorem edgeCurve_phiZeroLeftPair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiZeroLeftPair i p)) (Fin.natAdd 1 0) ε =
      tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiZeroLeftPair, Fin.append_right, coords3_toSpace, coe_phiZeroBand_fst,
    phiZeroBand_snd, tiltedEllipse, zero_add]
  rfl

/-! ### The meeting points of the ellipse and the two circles -/

/-- The cosine of the angle, on the ellipse with semi-axes `15 / 16` and `1 / 4` about the
origin, of its two meeting points with the circle of radius `7 / 4` about `(2, 0)`: the root in
`[-1, 1]` of `209 c² - 960 c + 256`.  The meeting points with the circle of radius `7 / 4` about
`(-2, 0)` have the opposite cosine. -/
def phiZeroCos : ℝ := (480 - 16 * √691) / 209

/-- The equation of the cosine of the meeting points. -/
theorem phiZeroCos_eq : 209 * phiZeroCos ^ 2 - 960 * phiZeroCos + 256 = 0 := by
  have h : √691 ^ 2 = 691 := sq_sqrt (by norm_num)
  unfold phiZeroCos
  linear_combination 256 / 209 * h

/-- The cosine of the meeting points lies between `48 / 209` and `64 / 209`. -/
theorem phiZeroCos_mem : phiZeroCos ∈ Ioo (48 / 209 : ℝ) (64 / 209) := by
  have h1 : (26 : ℝ) < √691 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √691 < 27 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold phiZeroCos
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- The sine of the angle, on the ellipse, of its meeting points in the upper half plane with
the two circles of radius `7 / 4` about `(2, 0)` and `(-2, 0)`. -/
def phiZeroSin : ℝ := √(1 - phiZeroCos ^ 2)

/-- The cosine and the sine of the meeting points are those of an angle, and the sine is larger
than `1 / 4`. -/
theorem phiZeroSin_spec : phiZeroCos ^ 2 + phiZeroSin ^ 2 = 1 ∧ 1 / 4 < phiZeroSin := by
  obtain ⟨hc1, hc2⟩ := phiZeroCos_mem
  have hpos : 0 ≤ 1 - phiZeroCos ^ 2 := by nlinarith
  refine ⟨?_, lt_sqrt_of_sq_lt (by nlinarith)⟩
  rw [phiZeroSin, sq_sqrt hpos]
  ring

/-- The Gauss linking integral of an edge of the band of the pushed-in curve and an edge of the
shrunk band of the loop around the right hole is `4π`, and the two edges do not meet. -/
theorem gaussLinking_phiZeroPair_edges {h₁ h₂ : ℝ} (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 h₁) (tiltedCircle 2 (7 / 4) 0 h₂) =
        4 * π ∧
      ∀ s t, tiltedEllipse 0 (15 / 16) (1 / 4) 2 h₁ s ≠ tiltedCircle 2 (7 / 4) 0 h₂ t := by
  have hq := phiZeroCos_eq
  obtain ⟨hc1, hc2⟩ := phiZeroCos_mem
  obtain ⟨hA1, hs1⟩ := phiZeroSin_spec
  have hs0 : 0 < phiZeroSin := by linarith
  have hB1 : (-8 / 7 + 15 / 28 * phiZeroCos) ^ 2 + (1 / 7 * phiZeroSin) ^ 2 = 1 := by
    linear_combination 1 / 784 * hq + 1 / 49 * hA1
  have hx : (0 : ℝ) + 15 / 16 * phiZeroCos = 2 + 7 / 4 * (-8 / 7 + 15 / 28 * phiZeroCos) := by
    ring
  have hy : (1 / 4 : ℝ) * phiZeroSin = 7 / 4 * (1 / 7 * phiZeroSin) := by ring
  have huniq : ∀ c ∈ Icc (-1 : ℝ) 1,
      (0 + 15 / 16 * c - 2) ^ 2 + (1 / 4 : ℝ) ^ 2 * (1 - c ^ 2) = (7 / 4) ^ 2 →
        c = phiZeroCos := by
    intro c hc hceq
    have e : (c - phiZeroCos) * (209 * (c + phiZeroCos) - 960) = 0 := by
      linear_combination 256 * hceq - hq
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · have := hc.2
      linarith
  have hd : 0 < (1 / 4 : ℝ) * phiZeroCos * (1 / 7 * phiZeroSin) -
      15 / 16 * phiZeroSin * (-8 / 7 + 15 / 28 * phiZeroCos) := by
    have e : (1 / 4 : ℝ) * phiZeroCos * (1 / 7 * phiZeroSin) -
        15 / 16 * phiZeroSin * (-8 / 7 + 15 / 28 * phiZeroCos) =
          phiZeroSin * ((480 - 209 * phiZeroCos) / 448) := by
      ring
    rw [e]
    exact mul_pos hs0 (by linarith)
  have hk : |h₁ - h₂| < 2 * phiZeroSin := by linarith
  refine ⟨?_, tiltedEllipse_ne (by norm_num) hA1 hx hy huniq hk⟩
  rw [gaussLinking_tiltedEllipse (by norm_num) hA1 hB1 hs0 (by positivity) hx hy huniq hd.ne' hk,
    sign_pos hd]
  simp

/-- The Gauss linking integral of an edge of the band of the pushed-in curve and an edge of the
shrunk band of the loop around the left hole is `-4π`, and the two edges do not meet. -/
theorem gaussLinking_phiZeroLeftPair_edges {h₁ h₂ : ℝ} (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 h₁) (tiltedCircle (-2) (7 / 4) 0 h₂) =
        -(4 * π) ∧
      ∀ s t, tiltedEllipse 0 (15 / 16) (1 / 4) 2 h₁ s ≠ tiltedCircle (-2) (7 / 4) 0 h₂ t := by
  have hq := phiZeroCos_eq
  obtain ⟨hc1, hc2⟩ := phiZeroCos_mem
  obtain ⟨hA1, hs1⟩ := phiZeroSin_spec
  have hs0 : 0 < phiZeroSin := by linarith
  have hA1' : (-phiZeroCos) ^ 2 + phiZeroSin ^ 2 = 1 := by rw [neg_sq]; exact hA1
  have hB1 : (8 / 7 - 15 / 28 * phiZeroCos) ^ 2 + (1 / 7 * phiZeroSin) ^ 2 = 1 := by
    linear_combination 1 / 784 * hq + 1 / 49 * hA1
  have hx : (0 : ℝ) + 15 / 16 * -phiZeroCos = -2 + 7 / 4 * (8 / 7 - 15 / 28 * phiZeroCos) := by
    ring
  have hy : (1 / 4 : ℝ) * phiZeroSin = 7 / 4 * (1 / 7 * phiZeroSin) := by ring
  have huniq : ∀ c ∈ Icc (-1 : ℝ) 1,
      (0 + 15 / 16 * c - -2) ^ 2 + (1 / 4 : ℝ) ^ 2 * (1 - c ^ 2) = (7 / 4) ^ 2 →
        c = -phiZeroCos := by
    intro c hc hceq
    have e : (c + phiZeroCos) * (209 * (c - phiZeroCos) + 960) = 0 := by
      linear_combination 256 * hceq - hq
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · have := hc.1
      linarith
  have hd : (1 / 4 : ℝ) * -phiZeroCos * (1 / 7 * phiZeroSin) -
      15 / 16 * phiZeroSin * (8 / 7 - 15 / 28 * phiZeroCos) < 0 := by
    have e : (1 / 4 : ℝ) * -phiZeroCos * (1 / 7 * phiZeroSin) -
        15 / 16 * phiZeroSin * (8 / 7 - 15 / 28 * phiZeroCos) =
          -(phiZeroSin * ((480 - 209 * phiZeroCos) / 448)) := by
      ring
    rw [e, neg_lt_zero]
    exact mul_pos hs0 (by linarith)
  have hk : |h₁ - h₂| < 2 * phiZeroSin := by linarith
  refine ⟨?_, tiltedEllipse_ne (by norm_num) hA1' hx hy huniq hk⟩
  rw [gaussLinking_tiltedEllipse (by norm_num) hA1' hB1 hs0 (by positivity) hx hy huniq hd.ne hk,
    sign_neg hd]
  simp

/-! ### The total linking integrals -/

/-- **The shrunk loop around the right hole and the pushed-in curve `Φ₀` are linked once**: in
`ℝ³` the total linking integral of their two bands is `8π`.  Each band is untwisted, and each
edge of the one has Gauss linking integral `4π` with each edge of the other. -/
theorem totalLinkingIntegral_phiZeroPair :
    totalLinkingIntegral (fun i p => toSpace (phiZeroPair i p)) = 4 * π * ((2 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiZeroPair_left,
    edgeCurve_phiZeroPair_right]
  have e1 : gaussLinking 1 (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_tiltedCircle_add (by norm_num) (by linarith)
  have e2 : gaussLinking 1 (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * -1)) = 4 * π := by
    obtain ⟨h1, h2⟩ := gaussLinking_phiZeroPair_edges (h₁ := 1 / 4 * -1)
      (h₂ := heightSquash (1, 1 / 4 * 1)) (by rw [abs_lt]; constructor <;> linarith)
    rw [← h1]
    exact (gaussLinking_symm zero_le_one ((contDiff_tiltedEllipse _ _ _ _ _).of_le (by norm_num))
      ((contDiff_tiltedCircle _ _ _ _).of_le (by norm_num)) h2).symm
  have e3 : gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * 1))
      (tiltedCircle 2 (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = 4 * π :=
    (gaussLinking_phiZeroPair_edges (by rw [hrneg, abs_lt]; constructor <;> linarith)).1
  have e4 : gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * 1))
      (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * -1)) = 0 := by
    have e : (1 / 4 * 1 : ℝ) = 1 / 4 * -1 + 1 / 2 := by norm_num
    rw [e]
    exact gaussLinking_tiltedEllipse_add (by norm_num) (by norm_num)
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-- **The shrunk loop around the left hole and the pushed-in curve `Φ₀` are linked once**: in
`ℝ³` the total linking integral of their two bands is `-8π`.  Each band is untwisted, and each
edge of the one has Gauss linking integral `-4π` with each edge of the other. -/
theorem totalLinkingIntegral_phiZeroLeftPair :
    totalLinkingIntegral (fun i p => toSpace (phiZeroLeftPair i p)) =
      4 * π * ((-2 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiZeroLeftPair_left,
    edgeCurve_phiZeroLeftPair_right]
  have e1 : gaussLinking 1 (tiltedCircle (-2) (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedCircle (-2) (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_tiltedCircle_add (by norm_num) (by linarith)
  have e2 : gaussLinking 1 (tiltedCircle (-2) (7 / 4) 0 (heightSquash (1, 1 / 4 * 1)))
      (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * -1)) = -(4 * π) := by
    obtain ⟨h1, h2⟩ := gaussLinking_phiZeroLeftPair_edges (h₁ := 1 / 4 * -1)
      (h₂ := heightSquash (1, 1 / 4 * 1)) (by rw [abs_lt]; constructor <;> linarith)
    rw [← h1]
    exact (gaussLinking_symm zero_le_one ((contDiff_tiltedEllipse _ _ _ _ _).of_le (by norm_num))
      ((contDiff_tiltedCircle _ _ _ _).of_le (by norm_num)) h2).symm
  have e3 : gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * 1))
      (tiltedCircle (-2) (7 / 4) 0 (heightSquash (1, 1 / 4 * -1))) = -(4 * π) :=
    (gaussLinking_phiZeroLeftPair_edges (by rw [hrneg, abs_lt]; constructor <;> linarith)).1
  have e4 : gaussLinking 1 (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * 1))
      (tiltedEllipse 0 (15 / 16) (1 / 4) 2 (1 / 4 * -1)) = 0 := by
    have e : (1 / 4 * 1 : ℝ) = 1 / 4 * -1 + 1 / 2 := by norm_num
    rw [e]
    exact gaussLinking_tiltedEllipse_add (by norm_num) (by norm_num)
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-! ### The linking functional -/

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2 * A ^ 6` of
a Hopf link of untwisted unknots on the class of the shrunk loop around the right hole together
with the pushed-in curve `Φ₀`. -/
theorem linkingFunctional_mk_phiZeroPair (R : Type*) [CommRing R] (A : Rˣ) (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiZeroPair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  have hv : ((2 : ℤ) : ZMod 4).val = 2 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiZeroPair hK
    totalLinkingIntegral_phiZeroPair, hv, hκ]
  ring

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2 * A ^ 6` of
a Hopf link of untwisted unknots on the class of the shrunk loop around the left hole together
with the pushed-in curve `Φ₀`. -/
theorem linkingFunctional_mk_phiZeroLeftPair (R : Type*) [CommRing R] (A : Rˣ)
    (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiZeroLeftPair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  have hv : ((-2 : ℤ) : ZMod 4).val = 2 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiZeroLeftPair hK
    totalLinkingIntegral_phiZeroLeftPair, hv, hκ]
  ring

end Skein.TwicePuncturedDisc
