/-
The pushed-in curve `Φ₁` and the loop around both holes are linked in Euclidean 3-space.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneLinking

/-!
# The curve `Φ₁` is linked with the loop around both holes

The loop `y` around both holes of the twice-punctured disc, over the circle of radius `15 / 4`
about the centre of the disc, crosses the arc `α₁` between the outer circle and the left hole
once, like the loop `x₁` around the left hole.  Inserted next to it, the curve `Φ₁` passes above
the loop on one side of the horizontal axis and below it on the other side: in Euclidean 3-space
the two knots form a Hopf link.  This file computes the total linking integral of the two bands,
`8π`, and from it the value of the linking functional of `ℝ³` at twelfth roots of unity.

As for the loop `x₁` in `Canon/Lemmas/Skein/TwicePuncturedDisc/PhiOneLinking.lean`, the Gauss
linking integrals are computed along a family of pairs of disjoint curves in which the push of
the loop is undone while the ellipse of the curve `Φ₁` is made round.

## Main definitions and results

* `Skein.TwicePuncturedDisc.pushedOuterCurve`: the pushed circle of radius `15 / 4`.
* `Skein.TwicePuncturedDisc.ellipseCurve_ne_pushedOuterCurve`: it does not meet the lifted
  ellipses.
* `Skein.TwicePuncturedDisc.phiOneOuterPair`, `isBandFamily_phiOneOuterPair`: the shrunk loop
  together with the pushed-in curve.
* `Skein.TwicePuncturedDisc.totalLinkingIntegral_phiOneOuterPair`: the total linking integral
  `8π`.
* `Skein.TwicePuncturedDisc.linkingFunctional_mk_phiOneOuterPair`: the value of the linking
  functional.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The pushed circle around both holes -/

/-- The circle of radius `15 / 4` about the origin, pushed by the profile of the curve `Φ₁` with
the parameter `v` of the family of pushes, at the constant height `h`, run through once in the
period `1`. -/
def pushedOuterCurve (v h s : ℝ) : ℝ × ℝ × ℝ :=
  (15 / 4 * cos (2 * π * s) + v * stripCutoff (15 / 4 * sin (2 * π * s)) *
      (phiOneProfile (15 / 4 * cos (2 * π * s)) - 15 / 4 * cos (2 * π * s)),
    15 / 4 * sin (2 * π * s), h)

/-- Without the push the curve is a level circle. -/
theorem pushedOuterCurve_zero (h : ℝ) : pushedOuterCurve 0 h = tiltedCircle 0 (15 / 4) 0 h := by
  funext s
  simp [pushedOuterCurve, tiltedCircle]

/-- The pushed circles have period `1`. -/
theorem pushedOuterCurve_add_one (v h s : ℝ) :
    pushedOuterCurve v h (s + 1) = pushedOuterCurve v h s := by
  simp only [pushedOuterCurve, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- A family of pushed circles whose parameter depends smoothly on the parameter of the family
is smooth in the two parameters together. -/
theorem contDiff_pushedOuterCurve {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => pushedOuterCurve (f p.1) h p.2 := by
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hf2 : ContDiff ℝ 2 f := hf.of_le hle
  have hP : ContDiff ℝ 2 phiOneProfile := contDiff_phiOneProfile.of_le hle
  have hβ : ContDiff ℝ 2 stripCutoff := contDiff_stripCutoff.of_le hle
  unfold pushedOuterCurve
  fun_prop

/-- **A lifted ellipse and a pushed circle around both holes at nearby heights do not meet.**  If
the two curves are at the same height over the same point of the plane, the point of the ellipse
has `|sin θ| < 1 / 4`: it lies within `7 / 64` of the horizontal axis, and to the right of
`-7 / 2 + 21 / 50` or to the left of `-7 / 2 - 21 / 50`.  The points of the pushed circle within
`7 / 64` of the horizontal axis lie between `-15 / 4` and `-7 / 2`, or on the right of `-3 / 2`,
where the pushes move nothing. -/
theorem ellipseCurve_ne_pushedOuterCurve {q v h₁ h₂ : ℝ} (hq1 : 1 / 8 ≤ q) (hq2 : q ≤ 7 / 16)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : |h₁ - h₂| < 1 / 2) (t s : ℝ) :
    ellipseCurve q h₁ t ≠ pushedOuterCurve v h₂ s := by
  intro heq
  have e1 : -7 / 2 + 7 / 16 * cos (2 * π * t) =
      15 / 4 * cos (2 * π * s) + v * stripCutoff (15 / 4 * sin (2 * π * s)) *
        (phiOneProfile (15 / 4 * cos (2 * π * s)) - 15 / 4 * cos (2 * π * s)) :=
    congrArg Prod.fst heq
  have e2 : q * sin (2 * π * t) = 15 / 4 * sin (2 * π * s) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
  have e3 : 2 * sin (2 * π * t) + h₁ = h₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hCS := sin_sq_add_cos_sq (2 * π * s)
  have hc1 := cos_le_one (2 * π * t)
  have hC1 := neg_one_le_cos (2 * π * s)
  obtain ⟨hl, hu⟩ := abs_lt.1 h
  generalize cos (2 * π * t) = c at e1 hcs hc1
  generalize sin (2 * π * t) = S at e2 e3 hcs
  generalize cos (2 * π * s) = C at e1 hCS hC1
  generalize sin (2 * π * s) = Z at e1 e2 hCS
  have hS1 : -1 / 4 < S := by linarith
  have hS2 : S < 1 / 4 := by linarith
  have hZ1 : -7 / 240 ≤ Z := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ S + 1 / 4),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 16 - q) (by linarith : (0 : ℝ) ≤ S + 1 / 4)]
  have hZ2 : Z ≤ 7 / 240 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ 1 / 4 - S),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 16 - q) (by linarith : (0 : ℝ) ≤ 1 / 4 - S)]
  have hβ : stripCutoff (15 / 4 * Z) = 1 :=
    stripCutoff_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hβ, mul_one] at e1
  have hC2 : 57551 / 57600 ≤ C ^ 2 := by nlinarith
  have hc2 : 15 / 16 < c ^ 2 := by nlinarith
  rcases le_or_gt 0 C with hC | hC
  · have hC' : 99 / 100 ≤ C := by nlinarith
    have hP : phiOneProfile (15 / 4 * C) = 15 / 4 * C := by
      rw [phiOneProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]
    rw [hP, sub_self, mul_zero, add_zero] at e1
    linarith
  · have hC' : C ≤ -99 / 100 := by nlinarith
    have hx1 : 15 / 4 * C < -7 / 2 := by linarith
    have hP1 : phiOneProfile (15 / 4 * C) < -7 / 2 := by
      rw [phiOneProfile_of_le hx1.le]
      exact pushRight_lt hx1
    have hP2 : 15 / 4 * C ≤ phiOneProfile (15 / 4 * C) := by
      rw [phiOneProfile_of_le hx1.le]
      exact le_pushRight _ _
    generalize phiOneProfile (15 / 4 * C) = y at e1 hP1 hP2
    have hr1 : 15 / 4 * C + v * (y - 15 / 4 * C) < -7 / 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hP2), hP1]
    have hr2 : 15 / 4 * C ≤ 15 / 4 * C + v * (y - 15 / 4 * C) := by
      nlinarith only [mul_nonneg hv0 (sub_nonneg.2 hP2)]
    rcases le_or_gt 0 c with hc | hc
    · linarith only [e1, hr1, hc]
    · have hc' : c ≤ -24 / 25 := by nlinarith only [hc, hc2]
      linarith only [e1, hr2, hc', hC1]

/-- Two pushed circles at different heights do not meet. -/
theorem pushedOuterCurve_ne {v v' h h' : ℝ} (hh : h ≠ h') (s t : ℝ) :
    pushedOuterCurve v h s ≠ pushedOuterCurve v' h' t :=
  fun heq => hh (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq)

/-! ### The Gauss linking integrals -/

/-- The height of the meeting points of the circle of radius `7 / 16` about `(-7 / 2, 0)` and
the circle of radius `15 / 4` about the origin, which meet at
`(-6687 / 1792, ± outerCrossingHeight)`. -/
def outerCrossingHeight : ℝ := √(442431 / 3211264)

/-- The square of the height of the meeting points. -/
theorem outerCrossingHeight_sq : outerCrossingHeight ^ 2 = 442431 / 3211264 :=
  sq_sqrt (by norm_num)

/-- The meeting points lie at a distance larger than `7 / 64` from the horizontal axis. -/
theorem lt_outerCrossingHeight : 7 / 64 < outerCrossingHeight :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- **The Gauss linking integral of an edge of the band of the pushed-in curve `Φ₁` and an edge
of the shrunk band of the loop around both holes is `4π`.**  Along the family in which the push
of the loop is undone while the ellipse is made round the two curves never meet; at its end
they are a tilted circle and a level circle that are linked once. -/
theorem gaussLinking_ellipseCurve_pushedOuterCurve {h₁ h₂ : ℝ} (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (ellipseCurve (1 / 8) h₁) (pushedOuterCurve 1 h₂) = 4 * π := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun u => ellipseCurve (1 / 8 + 5 / 16 * smoothTransition u) h₁)
    (g₂ := fun u => pushedOuterCurve (1 - smoothTransition u) h₂)
    (contDiff_ellipseCurve (contDiff_const.add (contDiff_const.mul smoothTransition.contDiff)) h₁)
    (contDiff_pushedOuterCurve (contDiff_const.sub smoothTransition.contDiff) h₂)
    (fun _ s => ellipseCurve_add_one _ _ s) (fun _ t => pushedOuterCurve_add_one _ _ t)
    (fun u s t => ellipseCurve_ne_pushedOuterCurve
      (by linarith [smoothTransition.nonneg u]) (by linarith [smoothTransition.le_one u])
      (sub_nonneg.2 (smoothTransition.le_one u)) (by linarith [smoothTransition.nonneg u]) h s t)
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, mul_zero, add_zero, sub_zero, mul_one,
    sub_self] at key
  rw [show (1 / 8 + 5 / 16 : ℝ) = 7 / 16 by norm_num] at key
  rw [key, ellipseCurve_round, pushedOuterCurve_zero]
  have hy := outerCrossingHeight_sq
  have hlt := lt_outerCrossingHeight
  have hA1 : (-415 / 784 : ℝ) ^ 2 + (16 / 7 * outerCrossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  have hB1 : (-2229 / 2240 : ℝ) ^ 2 + (4 / 15 * outerCrossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  exact gaussLinking_tiltedCircle (by norm_num) (by norm_num) (by norm_num) hA1 hB1
    (by linarith) (by linarith) (by norm_num) (by ring) (by linarith)

/-- The Gauss linking integral of two copies of the pushed circle around both holes, one lifted
above the other, is `0`: the push is undone for both, and a level circle and its lifted copy are
not linked. -/
theorem gaussLinking_pushedOuterCurve_add {h u : ℝ} (hu : 0 < u) :
    gaussLinking 1 (pushedOuterCurve 1 (h + u)) (pushedOuterCurve 1 h) = 0 := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun w => pushedOuterCurve (1 - smoothTransition w) (h + u))
    (g₂ := fun w => pushedOuterCurve (1 - smoothTransition w) h)
    (contDiff_pushedOuterCurve (contDiff_const.sub smoothTransition.contDiff) (h + u))
    (contDiff_pushedOuterCurve (contDiff_const.sub smoothTransition.contDiff) h)
    (fun _ s => pushedOuterCurve_add_one _ _ s) (fun _ t => pushedOuterCurve_add_one _ _ t)
    (fun _ s t => pushedOuterCurve_ne (by linarith) s t) 0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, sub_self] at key
  rw [key, pushedOuterCurve_zero, pushedOuterCurve_zero]
  exact gaussLinking_tiltedCircle_add (by norm_num) hu

/-! ### The shrunk loop and the pushed-in curve -/

/-- The band `outerLoop` lies over the circle of radius `15 / 4` about the origin. -/
private theorem coe_outerLoop_fst (t s : ℝ) :
    ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)] := by
  rw [coe_outerLoop, zero_add]

/-- The height of a point of the band `outerLoop`. -/
private theorem snd_outerLoop (t s : ℝ) : (outerLoop (t, s)).2 = 1 / 4 * s := by
  simp [outerLoop, verticalBand]

/-- The shrunk band of the loop `y` around both holes together with the band of the pushed-in
curve `Φ₁`. -/
def phiOneOuterPair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiOneShrink (outerLoop p)) fun _ : Fin 1 => phiOneBand

/-- The set swept out by the two bands: the image of the loop under the shrinking, and the
pushed-in curve. -/
theorem bandSet_phiOneOuterPair :
    bandSet phiOneOuterPair = phiOneShrink '' bandSet (fun _ : Fin 1 => outerLoop) ∪
      bandSet fun _ : Fin 1 => phiOneBand := by
  rw [phiOneOuterPair, bandSet_append, bandSet_comp]

/-- The shrunk loop and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiOneOuterPair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiOneOuterPair := by
  refine (isBandFamily_outerLoop.comp_of_preserves contMDiff_phiOneShrink
    injective_phiOneShrink preserves_phiOneShrink).append isBandFamily_phiOneBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiOneShrink.mono_left (image_subset_range _ _)

/-! ### The two bands in Euclidean 3-space -/

/-- In `ℝ³` the edges of the shrunk band of the loop around both holes are pushed circles. -/
theorem edgeCurve_phiOneOuterPair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiOneOuterPair i p)) (Fin.castAdd 1 0) ε =
      pushedOuterCurve 1 (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiOneOuterPair, Fin.append_left, coords3_toSpace, coe_phiOneShrink_fst,
    coe_outerLoop_fst, phiOneShrink_snd, snd_outerLoop, stripPush_apply_zero,
    stripPush_apply_one, pushedOuterCurve]
  rfl

/-- In `ℝ³` the edges of the band of the pushed-in curve `Φ₁` are lifted ellipses. -/
theorem edgeCurve_phiOneOuterPair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiOneOuterPair i p)) (Fin.natAdd 1 0) ε =
      ellipseCurve (1 / 8) (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiOneOuterPair, Fin.append_right, coords3_toSpace, coe_phiOneBand_fst,
    phiOneBand_snd, ellipseCurve]
  rfl

/-- **The shrunk loop around both holes and the pushed-in curve `Φ₁` are linked once**: in `ℝ³`
the total linking integral of their two bands is `8π`.  Each band is untwisted, and each edge of
the one has Gauss linking integral `4π` with each edge of the other. -/
theorem totalLinkingIntegral_phiOneOuterPair :
    totalLinkingIntegral (fun i p => toSpace (phiOneOuterPair i p)) = 4 * π * ((2 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiOneOuterPair_left,
    edgeCurve_phiOneOuterPair_right]
  have e1 : gaussLinking 1 (pushedOuterCurve 1 (heightSquash (1, 1 / 4 * 1)))
      (pushedOuterCurve 1 (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_pushedOuterCurve_add (by linarith)
  have e2 : gaussLinking 1 (pushedOuterCurve 1 (heightSquash (1, 1 / 4 * 1)))
      (ellipseCurve (1 / 8) (1 / 4 * -1)) = 4 * π := by
    have hlt : |1 / 4 * -1 - heightSquash (1, 1 / 4 * 1)| < 1 / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← gaussLinking_ellipseCurve_pushedOuterCurve hlt]
    refine (gaussLinking_symm zero_le_one ?_ ?_ fun s t =>
      ellipseCurve_ne_pushedOuterCurve le_rfl (by norm_num) zero_le_one le_rfl hlt s t).symm
    · exact ((contDiff_ellipseCurve (f := fun _ => 1 / 8) contDiff_const _).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).of_le (by norm_num)
    · exact ((contDiff_pushedOuterCurve (f := fun _ => 1) contDiff_const _).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).of_le (by norm_num)
  have e3 : gaussLinking 1 (ellipseCurve (1 / 8) (1 / 4 * 1))
      (pushedOuterCurve 1 (heightSquash (1, 1 / 4 * -1))) = 4 * π :=
    gaussLinking_ellipseCurve_pushedOuterCurve (by rw [hrneg, abs_lt]; constructor <;> linarith)
  have e4 : gaussLinking 1 (ellipseCurve (1 / 8) (1 / 4 * 1))
      (ellipseCurve (1 / 8) (1 / 4 * -1)) = 0 := by
    have e : (1 / 4 * 1 : ℝ) = 1 / 4 * -1 + 1 / 2 := by norm_num
    rw [e]
    exact gaussLinking_ellipseCurve_add (by norm_num)
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-! ### The linking functional -/

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2 * A ^ 6` of
a Hopf link of untwisted unknots on the class of the shrunk loop around both holes together with
the pushed-in curve `Φ₁`. -/
theorem linkingFunctional_mk_phiOneOuterPair (R : Type*) [CommRing R] (A : Rˣ)
    (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiOneOuterPair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  have hv : ((2 : ℤ) : ZMod 4).val = 2 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiOneOuterPair hK
    totalLinkingIntegral_phiOneOuterPair, hv, hκ]
  ring

end Skein.TwicePuncturedDisc
