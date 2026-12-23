/-
The pushed-in curve `Φ₁` and the loop around the left hole are linked in Euclidean 3-space.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiOneShrink

/-!
# The curve `Φ₁` is linked with the loop around the left hole

The curve `Φ₁`, pushed into the thickened twice-punctured disc, lies over a thin ellipse around
the arc `α₁` between the outer circle and the left hole, at the height `2 sin θ` over its point of
angle `θ`.  The loop `x₁` around the left hole crosses this arc once.  Inserted next to the loop,
the curve passes above it on one side of the horizontal axis and below it on the other side: in
Euclidean 3-space the two knots form a Hopf link.  This file computes the total linking integral
of the two bands, `8π`, and from it the value of the linking functional of `ℝ³` at twelfth roots
of unity.

The shrinking `Skein.TwicePuncturedDisc.phiOneShrink` moves every loop around the left hole near
its crossing with the arc.  The Gauss linking integrals are therefore computed along a family of
pairs of disjoint curves: the push of the loop is undone while the ellipse is made round, and the
round circle so reached is a tilted circle, which is linked once with the level circle of the
loop.

## Main definitions and results

* `Skein.TwicePuncturedDisc.pushedLoopCurve`, `Skein.TwicePuncturedDisc.ellipseCurve`: the two
  families of curves of `ℝ³`.
* `Skein.TwicePuncturedDisc.ellipseCurve_ne_pushedLoopCurve`: they do not meet.
* `Skein.TwicePuncturedDisc.phiOnePair`, `isBandFamily_phiOnePair`: the shrunk loop together with
  the pushed-in curve.
* `Skein.TwicePuncturedDisc.totalLinkingIntegral_phiOnePair`: the total linking integral `8π`.
* `Skein.TwicePuncturedDisc.linkingFunctional_mk_phiOnePair`: the value of the linking
  functional.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The two families of curves -/

/-- The circle of radius `5 / 4` about `(-2, 0)`, pushed by the profile of the curve `Φ₁` with
the parameter `v` of the family of pushes, at the constant height `h`, run through once in the
period `1`. -/
def pushedLoopCurve (v h s : ℝ) : ℝ × ℝ × ℝ :=
  (-2 + 5 / 4 * cos (2 * π * s) + v * stripCutoff (5 / 4 * sin (2 * π * s)) *
      (phiOneProfile (-2 + 5 / 4 * cos (2 * π * s)) - (-2 + 5 / 4 * cos (2 * π * s))),
    5 / 4 * sin (2 * π * s), h)

/-- The ellipse with half-axes `7 / 16` and `q` about `(-7 / 2, 0)`, lifted to the height
`2 sin θ + h` over its point of angle `θ`, run through once in the period `1`. -/
def ellipseCurve (q h t : ℝ) : ℝ × ℝ × ℝ :=
  (-7 / 2 + 7 / 16 * cos (2 * π * t), q * sin (2 * π * t), 2 * sin (2 * π * t) + h)

/-- Without the push the first curve is a level circle. -/
theorem pushedLoopCurve_zero (h : ℝ) : pushedLoopCurve 0 h = tiltedCircle (-2) (5 / 4) 0 h := by
  funext s
  simp [pushedLoopCurve, tiltedCircle]

/-- With equal half-axes the second curve is a tilted circle. -/
theorem ellipseCurve_round (h : ℝ) :
    ellipseCurve (7 / 16) h = tiltedCircle (-7 / 2) (7 / 16) 2 h :=
  rfl

/-- The pushed loops have period `1`. -/
theorem pushedLoopCurve_add_one (v h s : ℝ) :
    pushedLoopCurve v h (s + 1) = pushedLoopCurve v h s := by
  simp only [pushedLoopCurve, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The lifted ellipses have period `1`. -/
theorem ellipseCurve_add_one (q h t : ℝ) : ellipseCurve q h (t + 1) = ellipseCurve q h t := by
  simp only [ellipseCurve, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The order `2` of differentiability is at most `∞`. -/
private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- A family of pushed loops whose parameter depends smoothly on the parameter of the family is
smooth in the two parameters together. -/
theorem contDiff_pushedLoopCurve {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => pushedLoopCurve (f p.1) h p.2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le two_le_infty
  have hP : ContDiff ℝ 2 phiOneProfile := contDiff_phiOneProfile.of_le two_le_infty
  have hβ : ContDiff ℝ 2 stripCutoff := contDiff_stripCutoff.of_le two_le_infty
  unfold pushedLoopCurve
  fun_prop

/-- A family of lifted ellipses whose half-axis depends smoothly on the parameter of the family
is smooth in the two parameters together. -/
theorem contDiff_ellipseCurve {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => ellipseCurve (f p.1) h p.2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le two_le_infty
  unfold ellipseCurve
  fun_prop

/-! ### The curves of the two families do not meet -/

/-- **A lifted ellipse and a pushed loop at nearby heights do not meet.**  If the two curves are
at the same height over the same point of the plane, the point of the ellipse has
`|sin θ| < 1 / 4`: it lies within `7 / 64` of the horizontal axis, and to the right of
`-7 / 2 + 21 / 50` or to the left of `-7 / 2`.  The points of the pushed circle within `7 / 64`
of the horizontal axis lie between `-7 / 2` and `-2 - 99 / 80`, or on the right of `-3 / 2`,
where the pushes move nothing. -/
theorem ellipseCurve_ne_pushedLoopCurve {q v h₁ h₂ : ℝ} (hq1 : 1 / 8 ≤ q) (hq2 : q ≤ 7 / 16)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h : |h₁ - h₂| < 1 / 2) (t s : ℝ) :
    ellipseCurve q h₁ t ≠ pushedLoopCurve v h₂ s := by
  intro heq
  have e1 : -7 / 2 + 7 / 16 * cos (2 * π * t) =
      -2 + 5 / 4 * cos (2 * π * s) + v * stripCutoff (5 / 4 * sin (2 * π * s)) *
        (phiOneProfile (-2 + 5 / 4 * cos (2 * π * s)) - (-2 + 5 / 4 * cos (2 * π * s))) :=
    congrArg Prod.fst heq
  have e2 : q * sin (2 * π * t) = 5 / 4 * sin (2 * π * s) :=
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
  have hZ1 : -7 / 80 ≤ Z := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ S + 1 / 4),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 16 - q) (by linarith : (0 : ℝ) ≤ S + 1 / 4)]
  have hZ2 : Z ≤ 7 / 80 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ 1 / 4 - S),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 16 - q) (by linarith : (0 : ℝ) ≤ 1 / 4 - S)]
  have hβ : stripCutoff (5 / 4 * Z) = 1 :=
    stripCutoff_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [hβ, mul_one] at e1
  have hC2 : 6351 / 6400 ≤ C ^ 2 := by nlinarith
  have hc2 : 15 / 16 < c ^ 2 := by nlinarith
  rcases le_or_gt 0 C with hC | hC
  · have hC' : 99 / 100 ≤ C := by nlinarith
    have hP : phiOneProfile (-2 + 5 / 4 * C) = -2 + 5 / 4 * C := by
      rw [phiOneProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]
    rw [hP, sub_self, mul_zero, add_zero] at e1
    linarith
  · have hC' : C ≤ -99 / 100 := by nlinarith
    have hx1 : -7 / 2 < -2 + 5 / 4 * C := by linarith
    have hP1 : -7 / 2 < phiOneProfile (-2 + 5 / 4 * C) := by
      rw [phiOneProfile_of_ge hx1.le]
      exact lt_pushLeft hx1
    have hP2 : phiOneProfile (-2 + 5 / 4 * C) ≤ -2 + 5 / 4 * C := by
      rw [phiOneProfile_of_ge hx1.le]
      exact pushLeft_le _ _
    generalize phiOneProfile (-2 + 5 / 4 * C) = y at e1 hP1 hP2
    have hr1 : -7 / 2 < -2 + 5 / 4 * C + v * (y - (-2 + 5 / 4 * C)) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hP2), hP1]
    have hr2 : -2 + 5 / 4 * C + v * (y - (-2 + 5 / 4 * C)) ≤ -2 + 5 / 4 * C := by
      nlinarith only [mul_nonneg hv0 (sub_nonneg.2 hP2)]
    rcases le_or_gt 0 c with hc | hc
    · have hc' : 24 / 25 ≤ c := by nlinarith only [hc, hc2]
      linarith only [e1, hr2, hc', hC']
    · linarith only [e1, hr1, hc]

/-- Two pushed loops at different heights do not meet. -/
theorem pushedLoopCurve_ne {v v' h h' : ℝ} (hh : h ≠ h') (s t : ℝ) :
    pushedLoopCurve v h s ≠ pushedLoopCurve v' h' t :=
  fun heq => hh (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq)

/-- Two lifted ellipses with the same half-axes, one a vertical translate of the other, do not
meet. -/
theorem ellipseCurve_ne {q h h' : ℝ} (hq : 0 < q) (hh : h ≠ h') (s t : ℝ) :
    ellipseCurve q h s ≠ ellipseCurve q h' t := by
  intro heq
  have e2 : q * sin (2 * π * s) = q * sin (2 * π * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
  have e3 : 2 * sin (2 * π * s) + h = 2 * sin (2 * π * t) + h' :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
  rw [mul_left_cancel₀ hq.ne' e2] at e3
  exact hh (by linarith)

/-! ### The Gauss linking integrals -/

/-- The half-axis of the ellipses of the family, from `1 / 8` to `7 / 16`, is smooth. -/
private theorem contDiff_halfAxis :
    ContDiff ℝ ∞ fun u : ℝ => 1 / 8 + 5 / 16 * smoothTransition u :=
  contDiff_const.add (contDiff_const.mul smoothTransition.contDiff)

/-- The parameter of the pushes of the family, from `1` to `0`, is smooth. -/
private theorem contDiff_pushParameter : ContDiff ℝ ∞ fun u : ℝ => 1 - smoothTransition u :=
  contDiff_const.sub smoothTransition.contDiff

/-- The height of the meeting points of the circle of radius `7 / 16` about `(-7 / 2, 0)` and
the circle of radius `5 / 4` about `(-2, 0)`, which meet at `(-821 / 256, ± leftCrossingHeight)`. -/
def leftCrossingHeight : ℝ := √(6919 / 65536)

/-- The square of the height of the meeting points. -/
theorem leftCrossingHeight_sq : leftCrossingHeight ^ 2 = 6919 / 65536 :=
  sq_sqrt (by norm_num)

/-- The meeting points lie at a distance larger than `7 / 64` from the horizontal axis. -/
theorem lt_leftCrossingHeight : 7 / 64 < leftCrossingHeight :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- **The Gauss linking integral of an edge of the band of the pushed-in curve `Φ₁` and an edge
of the shrunk band of the loop around the left hole is `4π`.**  Along the family in which the
push of the loop is undone while the ellipse is made round the two curves never meet; at its
end they are a tilted circle and a level circle that are linked once. -/
theorem gaussLinking_ellipseCurve_pushedLoopCurve {h₁ h₂ : ℝ} (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (ellipseCurve (1 / 8) h₁) (pushedLoopCurve 1 h₂) = 4 * π := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun u => ellipseCurve (1 / 8 + 5 / 16 * smoothTransition u) h₁)
    (g₂ := fun u => pushedLoopCurve (1 - smoothTransition u) h₂)
    (contDiff_ellipseCurve contDiff_halfAxis h₁)
    (contDiff_pushedLoopCurve contDiff_pushParameter h₂)
    (fun _ s => ellipseCurve_add_one _ _ s) (fun _ t => pushedLoopCurve_add_one _ _ t)
    (fun u s t => ellipseCurve_ne_pushedLoopCurve
      (by linarith [smoothTransition.nonneg u]) (by linarith [smoothTransition.le_one u])
      (sub_nonneg.2 (smoothTransition.le_one u)) (by linarith [smoothTransition.nonneg u]) h s t)
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, mul_zero, add_zero, sub_zero, mul_one,
    sub_self] at key
  rw [show (1 / 8 + 5 / 16 : ℝ) = 7 / 16 by norm_num] at key
  rw [key, ellipseCurve_round, pushedLoopCurve_zero]
  have hy := leftCrossingHeight_sq
  have hlt := lt_leftCrossingHeight
  have hA1 : (75 / 112 : ℝ) ^ 2 + (16 / 7 * leftCrossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  have hB1 : (-309 / 320 : ℝ) ^ 2 + (4 / 5 * leftCrossingHeight) ^ 2 = 1 := by
    rw [mul_pow, hy]
    norm_num
  exact gaussLinking_tiltedCircle (by norm_num) (by norm_num) (by norm_num) hA1 hB1
    (by linarith) (by linarith) (by norm_num) (by ring) (by linarith)

/-- The Gauss linking integral of two copies of the pushed loop, one lifted above the other, is
`0`: the push is undone for both, and a level circle and its lifted copy are not linked. -/
theorem gaussLinking_pushedLoopCurve_add {h u : ℝ} (hu : 0 < u) :
    gaussLinking 1 (pushedLoopCurve 1 (h + u)) (pushedLoopCurve 1 h) = 0 := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun w => pushedLoopCurve (1 - smoothTransition w) (h + u))
    (g₂ := fun w => pushedLoopCurve (1 - smoothTransition w) h)
    (contDiff_pushedLoopCurve contDiff_pushParameter (h + u))
    (contDiff_pushedLoopCurve contDiff_pushParameter h)
    (fun _ s => pushedLoopCurve_add_one _ _ s) (fun _ t => pushedLoopCurve_add_one _ _ t)
    (fun _ s t => pushedLoopCurve_ne (by linarith) s t) 0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, sub_self] at key
  rw [key, pushedLoopCurve_zero, pushedLoopCurve_zero]
  exact gaussLinking_tiltedCircle_add (by norm_num) hu

/-- The Gauss linking integral of two copies of the lifted ellipse, one lifted above the other,
is `0`: both ellipses are made round, and a tilted circle and its lifted copy are not linked. -/
theorem gaussLinking_ellipseCurve_add {h u : ℝ} (hu : 0 < u) :
    gaussLinking 1 (ellipseCurve (1 / 8) (h + u)) (ellipseCurve (1 / 8) h) = 0 := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun w => ellipseCurve (1 / 8 + 5 / 16 * smoothTransition w) (h + u))
    (g₂ := fun w => ellipseCurve (1 / 8 + 5 / 16 * smoothTransition w) h)
    (contDiff_ellipseCurve contDiff_halfAxis (h + u)) (contDiff_ellipseCurve contDiff_halfAxis h)
    (fun _ s => ellipseCurve_add_one _ _ s) (fun _ t => ellipseCurve_add_one _ _ t)
    (fun w s t => ellipseCurve_ne (by linarith [smoothTransition.nonneg w]) (by linarith) s t)
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, mul_zero, add_zero, mul_one] at key
  rw [show (1 / 8 + 5 / 16 : ℝ) = 7 / 16 by norm_num] at key
  rw [key, ellipseCurve_round, ellipseCurve_round]
  exact gaussLinking_tiltedCircle_add (by norm_num) hu

/-! ### The shrunk loop and the pushed-in curve -/

/-- The height of a point of the band `firstLoop`. -/
private theorem snd_firstLoop (t s : ℝ) : (firstLoop (t, s)).2 = 1 / 4 * s := by
  simp [firstLoop, verticalBand]

/-- The shrunk band of the loop `x₁` around the left hole together with the band of the
pushed-in curve `Φ₁`. -/
def phiOnePair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiOneShrink (firstLoop p)) fun _ : Fin 1 => phiOneBand

/-- The set swept out by the two bands: the image of the loop under the shrinking, and the
pushed-in curve. -/
theorem bandSet_phiOnePair :
    bandSet phiOnePair = phiOneShrink '' bandSet (fun _ : Fin 1 => firstLoop) ∪
      bandSet fun _ : Fin 1 => phiOneBand := by
  rw [phiOnePair, bandSet_append, bandSet_comp]

/-- The shrunk loop and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiOnePair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiOnePair := by
  refine (isBandFamily_firstLoop.comp_of_preserves contMDiff_phiOneShrink
    injective_phiOneShrink preserves_phiOneShrink).append isBandFamily_phiOneBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiOneShrink.mono_left (image_subset_range _ _)

/-! ### The two bands in Euclidean 3-space -/

/-- In `ℝ³` the edges of the shrunk band of the loop around the left hole are pushed loops. -/
theorem edgeCurve_phiOnePair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiOnePair i p)) (Fin.castAdd 1 0) ε =
      pushedLoopCurve 1 (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiOnePair, Fin.append_left, coords3_toSpace, coe_phiOneShrink_fst,
    coe_firstLoop, phiOneShrink_snd, snd_firstLoop, stripPush_apply_zero, stripPush_apply_one,
    pushedLoopCurve]
  rfl

/-- In `ℝ³` the edges of the band of the pushed-in curve `Φ₁` are lifted ellipses. -/
theorem edgeCurve_phiOnePair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiOnePair i p)) (Fin.natAdd 1 0) ε =
      ellipseCurve (1 / 8) (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiOnePair, Fin.append_right, coords3_toSpace, coe_phiOneBand_fst,
    phiOneBand_snd, ellipseCurve]
  rfl

/-- **The shrunk loop around the left hole and the pushed-in curve `Φ₁` are linked once**: in
`ℝ³` the total linking integral of their two bands is `8π`.  Each band is untwisted, and each
edge of the one has Gauss linking integral `4π` with each edge of the other. -/
theorem totalLinkingIntegral_phiOnePair :
    totalLinkingIntegral (fun i p => toSpace (phiOnePair i p)) = 4 * π * ((2 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiOnePair_left,
    edgeCurve_phiOnePair_right]
  have e1 : gaussLinking 1 (pushedLoopCurve 1 (heightSquash (1, 1 / 4 * 1)))
      (pushedLoopCurve 1 (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_pushedLoopCurve_add (by linarith)
  have e2 : gaussLinking 1 (pushedLoopCurve 1 (heightSquash (1, 1 / 4 * 1)))
      (ellipseCurve (1 / 8) (1 / 4 * -1)) = 4 * π := by
    have hlt : |1 / 4 * -1 - heightSquash (1, 1 / 4 * 1)| < 1 / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← gaussLinking_ellipseCurve_pushedLoopCurve hlt]
    refine (gaussLinking_symm zero_le_one ?_ ?_ fun s t =>
      ellipseCurve_ne_pushedLoopCurve le_rfl (by norm_num) zero_le_one le_rfl hlt s t).symm
    · exact ((contDiff_ellipseCurve (f := fun _ => 1 / 8) contDiff_const _).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).of_le (by norm_num)
    · exact ((contDiff_pushedLoopCurve (f := fun _ => 1) contDiff_const _).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).of_le (by norm_num)
  have e3 : gaussLinking 1 (ellipseCurve (1 / 8) (1 / 4 * 1))
      (pushedLoopCurve 1 (heightSquash (1, 1 / 4 * -1))) = 4 * π :=
    gaussLinking_ellipseCurve_pushedLoopCurve (by rw [hrneg, abs_lt]; constructor <;> linarith)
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
a Hopf link of untwisted unknots on the class of the shrunk loop around the left hole together
with the pushed-in curve `Φ₁`. -/
theorem linkingFunctional_mk_phiOnePair (R : Type*) [CommRing R] (A : Rˣ) (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiOnePair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  have hv : ((2 : ℤ) : ZMod 4).val = 2 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiOnePair hK
    totalLinkingIntegral_phiOnePair, hv, hκ]
  ring

end Skein.TwicePuncturedDisc
