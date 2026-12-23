/-
The pushed-in curve `Φ₃` and the loop around both holes are not linked in Euclidean 3-space.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeShrink

/-!
# The curve `Φ₃` is not linked with the loop around both holes

The curve `Φ₃`, pushed into the thickened twice-punctured disc, lies over a thin ellipse around
the vertical diameter of the disc, at the height `2 cos θ` over its point of angle `θ`.  The loop
`y` around both holes, over the circle of radius `15 / 4` about the centre of the disc, crosses
that diameter twice, next to its two ends.  The shrinking moves the loop towards the centre
there, inside the two ends of the ellipse; in Euclidean 3-space, where the holes of the disc are
no obstruction, the pushed loop can then be contracted towards the centre without ever meeting
the curve.  The two knots are therefore unlinked in Euclidean 3-space.  This file computes the
total linking integral of the two bands, `0`, and from it the value of the linking functional of
`ℝ³` at twelfth roots of unity.

The Gauss linking integrals are computed along the family of pairs of disjoint curves in which
the radius of the pushed circle decreases from `15 / 4` to `1 / 8`: the small circle is not
moved by the push, and its plane projection does not meet that of the ellipse.

## Main definitions and results

* `Skein.TwicePuncturedDisc.phiThreeEdgeCurve`: the lifted ellipses, the edges of the band of
  `Φ₃`.
* `Skein.TwicePuncturedDisc.phiThreeOuterCurve`: the pushed circles about the origin.
* `Skein.TwicePuncturedDisc.phiThreeEdgeCurve_ne_phiThreeOuterCurve`: they do not meet.
* `Skein.TwicePuncturedDisc.phiThreeOuterPair`, `isBandFamily_phiThreeOuterPair`: the shrunk
  loop together with the pushed-in curve.
* `Skein.TwicePuncturedDisc.totalLinkingIntegral_phiThreeOuterPair`: the total linking integral
  `0`.
* `Skein.TwicePuncturedDisc.linkingFunctional_mk_phiThreeOuterPair`: the value of the linking
  functional.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace GaussLinking

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The lifted ellipse and the pushed circles -/

/-- The ellipse of semi-axes `1 / 4` and `63 / 16` about the origin, run through once in the
period `1`, lifted to the height `2 cos θ + h` over its point of angle `θ`: an edge of the band
of the pushed-in curve `Φ₃`. -/
def phiThreeEdgeCurve (h s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4 * cos (2 * π * s), 63 / 16 * sin (2 * π * s), 2 * cos (2 * π * s) + h)

/-- The circle of radius `r` about the origin, pushed along the vertical lines by the profile of
the curve `Φ₃`, at the constant height `h`, run through once in the period `1`. -/
def phiThreeOuterCurve (r h s : ℝ) : ℝ × ℝ × ℝ :=
  (r * cos (2 * π * s),
    r * sin (2 * π * s) + stripCutoff (r * cos (2 * π * s)) *
      (phiThreeProfile (r * sin (2 * π * s)) - r * sin (2 * π * s)), h)

/-- The lifted ellipses have period `1`. -/
theorem phiThreeEdgeCurve_add_one (h s : ℝ) :
    phiThreeEdgeCurve h (s + 1) = phiThreeEdgeCurve h s := by
  simp only [phiThreeEdgeCurve, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The pushed circles have period `1`. -/
theorem phiThreeOuterCurve_add_one (r h s : ℝ) :
    phiThreeOuterCurve r h (s + 1) = phiThreeOuterCurve r h s := by
  simp only [phiThreeOuterCurve, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The push does not move the circle of radius `1 / 8`: the pushed curve is a level circle. -/
theorem phiThreeOuterCurve_eighth (h : ℝ) :
    phiThreeOuterCurve (1 / 8) h = tiltedCircle 0 (1 / 8) 0 h := by
  funext s
  have hs1 := sin_le_one (2 * π * s)
  have hs2 := neg_one_le_sin (2 * π * s)
  have hP : phiThreeProfile (1 / 8 * sin (2 * π * s)) = 1 / 8 * sin (2 * π * s) :=
    phiThreeProfile_of_mem ⟨by linarith, by linarith⟩
  simp only [phiThreeOuterCurve, tiltedCircle, hP, sub_self, mul_zero, add_zero, zero_add,
    zero_mul]

/-- A lifted ellipse is a curve of class `C²`. -/
theorem contDiff_phiThreeEdgeCurve (h : ℝ) : ContDiff ℝ 2 (phiThreeEdgeCurve h) := by
  unfold phiThreeEdgeCurve
  fun_prop

/-- A family of pushed circles whose radius depends smoothly on the parameter of the family is
smooth in the two parameters together. -/
theorem contDiff_phiThreeOuterCurve {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => phiThreeOuterCurve (f p.1) h p.2 := by
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hf2 : ContDiff ℝ 2 f := hf.of_le hle
  have hP : ContDiff ℝ 2 phiThreeProfile := contDiff_phiThreeProfile.of_le hle
  have hβ : ContDiff ℝ 2 stripCutoff := contDiff_stripCutoff.of_le hle
  unfold phiThreeOuterCurve
  fun_prop

/-- **A lifted ellipse and a pushed circle of radius at most `15 / 4` at nearby heights do not
meet.**  If the two curves are at the same height over the same point of the plane, the point of
the ellipse has `|cos θ| < 1 / 4`: it lies at a distance larger than `15 / 4` from the horizontal
axis.  The push moves the points of a circle of radius at most `15 / 4` towards the horizontal
axis, so that they stay within `15 / 4` of it. -/
theorem phiThreeEdgeCurve_ne_phiThreeOuterCurve {r h₁ h₂ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 15 / 4)
    (h : |h₁ - h₂| < 1 / 2) (t s : ℝ) :
    phiThreeEdgeCurve h₁ t ≠ phiThreeOuterCurve r h₂ s := by
  intro heq
  have e2 : 63 / 16 * sin (2 * π * t) =
      r * sin (2 * π * s) + stripCutoff (r * cos (2 * π * s)) *
        (phiThreeProfile (r * sin (2 * π * s)) - r * sin (2 * π * s)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
  have e3 : 2 * cos (2 * π * t) + h₁ = h₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hZ1 := sin_le_one (2 * π * s)
  have hZ2 := neg_one_le_sin (2 * π * s)
  have hβ0 := stripCutoff_nonneg (r * cos (2 * π * s))
  have hβ1 := stripCutoff_le_one (r * cos (2 * π * s))
  obtain ⟨hl, hu⟩ := abs_lt.1 h
  have hy1 : -15 / 4 ≤ r * sin (2 * π * s) := by
    nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ sin (2 * π * s) + 1)]
  have hy2 : r * sin (2 * π * s) ≤ 15 / 4 := by
    nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 - sin (2 * π * s))]
  generalize cos (2 * π * t) = c at e3 hcs
  generalize sin (2 * π * t) = S at e2 hcs
  generalize stripCutoff (r * cos (2 * π * s)) = β at e2 hβ0 hβ1
  generalize r * sin (2 * π * s) = y at e2 hy1 hy2
  have hc2 : c ^ 2 < 1 / 16 := by nlinarith
  -- the pushed point stays within `15 / 4` of the horizontal axis
  have hb : -15 / 4 ≤ y + β * (phiThreeProfile y - y) ∧
      y + β * (phiThreeProfile y - y) ≤ 15 / 4 := by
    rcases le_or_gt y (-7 / 2) with ha | ha
    · have p1 : y ≤ phiThreeProfile y := by
        rw [phiThreeProfile_of_le ha]
        exact le_pushRight _ _
      have p2 := phiThreeProfile_le_of_le ha
      generalize phiThreeProfile y = P at p1 p2
      constructor
      · nlinarith only [mul_nonneg hβ0 (sub_nonneg.2 p1), hy1]
      · nlinarith only [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 p1), p2]
    rcases le_or_gt y (7 / 2) with ha' | ha'
    · rw [phiThreeProfile_of_mem ⟨ha.le, ha'⟩, sub_self, mul_zero, add_zero]
      exact ⟨hy1, hy2⟩
    · have p1 : phiThreeProfile y ≤ y := by
        rw [phiThreeProfile_of_ge ha.le]
        exact pushLeft_le _ _
      have p2 : 7 / 2 < phiThreeProfile y := by
        rw [phiThreeProfile_of_ge ha.le]
        exact lt_pushLeft ha'
      generalize phiThreeProfile y = P at p1 p2
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 p1), p2]
      · nlinarith only [mul_nonneg hβ0 (sub_nonneg.2 p1), hy2]
  rw [← e2] at hb
  nlinarith [hb.1, hb.2]

/-- Two pushed circles at different heights do not meet. -/
theorem phiThreeOuterCurve_ne {r r' h h' : ℝ} (hh : h ≠ h') (s t : ℝ) :
    phiThreeOuterCurve r h s ≠ phiThreeOuterCurve r' h' t :=
  fun heq => hh (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq)

/-! ### The Gauss linking integrals -/

/-- **The Gauss linking integral of an edge of the band of the pushed-in curve `Φ₃` and an edge
of the shrunk band of the loop around both holes is `0`.**  Along the family in which the radius
of the pushed circle decreases to `1 / 8` the two curves never meet; at its end the plane
projections of the two curves do not meet. -/
theorem gaussLinking_phiThreeEdgeCurve_phiThreeOuterCurve {h₁ h₂ : ℝ}
    (h : |h₁ - h₂| < 1 / 2) :
    gaussLinking 1 (phiThreeEdgeCurve h₁) (phiThreeOuterCurve (15 / 4) h₂) = 0 := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun _ => phiThreeEdgeCurve h₁)
    (g₂ := fun u => phiThreeOuterCurve (15 / 4 - 29 / 8 * smoothTransition u) h₂)
    ((contDiff_phiThreeEdgeCurve h₁).comp contDiff_snd)
    (contDiff_phiThreeOuterCurve (contDiff_const.sub (contDiff_const.mul
      smoothTransition.contDiff)) h₂)
    (fun _ s => phiThreeEdgeCurve_add_one _ s) (fun _ t => phiThreeOuterCurve_add_one _ _ t)
    (fun u s t => phiThreeEdgeCurve_ne_phiThreeOuterCurve
      (by linarith [smoothTransition.le_one u]) (by linarith [smoothTransition.nonneg u]) h s t)
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, mul_zero, sub_zero, mul_one] at key
  rw [show (15 / 4 - 29 / 8 : ℝ) = 1 / 8 by norm_num] at key
  have hne : ∀ s t, phiThreeEdgeCurve h₁ s ≠ tiltedCircle 0 (1 / 8) 0 h₂ t := fun s t => by
    rw [← phiThreeOuterCurve_eighth]
    exact phiThreeEdgeCurve_ne_phiThreeOuterCurve (by norm_num) (by norm_num) h s t
  rw [key, phiThreeOuterCurve_eighth,
    gaussLinking_eq_sum_over one_pos (contDiff_phiThreeEdgeCurve h₁)
      (contDiff_tiltedCircle 0 (1 / 8) 0 h₂) (fun s => phiThreeEdgeCurve_add_one h₁ s)
      (periodic_tiltedCircle 0 (1 / 8) 0 h₂) hne (a := 0) (b := 0) (C := ∅) (by simp) (by simp)
      (fun p _ hp => ?_) (by simp)]
  · simp
  · exfalso
    obtain ⟨e1, e2⟩ := planeDistSq_eq_zero_iff.mp hp
    have e1' : 1 / 4 * cos (2 * π * p.1) = 0 + 1 / 8 * cos (2 * π * p.2) := e1
    have e2' : 63 / 16 * sin (2 * π * p.1) = 1 / 8 * sin (2 * π * p.2) := e2
    have hcs := sin_sq_add_cos_sq (2 * π * p.1)
    have hCS := sin_sq_add_cos_sq (2 * π * p.2)
    generalize cos (2 * π * p.1) = c at e1' hcs
    generalize sin (2 * π * p.1) = S at e2' hcs
    generalize cos (2 * π * p.2) = C at e1' hCS
    generalize sin (2 * π * p.2) = Z at e2' hCS
    have hC : C = 2 * c := by linarith
    have hZ : Z = 63 / 2 * S := by linarith
    subst hC hZ
    nlinarith [sq_nonneg S]

/-- The Gauss linking integral of two copies of the pushed circle of radius `15 / 4`, one lifted
above the other, is `0`: the radius is decreased for both, and a level circle and its lifted
copy are not linked. -/
theorem gaussLinking_phiThreeOuterCurve_add {h u : ℝ} (hu : 0 < u) :
    gaussLinking 1 (phiThreeOuterCurve (15 / 4) (h + u)) (phiThreeOuterCurve (15 / 4) h) = 0 := by
  have key := gaussLinking_eq_of_smooth_family (T := 1)
    (g₁ := fun w => phiThreeOuterCurve (15 / 4 - 29 / 8 * smoothTransition w) (h + u))
    (g₂ := fun w => phiThreeOuterCurve (15 / 4 - 29 / 8 * smoothTransition w) h)
    (contDiff_phiThreeOuterCurve (contDiff_const.sub (contDiff_const.mul
      smoothTransition.contDiff)) (h + u))
    (contDiff_phiThreeOuterCurve (contDiff_const.sub (contDiff_const.mul
      smoothTransition.contDiff)) h)
    (fun _ s => phiThreeOuterCurve_add_one _ _ s) (fun _ t => phiThreeOuterCurve_add_one _ _ t)
    (fun _ s t => phiThreeOuterCurve_ne (by linarith) s t) 0 1
  simp only [smoothTransition.zero, smoothTransition.one, mul_zero, sub_zero, mul_one] at key
  rw [show (15 / 4 - 29 / 8 : ℝ) = 1 / 8 by norm_num] at key
  rw [key, phiThreeOuterCurve_eighth, phiThreeOuterCurve_eighth]
  exact gaussLinking_tiltedCircle_add (by norm_num) hu

/-- **A lifted ellipse of the curve `Φ₃` and its lifted copy are not linked**: the plane
projection of the ellipse has no double point at which the heights differ. -/
theorem gaussLinking_phiThreeEdgeCurve_add {h u : ℝ} (hu : 0 < u) :
    gaussLinking 1 (phiThreeEdgeCurve (h + u)) (phiThreeEdgeCurve h) = 0 := by
  have e : phiThreeEdgeCurve (h + u) = fun t => phiThreeEdgeCurve h t + (0, 0, u) := by
    funext t
    simp only [phiThreeEdgeCurve, Prod.mk_add_mk, add_zero]
    rw [add_assoc]
  have hcos : ∀ s t, planeDistSq (phiThreeEdgeCurve h) (phiThreeEdgeCurve h) (s, t) = 0 →
      cos (2 * π * s) = cos (2 * π * t) := by
    intro s t hp
    rw [planeDistSq_eq_zero_iff] at hp
    have h1 : 1 / 4 * cos (2 * π * s) = 1 / 4 * cos (2 * π * t) := hp.1
    linarith
  have hne : ∀ s t,
      phiThreeEdgeCurve h s + ((0 : ℝ), (0 : ℝ), u) ≠ phiThreeEdgeCurve h t := by
    intro s t heq
    have h1 : 1 / 4 * cos (2 * π * s) + 0 = 1 / 4 * cos (2 * π * t) := congrArg Prod.fst heq
    have h3 : 2 * cos (2 * π * s) + h + u = 2 * cos (2 * π * t) + h :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    linarith
  rw [e, gaussLinking_symm zero_le_one
    (((contDiff_phiThreeEdgeCurve h).add contDiff_const).of_le (by norm_num))
    ((contDiff_phiThreeEdgeCurve h).of_le (by norm_num)) hne,
    gaussLinking_add_vertical_eq_sum one_pos (contDiff_phiThreeEdgeCurve h)
      (fun s => phiThreeEdgeCurve_add_one h s) ∅ (by simp) (fun s t hp hpos => ?_) (by simp)
      (by simp) hu (by simp)]
  · simp
  · exfalso
    have h4 := hcos s t hp
    simp only [heightDiff, phiThreeEdgeCurve, h4, sub_self, lt_self_iff_false] at hpos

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
curve `Φ₃`. -/
def phiThreeOuterPair : Fin (1 + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun _ : Fin 1 => fun p => phiThreeShrink (outerLoop p)) fun _ : Fin 1 =>
    phiThreeBand

/-- The set swept out by the two bands: the image of the loop under the shrinking, and the
pushed-in curve. -/
theorem bandSet_phiThreeOuterPair :
    bandSet phiThreeOuterPair = phiThreeShrink '' bandSet (fun _ : Fin 1 => outerLoop) ∪
      bandSet fun _ : Fin 1 => phiThreeBand := by
  rw [phiThreeOuterPair, bandSet_append, bandSet_comp]

/-- The shrunk loop and the pushed-in curve form a family of bands. -/
theorem isBandFamily_phiThreeOuterPair :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) phiThreeOuterPair := by
  refine (isBandFamily_outerLoop.comp_of_preserves contMDiff_phiThreeShrink
    injective_phiThreeShrink preserves_phiThreeShrink).append isBandFamily_phiThreeBand ?_
  rw [bandSet_comp]
  exact disjoint_range_phiThreeShrink.mono_left (image_subset_range _ _)

/-! ### The two bands in Euclidean 3-space -/

/-- In `ℝ³` the edges of the shrunk band of the loop around both holes are pushed circles of
radius `15 / 4`. -/
theorem edgeCurve_phiThreeOuterPair_left (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiThreeOuterPair i p)) (Fin.castAdd 1 0) ε =
      phiThreeOuterCurve (15 / 4) (heightSquash (1, 1 / 4 * ε)) := by
  funext s
  simp only [edgeCurve, phiThreeOuterPair, Fin.append_left, coords3_toSpace,
    coe_phiThreeShrink_fst, coe_outerLoop_fst, phiThreeShrink_snd, snd_outerLoop,
    phiThreeOuterCurve]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg (fun x : ℝ => 15 / 4 * sin (2 * π * s) + x *
    (phiThreeProfile (15 / 4 * sin (2 * π * s)) - 15 / 4 * sin (2 * π * s)))
    (one_mul (stripCutoff (15 / 4 * cos (2 * π * s))))

/-- In `ℝ³` the edges of the band of the pushed-in curve `Φ₃` are lifted ellipses. -/
theorem edgeCurve_phiThreeOuterPair_right (ε : ℝ) :
    edgeCurve (fun i p => toSpace (phiThreeOuterPair i p)) (Fin.natAdd 1 0) ε =
      phiThreeEdgeCurve (1 / 4 * ε) := by
  funext s
  simp only [edgeCurve, phiThreeOuterPair, Fin.append_right, coords3_toSpace,
    coe_phiThreeBand_fst, phiThreeBand_snd, phiThreeEdgeCurve]
  rfl

/-- **The shrunk loop around both holes and the pushed-in curve `Φ₃` are not linked**: in `ℝ³`
the total linking integral of their two bands is `0`.  Each band is untwisted, and each edge of
the one has Gauss linking integral `0` with each edge of the other. -/
theorem totalLinkingIntegral_phiThreeOuterPair :
    totalLinkingIntegral (fun i p => toSpace (phiThreeOuterPair i p)) =
      4 * π * ((0 : ℤ) : ℝ) := by
  obtain ⟨hr0, hr1, hrneg⟩ := heightSquash_one_quarter
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, edgeCurve_phiThreeOuterPair_left,
    edgeCurve_phiThreeOuterPair_right]
  have e1 : gaussLinking 1 (phiThreeOuterCurve (15 / 4) (heightSquash (1, 1 / 4 * 1)))
      (phiThreeOuterCurve (15 / 4) (heightSquash (1, 1 / 4 * -1))) = 0 := by
    have e : heightSquash (1, 1 / 4 * 1) =
        heightSquash (1, 1 / 4 * -1) + 2 * heightSquash (1, 1 / 4 * 1) := by rw [hrneg]; ring
    rw [e]
    exact gaussLinking_phiThreeOuterCurve_add (by linarith)
  have e2 : gaussLinking 1 (phiThreeOuterCurve (15 / 4) (heightSquash (1, 1 / 4 * 1)))
      (phiThreeEdgeCurve (1 / 4 * -1)) = 0 := by
    have hlt : |1 / 4 * -1 - heightSquash (1, 1 / 4 * 1)| < 1 / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← gaussLinking_phiThreeEdgeCurve_phiThreeOuterCurve hlt]
    refine (gaussLinking_symm zero_le_one ?_ ?_ fun s t =>
      phiThreeEdgeCurve_ne_phiThreeOuterCurve (by norm_num) le_rfl hlt s t).symm
    · exact (contDiff_phiThreeEdgeCurve _).of_le (by norm_num)
    · exact ((contDiff_phiThreeOuterCurve (f := fun _ => 15 / 4) contDiff_const _).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).of_le (by norm_num)
  have e3 : gaussLinking 1 (phiThreeEdgeCurve (1 / 4 * 1))
      (phiThreeOuterCurve (15 / 4) (heightSquash (1, 1 / 4 * -1))) = 0 :=
    gaussLinking_phiThreeEdgeCurve_phiThreeOuterCurve
      (by rw [hrneg, abs_lt]; constructor <;> linarith)
  have e4 : gaussLinking 1 (phiThreeEdgeCurve (1 / 4 * 1))
      (phiThreeEdgeCurve (1 / 4 * -1)) = 0 := by
    have e : (1 / 4 * 1 : ℝ) = 1 / 4 * -1 + 1 / 2 := by norm_num
    rw [e]
    exact gaussLinking_phiThreeEdgeCurve_add (by norm_num)
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-! ### The linking functional -/

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2` of two
unlinked untwisted unknots on the class of the shrunk loop around both holes together with the
pushed-in curve `Φ₃`. -/
theorem linkingFunctional_mk_phiThreeOuterPair (R : Type*) [CommRing R] (A : Rˣ)
    (hA : A ^ 12 = 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet phiThreeOuterPair) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A K)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by
  have hv : ((0 : ℤ) : ZMod 4).val = 0 := by decide
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_phiThreeOuterPair hK
    totalLinkingIntegral_phiThreeOuterPair, hv, pow_zero, mul_one]

end Skein.TwicePuncturedDisc
