/-
A cup, a cap and the closed curve they make: tangles that are vertical near their end points.
-/
import Canon.Lemmas.TangleSkeleton.TiltedCircle
import Canon.Lemmas.Analysis.SmoothWave

/-!
# A cup, a cap and the closed curve they make

The curves `t ↦ (3/2 - b (cos t) / 2, 0, 1 + sin t / 2)`, where `b` runs from the identity to an
odd smooth step that is constant equal to `±1` near `±1`, are closed curves in the box of width
`3` and height `2`: the first is an ellipse and the last one consists of a cap above the level
`z = 1` and a cup below it, which meet this level in vertical segments at `x = 1` and `x = 2`.
The cap and the cup are tangles that are vertical near their end points, and the cap stacked on
the cup is the closed curve.

## Main definitions

* `Real.oddStep`, `Real.blendStep`: the step and the functions between the identity and it.
* `Tangle.stadiumCurve`, `Tangle.stadium`: the closed curves and their tangles of one circle.
* `TangleSkeleton.topArc`: the skeleton of one arc from the second top point to the first.
* `Tangle.capArc`, `Tangle.cap`: the cap, a tangle on `TangleSkeleton.bottomArc`.
* `Tangle.cupArc`, `Tangle.cup`: the cup, a tangle on `TangleSkeleton.topArc`.

## Main statements

* `Tangle.cap_isStack`: the cap stacked on the cup is the last closed curve.
* `Tangle.contDiff_stadium`, `Tangle.stadium_zero_toFun`: the closed curves form a smooth family
  that starts at the ellipse of `Tangle.tiltedCircle 0` moved by `1/2` to the right.
* `Tangle.deriv_capArc_near_ends`, `Tangle.deriv_cupArc_near_ends`: the cap and the cup are
  vertical on the first and on the last third of their arcs.
-/

open Set Function
open scoped ContDiff Manifold

noncomputable section

namespace Real

/-- The odd step `c ↦ 2 smoothTransition (c + 1/2) - 1`: it is `-1` for `c ≤ -1/2` and `1` for
`c ≥ 1/2`. -/
def oddStep (c : ℝ) : ℝ := 2 * smoothTransition (c + 1 / 2) - 1

/-- The odd step is `1` at every `c ≥ 1 / 2`. -/
theorem oddStep_of_half_le {c : ℝ} (h : 1 / 2 ≤ c) : oddStep c = 1 := by
  rw [oddStep, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The odd step is `-1` at every `c ≤ -(1 / 2)`. -/
theorem oddStep_of_le_neg_half {c : ℝ} (h : c ≤ -(1 / 2)) : oddStep c = -1 := by
  rw [oddStep, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The odd step is an odd function. -/
theorem oddStep_neg (c : ℝ) : oddStep (-c) = -oddStep c := by
  rw [oddStep, oddStep, show -c + 1 / 2 = 1 - (c + 1 / 2) by ring, smoothTransition_one_sub]
  ring

/-- The odd step is at most `1` in absolute value. -/
theorem abs_oddStep_le_one (c : ℝ) : |oddStep c| ≤ 1 := by
  have h0 := smoothTransition.nonneg (c + 1 / 2)
  have h1 := smoothTransition.le_one (c + 1 / 2)
  exact abs_le.2 ⟨by unfold oddStep; linarith, by unfold oddStep; linarith⟩

/-- The odd step is positive at every positive number. -/
theorem oddStep_pos {c : ℝ} (h : 0 < c) : 0 < oddStep c := by
  have := half_lt_smoothTransition (x := c + 1 / 2) (by linarith)
  unfold oddStep
  linarith

/-- The odd step is a smooth function. -/
theorem contDiff_oddStep : ContDiff ℝ ∞ oddStep :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub
    contDiff_const

/-- The derivative of the odd step at `c` is twice the derivative of `Real.smoothTransition` at `c +
1 / 2`. -/
theorem hasDerivAt_oddStep (c : ℝ) :
    HasDerivAt oddStep (2 * deriv smoothTransition (c + 1 / 2)) c := by
  have h : HasDerivAt (fun y : ℝ => smoothTransition (y + 1 / 2))
      (deriv smoothTransition (c + 1 / 2)) c :=
    (hasDerivAt_smoothTransition (c + 1 / 2)).comp_add_const c (1 / 2)
  exact (h.const_mul 2).sub_const 1

/-- The functions between the identity, for `l = 0`, and the odd step, for `l = 1`. -/
def blendStep (l c : ℝ) : ℝ := (1 - l) * c + l * oddStep c

/-- For `l = 0` the function `blendStep l` is the identity. -/
theorem blendStep_zero (c : ℝ) : blendStep 0 c = c := by simp [blendStep]

/-- For `l = 1` the function `blendStep l` is the odd step. -/
theorem blendStep_one (c : ℝ) : blendStep 1 c = oddStep c := by simp [blendStep]

/-- Each function `blendStep l` is odd. -/
theorem blendStep_neg (l c : ℝ) : blendStep l (-c) = -blendStep l c := by
  rw [blendStep, blendStep, oddStep_neg]
  ring

/-- For `l` in `[0, 1]` and `|c| ≤ 1` the value `blendStep l c` is at most `1` in absolute value. -/
theorem abs_blendStep_le_one {l c : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hc : |c| ≤ 1) :
    |blendStep l c| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_oddStep_le_one c)
  have hl' : 0 ≤ 1 - l := sub_nonneg.2 hl.2
  refine abs_le.2 ⟨?_, ?_⟩ <;> unfold blendStep <;>
    nlinarith [mul_le_mul_of_nonneg_left h1 hl', mul_le_mul_of_nonneg_left h2 hl',
      mul_le_mul_of_nonneg_left h3 hl.1, mul_le_mul_of_nonneg_left h4 hl.1]

/-- For `l` in `[0, 1]` the function `blendStep l` is positive at every positive number. -/
theorem blendStep_pos {l c : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hc : 0 < c) :
    0 < blendStep l c := by
  have hs := oddStep_pos hc
  have h1 := mul_nonneg (sub_nonneg.2 hl.2) hc.le
  rcases hl.1.eq_or_lt with rfl | h0
  · rw [blendStep_zero]
    exact hc
  · have := mul_pos h0 hs
    unfold blendStep
    linarith

/-- For `l` in `[0, 1]` the function `blendStep l` vanishes at `0` only. -/
theorem eq_zero_of_blendStep_eq_zero {l c : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h : blendStep l c = 0) : c = 0 := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with h0 | h0
  · have := blendStep_pos hl (neg_pos.2 h0)
    rw [blendStep_neg, h] at this
    simp at this
  · exact (blendStep_pos hl h0).ne' h

/-- The value `blendStep (l p) (c p)` is a smooth function of `p` when `l` and `c` are smooth. -/
theorem contDiff_blendStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l c : E → ℝ}
    (hl : ContDiff ℝ ∞ l) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p => blendStep (l p) (c p) :=
  ((contDiff_const.sub hl).mul hc).add (hl.mul (contDiff_oddStep.comp hc))

/-- The derivative of `blendStep l` at `c` is `1 - l + l * (2 * deriv smoothTransition (c + 1 /
2))`. -/
theorem hasDerivAt_blendStep (l c : ℝ) :
    HasDerivAt (blendStep l) (1 - l + l * (2 * deriv smoothTransition (c + 1 / 2))) c := by
  have h : HasDerivAt (fun y : ℝ => (1 - l) * y + l * oddStep y)
      ((1 - l) * 1 + l * (2 * deriv smoothTransition (c + 1 / 2))) c :=
    ((hasDerivAt_id c).const_mul (1 - l)).fun_add ((hasDerivAt_oddStep c).const_mul l)
  exact h.congr_deriv (by ring)

end Real

namespace Tangle

open Real

/-! ### The closed curves -/

/-- The closed curve `t ↦ (3/2 - blendStep l (cos t) / 2, 0, 1 + sin t / 2)`. -/
def stadiumCurve (l t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 - blendStep l (Real.cos t) / 2, 0, 1 + Real.sin t / 2]

/-- The point `stadiumCurve (l p) (t p)` is a smooth function of `p` when `l` and `t` are smooth. -/
theorem contDiff_stadiumCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l t : E → ℝ} (hl : ContDiff ℝ ∞ l) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun p => stadiumCurve (l p) (t p) :=
  contDiff_vec3
    (contDiff_const.sub ((contDiff_blendStep hl (Real.contDiff_cos.comp ht)).div_const 2))
    contDiff_const (contDiff_const.add ((Real.contDiff_sin.comp ht).div_const 2))

/-- The velocity of the closed curves. -/
theorem hasDerivAt_stadiumCurve (l t : ℝ) :
    HasDerivAt (stadiumCurve l)
      !₂[(1 - l + l * (2 * deriv smoothTransition (Real.cos t + 1 / 2))) * Real.sin t / 2, 0,
        Real.cos t / 2] t := by
  have h0 : HasDerivAt (fun t => 3 / 2 - blendStep l (Real.cos t) / 2)
      ((1 - l + l * (2 * deriv smoothTransition (Real.cos t + 1 / 2))) * Real.sin t / 2) t := by
    have h := (hasDerivAt_blendStep l (Real.cos t)).comp t (Real.hasDerivAt_cos t)
    exact ((h.div_const 2).const_sub (3 / 2)).congr_deriv (by ring)
  exact EuclideanSurface.hasDerivAt_vec3 h0 (hasDerivAt_const t 0)
    (((Real.hasDerivAt_sin t).div_const 2).const_add 1)

/-- The closed curves have the period `2 * π`. -/
theorem periodic_stadiumCurve (l : ℝ) : Periodic (stadiumCurve l) (2 * Real.pi) := fun t => by
  simp [stadiumCurve]

/-- For `l` in `[0, 1]` the velocity of the closed curves vanishes nowhere. -/
theorem deriv_stadiumCurve_ne_zero {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (stadiumCurve l) t ≠ 0 := by
  rw [(hasDerivAt_stadiumCurve l t).deriv]
  intro h0
  have e0 : (1 - l + l * (2 * deriv smoothTransition (Real.cos t + 1 / 2))) * Real.sin t / 2 =
      0 := congrArg (· 0) h0
  have e2 : Real.cos t / 2 = 0 := congrArg (· 2) h0
  have hc : Real.cos t = 0 := by linarith
  rw [hc, zero_add, smoothTransition_hasDerivAt_half.deriv] at e0
  have hs : Real.sin t = 0 := by
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 e0).resolve_right two_ne_zero) with h | h
    · linarith [hl.1]
    · exact h
  have := Real.sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

/-- For `l` in `[0, 1]` the closed curves are injective modulo their period. -/
theorem stadiumCurve_injective {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : stadiumCurve l s = stadiumCurve l t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e0 : 3 / 2 - blendStep l (Real.cos s) / 2 = 3 / 2 - blendStep l (Real.cos t) / 2 :=
    congrArg (· 0) h
  have e2 : 1 + Real.sin s / 2 = 1 + Real.sin t / 2 := congrArg (· 2) h
  have hs : Real.sin s = Real.sin t := by linarith
  have hb : blendStep l (Real.cos s) = blendStep l (Real.cos t) := by linarith
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by rw [Real.cos_sq', Real.cos_sq', hs]
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hc | hc
  · exact hc
  · rw [hc, blendStep_neg] at hb
    have h0 : Real.cos t = 0 := eq_zero_of_blendStep_eq_zero hl (by linarith)
    rw [hc, h0, neg_zero]

/-- For `l` in `[0, 1]` the closed curves lie in the open box of width `3` and height `2`. -/
theorem stadiumCurve_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    stadiumCurve l t ∈ tangleBoxInterior 3 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_blendStep_le_one hl (Real.abs_cos_le_one t))
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  show 3 / 2 - blendStep l (Real.cos t) / 2 ∈ Ioo (0 : ℝ) 3 ∧
    (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
    1 + Real.sin t / 2 ∈ Ioo (0 : ℝ) 2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩⟩

/-- The knot of the closed curve with `l = Real.smoothTransition u`. -/
def stadiumLink (u : ℝ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => stadiumCurve (smoothTransition u))
    (fun _ => contDiff_stadiumCurve contDiff_const contDiff_id)
    (fun _ => periodic_stadiumCurve _)
    (fun _ t =>
      deriv_stadiumCurve_ne_zero ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ t)
    (fun _ _ _ _ h => ⟨Subsingleton.elim _ _,
      stadiumCurve_injective ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ h⟩)

/-- The knot `stadiumLink u` is the closed curve `stadiumCurve (smoothTransition u)`. -/
theorem stadiumLink_apply (u : ℝ) (i : Fin 1) (t : ℝ) :
    stadiumLink u i t = stadiumCurve (smoothTransition u) t :=
  rfl

/-- The knot `stadiumLink u` lies in the open box of width `3` and height `2`. -/
theorem stadiumLink_mem (u : ℝ) (i : Fin 1) (t : ℝ) :
    stadiumLink u i t ∈ tangleBoxInterior 3 2 := by
  rw [stadiumLink_apply]
  exact stadiumCurve_mem ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ t

/-- The tangle of one circle, the closed curve with `l = Real.smoothTransition u`, in the box
of width `3` and height `2`: for `u = 0` an ellipse, for `u = 1` a cap on a cup. -/
def stadium (u : ℝ) : Tangle (TangleSkeleton.ofCircles 1) :=
  ofLink 3 2 (by norm_num) (by norm_num) (stadiumLink u) (stadiumLink_mem u)

/-- The circle of the tangle `stadium u` at the point `Circle.exp t` is the point `stadiumCurve
(smoothTransition u) t`. -/
theorem stadium_circ_exp (u : ℝ) (i : Fin 1) (t : ℝ) :
    (stadium u).circ i (Circle.exp t) = stadiumCurve (smoothTransition u) t :=
  (stadiumLink u).apply_arg_exp i t

/-- The family of the closed curves is smooth. -/
theorem contDiff_stadium (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (stadium p.1).circ i (Circle.exp p.2) := by
  rw [funext fun p : ℝ × ℝ => stadium_circ_exp p.1 i p.2]
  exact contDiff_stadiumCurve (smoothTransition.contDiff.comp contDiff_fst) contDiff_snd

/-- The oriented image of the tangle of a closed curve: the points of the curve with their unit
tangents. -/
theorem orientedImage_stadium (u : ℝ) :
    (stadium u).orientedImage = range (unitTangent (stadiumCurve (smoothTransition u))) :=
  (orientedImage_ofLink _ _ _ _ _ _).trans (iUnion_fin_one _)

/-- The first closed curve is the ellipse of `Tangle.tiltedCircle 0` moved by `1/2` to the
right. -/
theorem stadium_zero_toFun (p : (TangleSkeleton.ofCircles 1).Point) :
    (stadium 0).toFun p =
      !₂[(tiltedCircle 0).toFun p 0 + 1 / 2, (tiltedCircle 0).toFun p 1,
        (tiltedCircle 0).toFun p 2] := by
  rcases p with ⟨i, z⟩ | ⟨j, -⟩
  · show stadiumCurve (smoothTransition 0) (Complex.arg (z : ℂ)) =
      !₂[tiltCurve (smoothTransition 0) (Complex.arg (z : ℂ)) 0 + 1 / 2,
        tiltCurve (smoothTransition 0) (Complex.arg (z : ℂ)) 1,
        tiltCurve (smoothTransition 0) (Complex.arg (z : ℂ)) 2]
    rw [smoothTransition.zero]
    ext k
    fin_cases k <;> simp [stadiumCurve, tiltCurve, blendStep_zero]
    ring
  · exact j.elim0

/-- A curve run at another positive speed has the same unit tangents. -/
theorem unitTangent_comp_const_mul (f : ℝ → EuclideanSpace ℝ (Fin 3)) {b : ℝ} (hb : 0 < b)
    (s : ℝ) : unitTangent (fun t => f (b * t)) s = unitTangent f (b * s) := by
  rw [unitTangent, unitTangent, deriv_comp_mul_left b f s, norm_smul, Real.norm_of_nonneg hb.le,
    mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hb.ne', one_mul]

/-- The unit tangent of the closed curve `stadiumCurve l` has the period `2 * π`. -/
theorem periodic_unitTangent_stadiumCurve (l : ℝ) :
    Periodic (unitTangent (stadiumCurve l)) (2 * Real.pi) := fun t => by
  rw [← unitTangent_comp_add_const, funext (periodic_stadiumCurve l)]

/-- Where `|cos t| ≥ 1/2` the last closed curve is vertical. -/
theorem deriv_stadiumCurve_one_apply {t : ℝ} (h : 1 / 2 ≤ |Real.cos t|) :
    deriv (stadiumCurve 1) t 0 = 0 ∧ deriv (stadiumCurve 1) t 1 = 0 := by
  rw [(hasDerivAt_stadiumCurve 1 t).deriv]
  have hd : deriv smoothTransition (Real.cos t + 1 / 2) = 0 := by
    rcases le_abs.1 h with h1 | h1
    · exact deriv_smoothTransition_of_one_le (by linarith)
    · exact deriv_smoothTransition_of_nonpos (by linarith)
  refine ⟨?_, rfl⟩
  show (1 - 1 + 1 * (2 * deriv smoothTransition (Real.cos t + 1 / 2))) * Real.sin t / 2 = 0
  rw [hd]
  ring

/-- For `s` in `[0, 1 / 3]` or in `[1 - 1 / 3, 1]` the cosine of `π * s` is at least `1 / 2` in
absolute value. -/
theorem half_le_abs_cos_pi_mul {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (1 - 1 / 3) 1) :
    1 / 2 ≤ |Real.cos (Real.pi * s)| := by
  have hpi := Real.pi_pos
  rcases hs with hs | hs
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi * s) (y := Real.pi / 3)
      (mul_nonneg hpi.le hs.1) (by linarith) (by nlinarith [hs.2])
    rw [Real.cos_pi_div_three] at h
    exact h.trans (le_abs_self _)
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi - Real.pi / 3) (y := Real.pi * s)
      (by linarith) (by nlinarith [hs.2]) (by nlinarith [hs.1])
    rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h
    exact (by linarith : (1 : ℝ) / 2 ≤ -Real.cos (Real.pi * s)).trans (neg_le_abs _)

end Tangle

/-- The skeleton of a tangle with one arc, which runs from the top point `1` to the top point
`0`. -/
def TangleSkeleton.topArc : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends :=
    { toFun := fun p => if p.2 then .inl 0 else .inl 1
      invFun := Sum.elim (![(0, true), (0, false)] : Fin 2 → Fin 1 × Bool) fun k => k.elim0
      left_inv := by decide
      right_inv := by decide }

namespace Tangle

open Real

/-! ### The cap and the cup -/

/-- The cap `s ↦ (3/2 - oddStep (cos (π s)) / 2, 0, sin (π s) / 2)`: the upper half of the last
closed curve, lowered by `1`. -/
def capArc (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 - oddStep (Real.cos (Real.pi * s)) / 2, 0, Real.sin (Real.pi * s) / 2]

/-- The cup `s ↦ (3/2 + oddStep (cos (π s)) / 2, 0, 1 - sin (π s) / 2)`: the lower half of the
last closed curve. -/
def cupArc (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + oddStep (Real.cos (Real.pi * s)) / 2, 0, 1 - Real.sin (Real.pi * s) / 2]

/-- The cap is the upper half `s ↦ stadiumCurve 1 (π * s)` of the last closed curve, lowered by `1`.
-/
theorem capArc_eq : capArc = fun s => stadiumCurve 1 (Real.pi * s) + !₂[0, 0, -1] := by
  funext s
  ext k
  fin_cases k <;> simp [capArc, stadiumCurve, blendStep_one]

/-- The cup is the lower half `s ↦ stadiumCurve 1 (π * s + π)` of the last closed curve. -/
theorem cupArc_eq : cupArc = fun s => stadiumCurve 1 (Real.pi * s + Real.pi) := by
  funext s
  ext k
  fin_cases k
  · simp only [cupArc, stadiumCurve, blendStep_one, Real.cos_add_pi, oddStep_neg, Fin.zero_eta,
      Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring
  · simp [cupArc, stadiumCurve]
  · simp only [cupArc, stadiumCurve, Real.sin_add_pi, Fin.reduceFinMk, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val]
    ring

/-- The cap starts at the point `(1, 0, 0)`. -/
theorem capArc_zero : capArc 0 = !₂[1, 0, 0] := by
  rw [capArc, mul_zero, Real.cos_zero, Real.sin_zero, oddStep_of_half_le (by norm_num)]
  norm_num

/-- The cap ends at the point `(2, 0, 0)`. -/
theorem capArc_one : capArc 1 = !₂[2, 0, 0] := by
  rw [capArc, mul_one, Real.cos_pi, Real.sin_pi, oddStep_of_le_neg_half (by norm_num)]
  norm_num

/-- The cup starts at the point `(2, 0, 1)`. -/
theorem cupArc_zero : cupArc 0 = !₂[2, 0, 1] := by
  rw [cupArc, mul_zero, Real.cos_zero, Real.sin_zero, oddStep_of_half_le (by norm_num)]
  norm_num

/-- The cup ends at the point `(1, 0, 1)`. -/
theorem cupArc_one : cupArc 1 = !₂[1, 0, 1] := by
  rw [cupArc, mul_one, Real.cos_pi, Real.sin_pi, oddStep_of_le_neg_half (by norm_num)]
  norm_num

/-- The cap is a smooth curve. -/
theorem contDiff_capArc : ContDiff ℝ ∞ capArc := by
  rw [capArc_eq]
  exact (contDiff_stadiumCurve contDiff_const (contDiff_const.mul contDiff_id)).add
    contDiff_const

/-- The cup is a smooth curve. -/
theorem contDiff_cupArc : ContDiff ℝ ∞ cupArc := by
  rw [cupArc_eq]
  exact contDiff_stadiumCurve contDiff_const ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The velocity of the cap at `s` is `π` times the velocity of the last closed curve at `π * s`. -/
theorem deriv_capArc (s : ℝ) :
    deriv capArc s = Real.pi • deriv (stadiumCurve 1) (Real.pi * s) := by
  rw [capArc_eq, deriv_add_const]
  exact deriv_comp_mul_left Real.pi (stadiumCurve 1) s

/-- The velocity of the cup at `s` is `π` times the velocity of the last closed curve at `π * s +
π`. -/
theorem deriv_cupArc (s : ℝ) :
    deriv cupArc s = Real.pi • deriv (stadiumCurve 1) (Real.pi * s + Real.pi) := by
  rw [cupArc_eq]
  refine (deriv_comp_mul_left Real.pi (fun t => stadiumCurve 1 (t + Real.pi)) s).trans ?_
  rw [deriv_comp_add_const]

/-- The velocity of the cap vanishes nowhere. -/
theorem deriv_capArc_ne_zero (s : ℝ) : deriv capArc s ≠ 0 := by
  rw [deriv_capArc]
  exact smul_ne_zero Real.pi_ne_zero (deriv_stadiumCurve_ne_zero ⟨zero_le_one, le_rfl⟩ _)

/-- The velocity of the cup vanishes nowhere. -/
theorem deriv_cupArc_ne_zero (s : ℝ) : deriv cupArc s ≠ 0 := by
  rw [deriv_cupArc]
  exact smul_ne_zero Real.pi_ne_zero (deriv_stadiumCurve_ne_zero ⟨zero_le_one, le_rfl⟩ _)

/-- The cap is vertical on the first and on the last third of its arc. -/
theorem deriv_capArc_near_ends {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (1 - 1 / 3) 1) :
    deriv capArc s 0 = 0 ∧ deriv capArc s 1 = 0 := by
  obtain ⟨h0, h1⟩ := deriv_stadiumCurve_one_apply (half_le_abs_cos_pi_mul hs)
  rw [deriv_capArc]
  exact ⟨by simp [h0], by simp [h1]⟩

/-- The cup is vertical on the first and on the last third of its arc. -/
theorem deriv_cupArc_near_ends {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (1 - 1 / 3) 1) :
    deriv cupArc s 0 = 0 ∧ deriv cupArc s 1 = 0 := by
  have h : 1 / 2 ≤ |Real.cos (Real.pi * s + Real.pi)| := by
    rw [Real.cos_add_pi, abs_neg]
    exact half_le_abs_cos_pi_mul hs
  obtain ⟨h0, h1⟩ := deriv_stadiumCurve_one_apply h
  rw [deriv_cupArc]
  exact ⟨by simp [h0], by simp [h1]⟩

/-- Two numbers `s` and `s'` of `[0, 1]` for which `π * s - π * s'` is an integer multiple of `2 *
π` are equal. -/
theorem eq_of_pi_mul_sub {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    {k : ℤ}
    (hk : Real.pi * s - Real.pi * s' = k * (2 * Real.pi)) : s = s' := by
  have e : s - s' = 2 * k := by
    have h : Real.pi * (s - s') = Real.pi * (2 * k) := by
      rw [mul_sub, hk]
      ring
    exact mul_left_cancel₀ Real.pi_pos.ne' h
  have h1 : (-1 : ℝ) < k := by linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h2 : (k : ℝ) < 1 := by linarith [hs.1, hs.2, hs'.1, hs'.2]
  have hk0 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at e
  linarith

/-- The cap does not meet itself. -/
theorem capArc_injOn {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : capArc s = capArc s') : s = s' := by
  simp only [capArc_eq] at h
  obtain ⟨k, hk⟩ := stadiumCurve_injective ⟨zero_le_one, le_rfl⟩ (add_right_cancel h)
  exact eq_of_pi_mul_sub hs hs' hk

/-- The cup does not meet itself. -/
theorem cupArc_injOn {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : cupArc s = cupArc s') : s = s' := by
  simp only [cupArc_eq] at h
  obtain ⟨k, hk⟩ := stadiumCurve_injective ⟨zero_le_one, le_rfl⟩ h
  exact eq_of_pi_mul_sub hs hs' (by linarith)

/-- For `s` in the open interval `(0, 1)` the point `capArc s` lies in the open box of width `3` and
height `1`. -/
theorem capArc_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : capArc s ∈ tangleBoxInterior 3 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_oddStep_le_one (Real.cos (Real.pi * s)))
  have h3 : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  have h4 := Real.sin_le_one (Real.pi * s)
  show 3 / 2 - oddStep (Real.cos (Real.pi * s)) / 2 ∈ Ioo (0 : ℝ) 3 ∧
    (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ Real.sin (Real.pi * s) / 2 ∈ Ioo (0 : ℝ) 1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩⟩

/-- For `s` in the open interval `(0, 1)` the point `cupArc s` lies in the open box of width `3` and
height `1`. -/
theorem cupArc_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : cupArc s ∈ tangleBoxInterior 3 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_oddStep_le_one (Real.cos (Real.pi * s)))
  have h3 : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  have h4 := Real.sin_le_one (Real.pi * s)
  show 3 / 2 + oddStep (Real.cos (Real.pi * s)) / 2 ∈ Ioo (0 : ℝ) 3 ∧
    (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ 1 - Real.sin (Real.pi * s) / 2 ∈ Ioo (0 : ℝ) 1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩⟩

/-- The cap: one arc from the bottom point `(1, 0, 0)` over the level `z = 1/2` to the bottom
point `(2, 0, 0)`, in the box of width `3` and height `1`. -/
def cap : Tangle TangleSkeleton.bottomArc where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  circ i := i.elim0
  arc _ := capArc
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_capArc
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ := deriv_capArc_ne_zero s
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have hj : j = j' :=
        Fin.ext ((Nat.lt_one_iff.1 j.isLt).trans (Nat.lt_one_iff.1 j'.isLt).symm)
      obtain rfl : s = s' := capArc_injOn hs hs' e
      rw [hj]
  topX k := k.elim0
  bottomX k := (k.val : ℝ) + 1
  topX_strictMono a := a.elim0
  bottomX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  topX_mem k := k.elim0
  bottomX_mem k := by
    have hk : (k.val : ℝ) + 1 ≤ 2 := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  arc_end j b := by
    cases b
    · refine capArc_zero.trans ?_
      change (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[((0 : Fin 2).val : ℝ) + 1, 0, 0]
      norm_num
    · refine capArc_one.trans ?_
      change (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[((1 : Fin 2).val : ℝ) + 1, 0, 0]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ _ hs := capArc_mem hs

/-- The cup: one arc from the top point `(2, 0, 1)` under the level `z = 1/2` to the top point
`(1, 0, 1)`, in the box of width `3` and height `1`. -/
def cup : Tangle TangleSkeleton.topArc where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  circ i := i.elim0
  arc _ := cupArc
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_cupArc
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ := deriv_cupArc_ne_zero s
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have hj : j = j' :=
        Fin.ext ((Nat.lt_one_iff.1 j.isLt).trans (Nat.lt_one_iff.1 j'.isLt).symm)
      obtain rfl : s = s' := cupArc_injOn hs hs' e
      rw [hj]
  topX k := (k.val : ℝ) + 1
  bottomX k := k.elim0
  topX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  bottomX_strictMono a := a.elim0
  topX_mem k := by
    have hk : (k.val : ℝ) + 1 ≤ 2 := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  bottomX_mem k := k.elim0
  arc_end j b := by
    cases b
    · refine cupArc_zero.trans ?_
      change (!₂[2, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[((1 : Fin 2).val : ℝ) + 1, 0, 1]
      norm_num
    · refine cupArc_one.trans ?_
      change (!₂[1, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[((0 : Fin 2).val : ℝ) + 1, 0, 1]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ _ hs := cupArc_mem hs

/-- The oriented image of the cap: the points of its arc with their unit tangents. -/
theorem orientedImage_cap : cap.orientedImage = unitTangent capArc '' Icc 0 1 := by
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hq
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      exact hj
  · intro hq
    exact Or.inr (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, hq⟩)

/-- The oriented image of the cup: the points of its arc with their unit tangents. -/
theorem orientedImage_cup : cup.orientedImage = unitTangent cupArc '' Icc 0 1 := by
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hq
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      exact hj
  · intro hq
    exact Or.inr (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, hq⟩)

/-- The cap stacked on the cup is the last closed curve: the cup is its lower half and the cap,
raised by the height `1` of the cup, its upper half. -/
theorem cap_isStack : cap.IsStack cup (stadium 1) := by
  refine ⟨rfl, rfl, by show (2 : ℝ) = 1 + 1; norm_num, ?_⟩
  have hpi := Real.pi_pos
  have hγ : range (unitTangent (stadiumCurve 1)) =
      unitTangent (stadiumCurve 1) '' Icc 0 Real.pi ∪
        unitTangent (stadiumCurve 1) '' Icc Real.pi (2 * Real.pi) := by
    rw [← image_union, Icc_union_Icc_eq_Icc hpi.le (by linarith),
      ← (periodic_unitTangent_stadiumCurve 1).image_Icc (by positivity) 0, zero_add]
  have h1 : Icc (0 : ℝ) Real.pi = (Real.pi * ·) '' Icc 0 1 := by
    rw [image_mul_left_Icc' hpi, mul_zero, mul_one]
  have h2 : Icc Real.pi (2 * Real.pi) = (fun s => Real.pi * s + Real.pi) '' Icc 0 1 := by
    rw [image_affine_Icc' hpi, mul_zero, zero_add, mul_one, two_mul]
  rw [orientedImage_stadium, smoothTransition.one, hγ, orientedImage_cap, orientedImage_cup,
    image_image, h1, h2, image_image, image_image]
  congr 1
  · refine image_congr fun s _ => ?_
    show unitTangent (stadiumCurve 1) (Real.pi * s) =
      ((unitTangent capArc s).1 + !₂[0, 0, (1 : ℝ)], (unitTangent capArc s).2)
    rw [capArc_eq, unitTangent_add_const, unitTangent_comp_const_mul _ hpi]
    refine Prod.ext ?_ rfl
    show _ = _ + (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 0, 1]
    rw [add_assoc, show (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 0, 1] = 0 by
      ext k; fin_cases k <;> simp, add_zero]
  · refine image_congr fun s _ => ?_
    rw [cupArc_eq]
    exact ((unitTangent_comp_const_mul (fun t => stadiumCurve 1 (t + Real.pi)) hpi s).trans
      (unitTangent_comp_add_const _ _ _)).symm

end Tangle
