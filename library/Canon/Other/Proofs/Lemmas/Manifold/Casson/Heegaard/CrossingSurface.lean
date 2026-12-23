import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.CrossingTube
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PantsMap
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Thickening
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The surface of genus one of a crossing circle

At a crossing of a component with itself the crossing circle bounds a surface of genus one off the
link: the disc less two small discs about the strands, with a thin tube along the arc of the
component between them. In angle coordinates of the torus the first circle runs along the arc and
the second around the tube.

## Main results

* `Canon.CassonHeegaard.IsCrossingPosition.exists_thickSurface`
-/

noncomputable section

open Set Filter Function Topology Real
open Canon.GaussIntegral Canon.CrossingModel
open scoped ContDiff

namespace Canon.CassonHeegaard

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The course along the arc: still over the first `12 / 5` of the circle and the last. -/
private def arcCourse (x : ℝ) : ℝ := smoothTransition ((x - 12 / 5) / (2 * π - 24 / 5))

private theorem course_width_pos : (0 : ℝ) < 2 * π - 24 / 5 := by linarith [pi_gt_three]

private theorem arcCourse_eq_zero {x : ℝ} (hx : x ≤ 12 / 5) : arcCourse x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    course_width_pos.le)

private theorem arcCourse_eq_one {x : ℝ} (hx : 2 * π - 12 / 5 ≤ x) : arcCourse x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div course_width_pos).2 (by linarith))

private theorem arcCourse_mem {x : ℝ} (h0 : 12 / 5 < x) (h1 : x < 2 * π - 12 / 5) :
    (x - 12 / 5) / (2 * π - 24 / 5) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) course_width_pos, (div_lt_one course_width_pos).2 (by linarith)⟩

private theorem contDiff_arcCourse : ContDiff ℝ ∞ arcCourse :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The parameter of the arc over a point of the first circle. -/
private def arcTime (t₀ u : ℝ) (x : ℝ) : ℝ := t₀ + (u - t₀) * arcCourse x

private theorem contDiff_arcTime (t₀ u : ℝ) : ContDiff ℝ ∞ (arcTime t₀ u) :=
  contDiff_const.add (contDiff_const.mul contDiff_arcCourse)

private theorem arcTime_mem {t₀ u : ℝ} (h : t₀ < u) (x : ℝ) : arcTime t₀ u x ∈ Icc t₀ u := by
  have h0 : 0 ≤ arcCourse x := smoothTransition.nonneg _
  have h1 : arcCourse x ≤ 1 := smoothTransition.le_one _
  constructor <;> simp only [arcTime] <;> nlinarith

private theorem arcTime_mem_Ioo {t₀ u x : ℝ} (h : t₀ < u) (h0 : 12 / 5 < x)
    (h1 : x < 2 * π - 12 / 5) : arcTime t₀ u x ∈ Ioo t₀ u := by
  have a : 0 < arcCourse x := smoothTransition.pos_of_pos (arcCourse_mem h0 h1).1
  have b : arcCourse x < 1 := smoothTransition.lt_one_of_lt_one (arcCourse_mem h0 h1).2
  constructor <;> simp only [arcTime] <;> nlinarith

private theorem deriv_arcTime_pos {t₀ u x : ℝ} (h : t₀ < u) (h0 : 12 / 5 < x)
    (h1 : x < 2 * π - 12 / 5) : 0 < deriv (arcTime t₀ u) x := by
  have hp := deriv_smoothTransition_pos (arcCourse_mem h0 h1).1 (arcCourse_mem h0 h1).2
  have hd : HasDerivAt arcCourse (deriv smoothTransition ((x - 12 / 5) / (2 * π - 24 / 5)) *
      (1 / (2 * π - 24 / 5))) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const _).div_const _)
  rw [show arcTime t₀ u = fun y => t₀ + (u - t₀) * arcCourse y from rfl,
    ((hd.const_mul (u - t₀)).const_add t₀).deriv]
  exact mul_pos (sub_pos.2 h) (mul_pos hp (one_div_pos.2 course_width_pos))

/-- The weight of the end of the arc at `t₀` of a crossing of width `c`. -/
private def endWeight (t₀ c t : ℝ) : ℝ := smoothTransition (2 - 64 * (t - t₀) / c)

private theorem contDiff_endWeight (t₀ c : ℝ) : ContDiff ℝ ∞ (endWeight t₀ c) :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _))

/-- The weight of the other end. -/
private def farWeight (u c t : ℝ) : ℝ := smoothTransition (2 - 64 * (u - t) / c)

private theorem contDiff_farWeight (u c : ℝ) : ContDiff ℝ ∞ (farWeight u c) :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _))

/-- Minus the logarithm of the thickness of the tube: linear near either end. -/
private def logWidth (k t₀ u c x : ℝ) : ℝ :=
  endWeight t₀ c (arcTime t₀ u x) * (k * x) + farWeight u c (arcTime t₀ u x) * (k * (2 * π - x)) +
    (1 - endWeight t₀ c (arcTime t₀ u x) - farWeight u c (arcTime t₀ u x)) * (2 * k)

/-- One at either end and zero in the middle. -/
private def endShift (t₀ u c x : ℝ) : ℝ :=
  endWeight t₀ c (arcTime t₀ u x) + farWeight u c (arcTime t₀ u x)

/-- The place in the normal plane of the arc. -/
private def tubeCoord (k t₀ u c : ℝ) (a : ℝ × ℝ) : ℂ :=
  (Complex.exp (logWidth k t₀ u c a.1 + a.2 * Complex.I) - endShift t₀ u c a.1)⁻¹

private theorem endShift_mem {t₀ u c : ℝ} (hc : 0 < c) (hu : t₀ + c / 4 < u) (x : ℝ) :
    endShift t₀ u c x ∈ Icc (0 : ℝ) 1 := by
  simp only [endShift, endWeight, farWeight]
  refine ⟨add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
  rcases le_or_gt (2 - 64 * (arcTime t₀ u x - t₀) / c) 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h, zero_add]
    exact smoothTransition.le_one _
  · rw [smoothTransition.zero_of_nonpos (x := 2 - 64 * (u - arcTime t₀ u x) / c), add_zero]
    · exact smoothTransition.le_one _
    · rw [sub_pos, div_lt_iff₀ hc] at h
      rw [sub_nonpos, le_div_iff₀ hc]
      linarith

private theorem le_logWidth {k t₀ u c x : ℝ} (hc : 0 < c) (hu : t₀ + c / 4 < u) (hk : 0 ≤ k)
    (hx : 2 ≤ x) (hx' : x ≤ 2 * π - 2) : 2 * k ≤ logWidth k t₀ u c x := by
  obtain ⟨h0, h1⟩ := endShift_mem hc hu x
  have a : 0 ≤ endWeight t₀ c (arcTime t₀ u x) := smoothTransition.nonneg _
  have b : 0 ≤ farWeight u c (arcTime t₀ u x) := smoothTransition.nonneg _
  simp only [logWidth, endShift] at *
  nlinarith [mul_nonneg a (mul_nonneg hk (sub_nonneg.2 hx)),
    mul_nonneg b (mul_nonneg hk (sub_nonneg.2 hx'))]

private theorem tubeCoord_bound {k t₀ u c : ℝ} (hc : 0 < c) (hu : t₀ + c / 4 < u) (hk : 0 < k)
    {a : ℝ × ℝ} (hx : 2 ≤ a.1) (hx' : a.1 ≤ 2 * π - 2) :
    Complex.exp (logWidth k t₀ u c a.1 + a.2 * Complex.I) - endShift t₀ u c a.1 ≠ 0 ∧
      ‖tubeCoord k t₀ u c a‖ < 1 / k := by
  obtain ⟨h0, h1⟩ := endShift_mem hc hu a.1
  have hl := le_logWidth hc hu hk.le hx hx'
  have hn : 2 * k ≤ ‖Complex.exp (logWidth k t₀ u c a.1 + a.2 * Complex.I) -
      endShift t₀ u c a.1‖ := by
    have h2 := Real.add_one_le_exp (logWidth k t₀ u c a.1)
    refine le_trans ?_ (norm_sub_norm_le _ _)
    simp [Complex.norm_exp, abs_of_nonneg h0]
    linarith
  refine ⟨fun e => by rw [e, norm_zero] at hn; linarith, ?_⟩
  rw [tubeCoord, norm_inv, one_div]
  exact inv_strictAnti₀ hk (by linarith)

private theorem arcTime_of_le {t₀ u x : ℝ} (hx : x ≤ 12 / 5) : arcTime t₀ u x = t₀ := by
  simp [arcTime, arcCourse_eq_zero hx]

private theorem arcTime_of_ge {t₀ u x : ℝ} (hx : 2 * π - 12 / 5 ≤ x) : arcTime t₀ u x = u := by
  simp [arcTime, arcCourse_eq_one hx]

private theorem weights_start {t₀ u c : ℝ} (hc : 0 < c) (hu : t₀ + c / 4 < u) :
    endWeight t₀ c t₀ = 1 ∧ farWeight u c t₀ = 0 := by
  refine ⟨smoothTransition.one_of_one_le (by simp), smoothTransition.zero_of_nonpos ?_⟩
  rw [sub_nonpos, le_div_iff₀ hc]; linarith

private theorem weights_end {t₀ u c : ℝ} (hc : 0 < c) (hu : t₀ + c / 4 < u) :
    endWeight t₀ c u = 0 ∧ farWeight u c u = 1 := by
  refine ⟨smoothTransition.zero_of_nonpos ?_, smoothTransition.one_of_one_le (by simp)⟩
  rw [sub_nonpos, le_div_iff₀ hc]; linarith

private theorem horizontalPoint_eq (m : ℤ) (P : ℂ) :
    point m P 0 = P.re • (!₂[1, 0, 0] : E) + P.im • point m Complex.I 0 := by
  ext j; fin_cases j <;> simp [point]; ring

private theorem eq_of_horizontalPoint_eq {m : ℤ} (hm : m = 1 ∨ m = -1) {P Q : ℂ}
    (h : point m P 0 = point m Q 0) : P = Q := by
  have e0 := congrArg (fun p : E => p 0) h
  have e1 := congrArg (fun p : E => p 1) h
  rcases hm with rfl | rfl <;> simp [point] at e0 e1 <;> exact Complex.ext e0 e1

/-- Angle coordinates of a point of the torus in the two charts of the surface. -/
private theorem exists_rep (q : Circle × Circle) : ∃ x y, expPair (x, y) = q ∧
    (|x| ≤ 12 / 5 ∨ 12 / 5 < x ∧ x < 2 * π - 12 / 5) := by
  have hπ := pi_gt_three
  set x := (q.1 : ℂ).arg
  have hq : expPair (x, (q.2 : ℂ).arg) = q :=
    Prod.ext (Circle.exp_arg q.1) (Circle.exp_arg q.2)
  rcases le_or_gt |x| (12 / 5) with hx | hx
  · exact ⟨_, _, hq, .inl hx⟩
  rcases lt_abs.1 hx with hx | hx
  · exact ⟨_, _, hq, .inr ⟨hx, by linarith [Complex.arg_le_pi (q.1 : ℂ)]⟩⟩
  · exact ⟨x + 2 * π, (q.2 : ℂ).arg, by simpa [expPair] using hq,
      .inr ⟨by linarith [Complex.neg_pi_lt_arg (q.1 : ℂ)], by linarith⟩⟩

variable {m : ℤ} {L : Link} {i : Fin L.numComponents} {t₀ u₀ c : ℝ}

namespace IsCrossingPosition

variable (h : IsCrossingPosition m L i t₀ u₀ c)
include h

/-- The crossing circle of a self-crossing bounds a thickened surface of genus one off the link. -/
theorem exists_thickSurface : ∃ e,
    IsThickSurface (standardOrientation 3) (range HopfPair.horizontalCircle) e ∧
      ∀ p ∈ thickDomain, e p ∉ L.image := by
  have hπ := pi_gt_three
  obtain ⟨η, hη, hmargin⟩ := h.exists_margin
  obtain ⟨X, Y, ρ, hρ, hX, hY, hXY₀, hXY₁, hinjT, hT⟩ := h.exists_arcTube hmargin
  obtain ⟨hu, -⟩ := h.secondTime_bounds
  have hc := h.pos
  set u := secondTime t₀ u₀ with hudef
  have htu : t₀ < u := by linarith
  set C := L.curve i
  have hC : ContDiff ℝ ∞ C := L.smooth i
  set k := max 4 (1 / ρ)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk : 0 < k := by linarith
  have hkρ : 1 / k ≤ ρ := (one_div_le hρ hk).1 (le_max_right _ _)
  obtain ⟨G, hGs, hGd, hGp, hGi, hGf, hGb, hGc⟩ := exists_pantsMap (η := η) hη hk4
  -- the two charts
  set τ := arcTime t₀ u with hτdef
  set D := tubeCoord k t₀ u c with hDdef
  set flat : ℝ × ℝ → E := fun a => point m (G a) 0 with hflat
  set H : ℝ × ℝ → E := fun a => arcPoint C X Y (τ a.1, D a) with hH
  set F : Circle × Circle → E := fun q =>
    if |(q.1 : ℂ).arg| < 47 / 20 then flat ((q.1 : ℂ).arg, (q.2 : ℂ).arg)
    else H (if (q.1 : ℂ).arg < 0 then (q.1 : ℂ).arg + 2 * π else (q.1 : ℂ).arg, (q.2 : ℂ).arg)
    with hF
  have hCt : C t₀ = point m (-(1 / 2)) 0 := by
    show L.curve i t₀ = _
    rw [h.first_apply (by simp; positivity)]
    simp [show straight 0 = 1 from Complex.ext rfl (zero_div 2)]
  have hCu : C u = point m (1 / 2) 0 := by
    show L.curve i u = _
    rw [h.second_apply (by simp [hudef]; positivity)]
    simp [← hudef, show straight 0 = 1 from Complex.ext rfl (zero_div 2)]
  have hover : ∀ x y : ℝ, 9 / 4 ≤ x → x ≤ 12 / 5 → H (x, y) = flat (x, y) := fun x y h0 h1 => by
    obtain ⟨w0, w1⟩ := weights_start hc hu
    simp only [hH, hflat, hτdef, hDdef, tubeCoord, logWidth, endShift, arcTime_of_le h1, w0, w1,
      arcPoint]
    rw [hGf (x, y) (le_abs.2 (.inl h0)) (abs_lt.2 ⟨by linarith, by linarith⟩),
      (hXY₀ t₀ (by linarith)).1, (hXY₀ t₀ (by linarith)).2, hCt]
    simp only [pants, sub_self, zero_mul, add_zero, one_div, one_mul, Complex.ofReal_mul,
      Complex.ofReal_one]
    ext j; fin_cases j <;> simp [point]; ring
  have hover' : ∀ x y : ℝ, 2 * π - 12 / 5 ≤ x → x ≤ 2 * π - 9 / 4 →
      H (x, y) = flat (x - 2 * π, y) := fun x y h0 h1 => by
    obtain ⟨w0, w1⟩ := weights_end hc hu
    simp only [hH, hflat, hτdef, hDdef, tubeCoord, logWidth, endShift, arcTime_of_ge h0, w0, w1,
      arcPoint]
    rw [hGf (x - 2 * π, y) (le_abs.2 (.inr (by linarith))) (abs_lt.2 ⟨by linarith, by linarith⟩),
      (hXY₁ u (by linarith)).1, (hXY₁ u (by linarith)).2, hCu]
    simp only [pants, sub_self, zero_mul, zero_add, sub_zero, add_zero, one_mul,
      Complex.ofReal_one]
    set W := Complex.exp (k * ((x - 2 * π : ℝ) : ℂ) + y * Complex.I) with hW
    have hW1 : W ≠ 1 := fun e => by
      have := congrArg (‖·‖) e
      simp [hW, Complex.norm_exp] at this
      rcases this with h' | h' <;> linarith
    have hW0 : W ≠ 0 := Complex.exp_ne_zero _
    have hconj : (starRingEnd ℂ) (Complex.exp ((k * (2 * π - x) : ℝ) + y * Complex.I)) = W⁻¹ := by
      rw [← Complex.exp_conj, hW, ← Complex.exp_neg]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    have key : -(1 / 2) - 1 / (W - 1) = 1 / 2 + (starRingEnd ℂ)
        (Complex.exp ((k * (2 * π - x) : ℝ) + y * Complex.I) - 1)⁻¹ := by
      rw [map_inv₀, map_sub, hconj, map_one]
      have : W - 1 ≠ 0 := sub_ne_zero.2 hW1
      have : (1 : ℂ) - W ≠ 0 := sub_ne_zero.2 hW1.symm
      field_simp
      ring
    rw [key]
    generalize (Complex.exp (((k * (2 * π - x) : ℝ) : ℂ) + y * Complex.I) - 1)⁻¹ = D₀
    ext j; fin_cases j <;> simp [point]; ring
  have hGint : ∀ x y (n : ℤ), G (x, y + n * (2 * π)) = G (x, y) := fun x y n =>
    (show Periodic (fun y => G (x, y)) (2 * π) from fun y => hGp x y).int_mul n y
  have hA : ∀ x y : ℝ, |x| ≤ 12 / 5 → F (expPair (x, y)) = flat (x, y) := by
    intro x y hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y))
    have e2 : ∀ x', flat (x', (Circle.exp y : ℂ).arg) = flat (x', y) := fun x' => by
      simp only [hflat, hn, hGint]
    simp only [hF, expPair, Circle.arg_exp (by linarith : -π < x) (by linarith)]
    split_ifs with h1 h2
    · exact e2 x
    · rw [hover' (x + 2 * π) _ (by linarith) (by
        rw [abs_of_neg h2] at h1; linarith [not_lt.1 h1]), add_sub_cancel_right]
      exact e2 x
    · rw [hover x _ (by rw [abs_of_nonneg (not_lt.1 h2)] at h1; linarith [not_lt.1 h1]) hx2]
      exact e2 x
  have hDp : ∀ x y (n : ℤ), D (x, y + n * (2 * π)) = D (x, y) := fun x y n => by
    simp only [hDdef, tubeCoord]
    rw [show ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I = y * Complex.I + n * (2 * π * Complex.I) by
      push_cast; ring, ← add_assoc, Complex.exp_add _ ((n : ℂ) * (2 * π * Complex.I)),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hB : ∀ x y : ℝ, 23 / 10 < x → x < 2 * π - 23 / 10 → F (expPair (x, y)) = H (x, y) := by
    intro x y h0 h1
    rcases le_or_gt x (12 / 5) with hx | hx
    · rw [hA x y (abs_le.2 ⟨by linarith, hx⟩), hover x y (by linarith) hx]
    rcases le_or_gt (2 * π - 12 / 5) x with hx' | hx'
    · rw [hover' x y hx' (by linarith), ← hA (x - 2 * π) y (abs_le.2 ⟨by linarith, by linarith⟩)]
      simp [expPair, Circle.exp_sub, Circle.exp_two_pi]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y))
    have e2 : ∀ x', H (x', (Circle.exp y : ℂ).arg) = H (x', y) := fun x' => by
      simp only [hH, hn, hDp]
    rcases le_or_gt x π with hp | hp
    · simp only [hF, expPair, Circle.arg_exp (by linarith : -π < x) hp]
      rw [if_neg (not_lt.2 (le_abs.2 (.inl (by linarith)))), if_neg (by linarith)]
      exact e2 x
    · have e : Circle.exp x = Circle.exp (x - 2 * π) := by
        simp [Circle.exp_sub, Circle.exp_two_pi]
      simp only [hF, expPair, e, Circle.arg_exp (by linarith : -π < x - 2 * π) (by linarith)]
      rw [if_neg (not_lt.2 (le_abs.2 (.inr (by linarith)))), if_pos (by linarith), sub_add_cancel]
      exact e2 x
  set U : Set (Circle × Circle) := (expPair '' {a | a.1 ^ 2 + a.2 ^ 2 ≤ 1 / 4})ᶜ
  have hU : IsOpen U := by
    refine (IsCompact.image ?_ continuous_expPair).isClosed.isOpen_compl
    refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun a (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1 / 4) => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one a.1).1 (by nlinarith [sq_nonneg a.2]))
    obtain ⟨b1, b2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one a.2).1 (by nlinarith [sq_nonneg a.1]))
    exact ⟨⟨a1, b1⟩, a2, b2⟩
  have hdom : ∀ a : ℝ × ℝ, |a.1| < 3 → expPair a ∈ U → a ∈ pantsDomain := fun a ha haU => by
    refine ⟨ha, fun n => not_le.1 fun hle => haU ⟨(a.1, a.2 + 2 * π * n), hle, ?_⟩⟩
    exact Prod.ext rfl (Circle.exp_eq_exp.2 ⟨n, by ring⟩)
  -- smoothness, and injectivity of the derivative, in the charts
  have hloc : ∀ a, expPair a ∈ U →
      ContDiffAt ℝ ∞ (F ∘ expPair) a ∧ Injective (fderiv ℝ (F ∘ expPair) a) := by
    intro a₀ ha₀
    obtain ⟨x, y, hxy, hcase⟩ := exists_rep (expPair a₀)
    obtain ⟨a, hxy, hcase⟩ : ∃ a : ℝ × ℝ, expPair a = expPair a₀ ∧
        (|a.1| < 12 / 5 ∨ 23 / 10 < a.1 ∧ a.1 < 2 * π - 23 / 10) := by
      rcases hcase with hx | hx
      · rcases hx.lt_or_eq with hx | hx
        · exact ⟨_, hxy, .inl hx⟩
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 12 / 5)).1 hx with hx | hx
        · exact ⟨_, hxy, .inr ⟨by show _ < x; linarith, by show x < _; linarith⟩⟩
        · exact ⟨(x + 2 * π, y), by rw [← hxy]; simp [expPair],
            .inr ⟨by show _ < x + 2 * π; linarith, by show x + 2 * π < _; linarith⟩⟩
      · exact ⟨_, hxy, .inr ⟨by show _ < x; linarith [hx.1], by show x < _; linarith [hx.2]⟩⟩
    suffices hS : ContDiffAt ℝ ∞ (F ∘ expPair) a ∧ Injective (fderiv ℝ (F ∘ expPair) a) by
      have hd : expPair (a - a₀) = expPair 0 := by
        simp only [expPair, Prod.mk.injEq] at hxy ⊢
        simp [Circle.exp_sub, hxy.1, hxy.2]
      have hFd : (fun b => (F ∘ expPair) (b + (a - a₀))) = F ∘ expPair := funext fun b => by
        simp [expPair_add hd]
      constructor
      · rw [← hFd]
        refine ContDiffAt.comp a₀ (g := F ∘ expPair) ?_ (contDiffAt_id.add contDiffAt_const)
        simpa using hS.1
      · rw [← hFd, fderiv_comp_add_right, add_sub_cancel]
        exact hS.2
    have haU : expPair a ∈ U := hxy ▸ ha₀
    rcases hcase with hx | ⟨hx0, hx1⟩
    · have hev : F ∘ expPair =ᶠ[𝓝 a] flat := by
        filter_upwards [(isOpen_lt (f := fun b : ℝ × ℝ => |b.1|) (g := fun _ => 12 / 5)
          (by fun_prop) continuous_const).mem_nhds hx] with b hb
        exact hA b.1 b.2 (le_of_lt hb)
      have ha : a ∈ pantsDomain := hdom a (by linarith) haU
      have hnh : pantsDomain ∈ 𝓝 a := mem_of_superset
        ((((isOpen_lt (f := fun b : ℝ × ℝ => |b.1|) (g := fun _ => 3) (by fun_prop)
          continuous_const).inter (hU.preimage continuous_expPair))).mem_nhds
            ⟨show |a.1| < 3 by linarith, haU⟩) fun b hb => hdom b hb.1 hb.2
      have hG := hGs.contDiffAt hnh
      set e₁ : E := !₂[1, 0, 0]
      have hflat' : flat = fun b => (G b).re • e₁ + (G b).im • point m Complex.I 0 :=
        funext fun b => horizontalPoint_eq m (G b)
      have hsm : ContDiffAt ℝ ∞ flat a := by
        rw [hflat']
        exact ((Complex.reCLM.contDiff.contDiffAt.comp a hG).smul contDiffAt_const).add
          ((Complex.imCLM.contDiff.contDiffAt.comp a hG).smul contDiffAt_const)
      refine ⟨hsm.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hl : HasDerivAt (fun r : ℝ => a + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
      have e1 := (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
        (by simp)
      rw [hv] at e1
      have e2 := (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
        (by simp)
      have e3 : HasDerivAt (fun r : ℝ => flat (a + r • v))
          ((fderiv ℝ G a v).re • e₁ + (fderiv ℝ G a v).im • point m Complex.I 0) 0 := by
        rw [hflat']
        exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e2).smul_const e₁).add
          ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e2).smul_const _)
      have e := e1.unique e3
      rw [← horizontalPoint_eq] at e
      have h0 : point m (0 : ℂ) 0 = 0 := by ext j; fin_cases j <;> simp [point]
      refine hGd a ha ((eq_of_horizontalPoint_eq h.sign (h0.trans e)).symm.trans ?_)
      exact (map_zero _).symm
    · have hev : F ∘ expPair =ᶠ[𝓝 a] H := by
        filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioo).mem_nhds
          (show a.1 ∈ Ioo (23 / 10) (2 * π - 23 / 10) from ⟨hx0, hx1⟩)] with b hb
        exact hB b.1 b.2 hb.1 hb.2
      obtain ⟨hne, hsmall⟩ := tubeCoord_bound (k := k) (a := a) hc hu hk (by linarith)
        (by linarith)
      have hw₀ : ContDiff ℝ ∞ fun x => endWeight t₀ c (τ x) :=
        (contDiff_endWeight t₀ c).comp (contDiff_arcTime t₀ u)
      have hw₁ : ContDiff ℝ ∞ fun x => farWeight u c (τ x) :=
        (contDiff_farWeight u c).comp (contDiff_arcTime t₀ u)
      have hμ : ContDiff ℝ ∞ (logWidth k t₀ u c) :=
        ((hw₀.mul (contDiff_const.mul contDiff_id)).add
          (hw₁.mul (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
          (((contDiff_const.sub hw₀).sub hw₁).mul contDiff_const)
      have hlam : ContDiff ℝ ∞ (endShift t₀ u c) := hw₀.add hw₁
      have hden : ContDiff ℝ ∞ fun b : ℝ × ℝ => Complex.exp (logWidth k t₀ u c b.1 +
          b.2 * Complex.I) - endShift t₀ u c b.1 :=
        (((Complex.ofRealCLM.contDiff.comp (hμ.comp contDiff_fst)).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).cexp).sub
          (Complex.ofRealCLM.contDiff.comp (hlam.comp contDiff_fst))
      have hDs : ContDiffAt ℝ ∞ D a := hden.contDiffAt.inv hne
      have hsm : ContDiffAt ℝ ∞ H a :=
        (contDiff_arcPoint hC hX hY).contDiffAt.comp a
          (((contDiff_arcTime t₀ u).comp contDiff_fst).contDiffAt.prodMk hDs)
      refine ⟨hsm.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨x, y⟩ := a
      obtain ⟨p, q⟩ := v
      have hl0 : HasDerivAt (fun r : ℝ => x + r * p) p 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).const_add x
      have hl1 : HasDerivAt (fun r : ℝ => y + r * q) q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add y
      have e1 := (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hl0.prodMk hl1) (by simp)
      rw [hv] at e1
      have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
          HasDerivAt (fun r : ℝ => f (x + r * p)) (deriv f x * p) 0 := fun hf =>
        ((hf.differentiable (by simp)) x).hasDerivAt.comp_of_eq (0 : ℝ) hl0 (by simp)
      have hnum := (((hd hμ).ofReal_comp.add (hl1.ofReal_comp.mul_const Complex.I)).cexp.sub
        (hd hlam).ofReal_comp)
      have hw := hnum.inv (by simpa using hne)
      have e2 := hasDerivAt_arcPoint_comp hC hX hY (hd (contDiff_arcTime t₀ u)) hw
      have e := e1.unique e2
      have hpos := (hT (τ x) (arcTime_mem htu x) (D (x, y))
        (by simpa using hsmall.trans_le hkρ)).1
      simp at e
      rw [sub_sub] at e
      obtain ⟨hp, hre, him⟩ := eq_zero_of_triple_ne_zero hpos (a := deriv τ x * p) (b := -_)
        (c := -_) (Eq.trans (by simp only [hτdef, hDdef, tubeCoord]; module) e.symm)
      have hz := Complex.ext (w := 0) (neg_eq_zero.1 hre) (neg_eq_zero.1 him)
      simp [hne] at hz
      rcases mul_eq_zero.1 hp with hτ' | rfl
      · have hend : τ x = t₀ ∨ τ x = u := by
          by_contra hmid
          push Not at hmid
          refine (deriv_arcTime_pos htu (x := x) ?_ ?_).ne' hτ' <;> by_contra hh
          · exact hmid.1 (arcTime_of_le (not_lt.1 hh))
          · exact hmid.2 (arcTime_of_ge (not_lt.1 hh))
        have hW : ∀ {w : ℝ → ℝ}, ContDiff ℝ ∞ w →
            HasDerivAt (fun x => w (τ x)) 0 x := fun hw => by
          have := ((hw.differentiable (by simp)) (τ x)).hasDerivAt.comp x
            (((contDiff_arcTime t₀ u).differentiable (by simp)) x).hasDerivAt
          rw [hτ', mul_zero] at this
          exact this
        have hw0 := hW (contDiff_endWeight t₀ c)
        have hw1 := hW (contDiff_farWeight u c)
        have hμ' : deriv (logWidth k t₀ u c) x =
            endWeight t₀ c (τ x) * k - farWeight u c (τ x) * k := by
          refine (((hw0.mul ((hasDerivAt_id x).const_mul k)).add (hw1.mul
            (((hasDerivAt_id x).const_sub (2 * π)).const_mul k))).add
            (((hw0.const_sub 1).sub hw1).mul_const (2 * k))).deriv.trans ?_
          simp
          ring
        have hlam' : deriv (endShift t₀ u c) x = 0 := (hw0.add hw1).deriv.trans (by simp)
        rw [hμ', hlam'] at hz
        simp at hz
        have e0 := congrArg Complex.re hz
        have e3 := congrArg Complex.im hz
        simp at e0 e3
        subst e3
        rcases hend with he | he
        · rw [he, (weights_start hc hu).1, (weights_start hc hu).2] at e0
          simp [hk.ne'] at e0
          simp [e0]
        · rw [he, (weights_end hc hu).1, (weights_end hc hu).2] at e0
          simp [hk.ne'] at e0
          simp [e0]
      · simp at hz
        simp [hz]
  -- the image lies near the disc or in the tube
  have hparts : ∀ q ∈ U, (∃ a, a ∈ pantsDomain ∧ expPair a = q ∧ F q = flat a) ∨
      ∃ x y, expPair (x, y) = q ∧ 12 / 5 < x ∧ x < 2 * π - 12 / 5 ∧ F q = H (x, y) := fun q hq => by
    obtain ⟨x, y, rfl, hx | hx⟩ := exists_rep q
    · exact .inl ⟨_, hdom (x, y) (show |x| < 3 by linarith) hq, rfl, hA x y hx⟩
    · exact .inr ⟨x, y, rfl, hx.1, hx.2, hB x y (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hflatmem : ∀ a ∈ pantsDomain, flat a 2 = 0 ∧
      flat a 0 ^ 2 + flat a 1 ^ 2 < (1 + η) ^ 2 := fun a ha => by
    refine ⟨point_apply_two _ _ _, ?_⟩
    simp only [hflat, radius_point h.sign]
    exact pow_lt_pow_left₀ (hGb a ha).1 (norm_nonneg _) two_ne_zero
  have hball : ∀ x y : ℝ, 12 / 5 < x → x < 2 * π - 12 / 5 →
      D (x, y) ∈ Metric.ball (0 : ℂ) ρ ∧ D (x, y) ≠ 0 := fun x y h0 h1 => by
    obtain ⟨hne, hsmall⟩ := tubeCoord_bound (k := k) (a := (x, y)) hc hu hk
      (show 2 ≤ x by linarith) (show x ≤ 2 * π - 2 by linarith)
    exact ⟨by simpa using hsmall.trans_le hkρ, inv_ne_zero hne⟩
  have hinj : InjOn F U := by
    have hsep : ∀ x y, 12 / 5 < x → x < 2 * π - 12 / 5 → ∀ a ∈ pantsDomain,
        H (x, y) ≠ flat a := fun x y h0 h1 a ha e => by
      have hI := arcTime_mem_Ioo htu h0 h1
      have := (hT _ ⟨hI.1.le, hI.2.le⟩ _ (hball x y h0 h1).1).2.2 hI.1 hI.2
        (show H (x, y) 2 = 0 by rw [e]; exact (hflatmem a ha).1)
      have h2 := (hflatmem a ha).2
      rw [← e] at h2
      exact lt_asymm this h2
    intro q hq q' hq' e
    rcases hparts q hq with ⟨a, ha, rfl, ea⟩ | ⟨x, y, rfl, hx0, hx1, ea⟩ <;>
      rcases hparts q' hq' with ⟨b, hb, rfl, eb⟩ | ⟨x', y', rfl, hx0', hx1', eb⟩ <;>
      rw [ea, eb] at e
    · exact hGi a ha b hb (eq_of_horizontalPoint_eq h.sign e)
    · exact absurd e.symm (hsep x' y' hx0' hx1' a ha)
    · exact absurd e (hsep x y hx0 hx1 b hb)
    · have e' := hinjT ⟨arcTime_mem htu x, (hball x y hx0 hx1).1⟩
        ⟨arcTime_mem htu x', (hball x' y' hx0' hx1').1⟩ e
      simp only [Prod.mk.injEq] at e'
      obtain rfl : x = x' := by
        have e1 : arcCourse x = arcCourse x' := by
          have := e'.1
          simp only [hτdef, arcTime, add_right_inj] at this
          exact mul_left_cancel₀ (sub_ne_zero.2 htu.ne') this
        have := smoothTransition_strictMonoOn.injOn (Ioo_subset_Icc_self (arcCourse_mem hx0 hx1))
          (Ioo_subset_Icc_self (arcCourse_mem hx0' hx1')) e1
        rw [div_left_inj' course_width_pos.ne'] at this
        linarith
      have e2 := sub_left_inj.1 (inv_injective e'.2)
      rw [Complex.exp_add, Complex.exp_add, mul_right_inj' (Complex.exp_ne_zero _)] at e2
      exact Prod.ext rfl (Circle.ext (by simpa [expPair] using e2))
  have hav : ∀ q ∈ U, F q ∉ L.image := by
    intro q hq hmem
    rcases hparts q hq with ⟨a, ha, -, ea⟩ | ⟨x, y, -, hx0, hx1, ea⟩ <;> rw [ea] at hmem
    · rcases hmargin _ hmem (hflatmem a ha).1 (hflatmem a ha).2.le with e | e
      · exact (hGb a ha).2.2 (eq_of_horizontalPoint_eq h.sign e)
      · exact (hGb a ha).2.1 (eq_of_horizontalPoint_eq h.sign e)
    · exact (hball x y hx0 hx1).2 ((hT _ (arcTime_mem htu x) _ (hball x y hx0 hx1).1).2.1 hmem)
  obtain ⟨e, he, hoff⟩ := exists_isThickSurface_of_surface hU
    (fun a ha => (hloc a ha).1.contDiffWithinAt)
    (compl_subset_compl.2 (image_mono fun a (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1 / 4) =>
      show a.1 ^ 2 + a.2 ^ 2 < 1 by linarith))
    (fun a ha => (hloc a ha).2) hinj L.isCompact_image.isClosed hav
  refine ⟨e, ?_, hoff⟩
  convert he using 1
  -- the circle of radius two goes onto the unit circle
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨a, ha, eG⟩ : (⟨cos (2 * π * t), -m * sin (2 * π * t)⟩ : ℂ) ∈
        G '' {a | a.1 ^ 2 + a.2 ^ 2 = 4} := by
      rw [hGc, mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      rcases h.sign with rfl | rfl <;> push_cast <;>
        linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
    have ha' : a.1 ^ 2 + a.2 ^ 2 = 4 := ha
    refine ⟨_, ⟨a, ha, rfl⟩, (hA a.1 a.2 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.2])
      (by norm_num))).trans ?_⟩
    simp only [hflat, eG, point, HopfPair.horizontalCircle]
    rcases h.sign with rfl | rfl <;> simp
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have ha' : a.1 ^ 2 + a.2 ^ 2 = 4 := ha
    rw [hA a.1 a.2 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.2]) (by norm_num))]
    have hn : ‖G a‖ = 1 := mem_sphere_zero_iff_norm.1 (hGc ▸ mem_image_of_mem G ha)
    set w : ℂ := ⟨(G a).re, -m * (G a).im⟩
    have hw : ‖w‖ = 1 := by
      rw [← hn, Complex.norm_def, Complex.norm_def]
      congr 1
      rcases h.sign with rfl | rfl <;> simp [w, Complex.normSq_apply]
    have h1 := Complex.norm_mul_cos_arg w
    have h2 := Complex.norm_mul_sin_arg w
    rw [hw, one_mul] at h1 h2
    refine ⟨w.arg / (2 * π), ?_⟩
    simp only [hflat, point, HopfPair.horizontalCircle, mul_div_cancel₀ _ Real.two_pi_pos.ne', h1,
      h2, w]

end IsCrossingPosition

end Canon.CassonHeegaard

end
