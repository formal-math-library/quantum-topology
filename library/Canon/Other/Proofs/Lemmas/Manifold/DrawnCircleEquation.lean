import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An equation for the circle drawn by a minimum and a maximum

The function `x ↦ (x₀ - 3/2)² - halfWidthSq x₂ + x₁²` of space is differentiable, negative inside
the circle of the plane and positive outside, and with `x₁` it cuts out the circle transversally.

## Main results

* `Canon.RibbonGraphExamples.circleEquation_eq_zero_iff`
* `Canon.RibbonGraphExamples.circleDifferential_planeFraming_pos`
-/

noncomputable section

open Set Real Canon.SlicedTangle Filter
open scoped Topology ContDiff

namespace Canon.RibbonGraphExamples

/-- The offset from the middle line of the point of the circle with cosine `u`. -/
def offset (u : ℝ) : ℝ := smoothTransition ((1 + u) / 2) - 1 / 2

lemma offset_neg (u : ℝ) : offset (-u) = -offset u := by
  rw [offset, offset, show (1 + -u) / 2 = 1 - (1 + u) / 2 by ring, smoothTransition_one_sub]
  ring

lemma offset_sq_abs (u : ℝ) : offset |u| ^ 2 = offset u ^ 2 := by
  rcases abs_choice u with h | h <;> rw [h]
  rw [offset_neg, neg_sq]

lemma offset_zero : offset 0 = 0 := by
  have h := offset_neg 0
  rw [neg_zero] at h
  linarith

lemma offset_sq_le (u : ℝ) : offset u ^ 2 ≤ 1 / 4 := by
  have h₀ := smoothTransition.nonneg ((1 + u) / 2)
  have h₁ := smoothTransition.le_one ((1 + u) / 2)
  rw [offset]
  nlinarith

lemma hasDerivAt_offset_zero : HasDerivAt offset 1 0 := by
  have h1 : HasDerivAt (fun u : ℝ => (1 + u) / 2) (1 / 2 : ℝ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const 2
  have h2 : HasDerivAt smoothTransition 2 ((1 + (0 : ℝ)) / 2) := by
    simpa using smoothTransition_hasDerivAt_half
  show HasDerivAt (fun u : ℝ => smoothTransition ((1 + u) / 2) - 1 / 2) 1 0
  simpa [Function.comp_def] using (h2.comp (0 : ℝ) h1).sub_const (1 / 2)

lemma contDiff_offset : ContDiff ℝ ∞ offset :=
  (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2)).sub
    contDiff_const

/-- The square of the offset as a function of the squared cosine, continued linearly. -/
def offsetSq (v : ℝ) : ℝ := if v ≤ 0 then v else offset (√v) ^ 2

lemma offsetSq_sq (u : ℝ) : offsetSq (u ^ 2) = offset u ^ 2 := by
  unfold offsetSq
  split_ifs with h
  · obtain rfl : u = 0 := by nlinarith
    simp [offset_zero]
  · rw [Real.sqrt_sq_eq_abs, offset_sq_abs]

lemma offsetSq_le (v : ℝ) : offsetSq v ≤ 1 / 4 := by
  unfold offsetSq
  split_ifs with h
  · linarith
  · exact offset_sq_le _

lemma hasDerivAt_offsetSq_zero : HasDerivAt offsetSq 1 0 := by
  have hq : Tendsto (slope offset 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.1 hasDerivAt_offset_zero
  have hs : Tendsto (fun v : ℝ => √v) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv =>
      (Real.sqrt_pos.2 hv).ne'⟩
    exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  refine hasDerivAt_iff_tendsto_slope.2 ?_
  rw [show ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 from Iio_union_Ioi.symm, nhdsWithin_union, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v (hv : v < 0) => ?_)
    simp [slope_def_field, offsetSq, hv.le, hv.ne]
  · have := (hq.comp hs).pow 2
    rw [one_pow] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) => ?_)
    simp only [Function.comp_apply, slope_def_field, offset_zero, offsetSq, le_refl, if_pos,
      not_le.2 hv, if_false, sub_zero]
    rw [div_pow, Real.sq_sqrt hv.le]

lemma differentiable_offsetSq : Differentiable ℝ offsetSq := fun v => by
  rcases lt_trichotomy v 0 with h | rfl | h
  · refine differentiableAt_id.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with w hw
    simp [offsetSq, hw.le]
  · exact hasDerivAt_offsetSq_zero.differentiableAt
  · refine DifferentiableAt.congr_of_eventuallyEq (f := fun w => offset (√w) ^ 2)
      (((contDiff_offset.differentiable (by simp) _).comp v
        (differentiableAt_id.sqrt h.ne')).pow 2) ?_
    filter_upwards [eventually_gt_nhds h] with w hw
    simp [offsetSq, not_le.2 hw]

/-- The squared half width of the circle at the height `z`. -/
def halfWidthSq (z : ℝ) : ℝ := offsetSq (1 - 16 * (z - 1) ^ 2)

lemma differentiable_halfWidthSq : Differentiable ℝ halfWidthSq :=
  differentiable_offsetSq.comp (by fun_prop)

/-- The equation of the circle in space. -/
def circleEquation (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0 - 3 / 2) ^ 2 - halfWidthSq (x 2) + x 1 ^ 2

/-- The differential of the equation at a point of the plane. -/
def circleDifferential (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (2 * (x 0 - 3 / 2)) • EuclideanSpace.proj 0 - deriv halfWidthSq (x 2) • EuclideanSpace.proj 2

lemma hasFDerivAt_circleEquation {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 = 0) :
    HasFDerivAt circleEquation (circleDifferential x) x := by
  have hp : ∀ j, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h2 := (differentiable_halfWidthSq (x 2)).hasDerivAt.comp_hasFDerivAt x (hp 2)
  have h := ((((hp 0).sub_const (3 / 2)).pow 2).fun_sub h2).fun_add ((hp 1).pow 2)
  refine h.congr_fderiv ?_
  ext v
  simp [circleDifferential, hx]

lemma continuous_circleEquation : Continuous circleEquation := by
  have := differentiable_halfWidthSq.continuous
  unfold circleEquation
  fun_prop

lemma swell_two_mul (t : ℝ) : swell (2 * t) = 1 / 2 + offset (-cos (2 * π * t)) := by
  rw [swell, offset, show π * (2 * t) = 2 * π * t by ring,
    show (1 + -cos (2 * π * t)) / 2 = (1 - cos (2 * π * t)) / 2 by ring]
  ring

lemma circleEquation_circleCurve (t : ℝ) : circleEquation (circleCurve t) = 0 := by
  have hz : (1 : ℝ) - 16 * ((1 + sin (2 * π * t) / 4) - 1) ^ 2 = (-cos (2 * π * t)) ^ 2 := by
    linarith [sin_sq_add_cos_sq (2 * π * t),
      show 16 * ((1 + sin (2 * π * t) / 4) - 1) ^ 2 = sin (2 * π * t) ^ 2 by ring,
      neg_sq (cos (2 * π * t))]
  simp only [circleEquation, circleCurve, halfWidthSq, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hz, offsetSq_sq, swell_two_mul]
  ring

/-- A point of the plane solves the equation exactly when it lies on the circle. -/
theorem circleEquation_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    circleEquation x = 0 ∧ x 1 = 0 ↔ x ∈ range circleCurve := by
  refine ⟨fun ⟨h, h1⟩ => ?_, ?_⟩
  · rw [circleEquation, h1] at h
    set v := 1 - 16 * (x 2 - 1) ^ 2 with hv
    have hnn : 0 ≤ v := by
      by_contra hlt
      have : halfWidthSq (x 2) = v := by simp [halfWidthSq, offsetSq, ← hv, (not_le.1 hlt).le]
      nlinarith [sq_nonneg (x 0 - 3 / 2)]
    have hw : halfWidthSq (x 2) = offset (√v) ^ 2 := by
      rw [halfWidthSq, ← hv, ← offsetSq_sq, Real.sq_sqrt hnn]
    obtain ⟨c, hc, hx0⟩ : ∃ c : ℝ, c ^ 2 = v ∧ x 0 - 3 / 2 = offset (-c) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (x 0 - 3 / 2) ^ 2 = offset (√v) ^ 2 by linarith)
        with e | e
      · exact ⟨-√v, by rw [neg_sq, Real.sq_sqrt hnn], by rw [neg_neg, e]⟩
      · exact ⟨√v, Real.sq_sqrt hnn, by rw [offset_neg, e]⟩
    set ζ : ℂ := ⟨c, 4 * (x 2 - 1)⟩ with hζ
    have hn : ‖ζ‖ = 1 := by
      have : ‖ζ‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [hζ]
        nlinarith
      nlinarith [norm_nonneg ζ]
    have hne : ζ ≠ 0 := norm_pos_iff.1 (by rw [hn]; norm_num)
    refine ⟨ζ.arg / (2 * π), ?_⟩
    have ht : 2 * π * (ζ.arg / (2 * π)) = ζ.arg := by field_simp
    have hcos : cos ζ.arg = c := by rw [Complex.cos_arg hne, hn, div_one]
    have hsin : sin ζ.arg = 4 * (x 2 - 1) := by rw [Complex.sin_arg, hn, div_one]
    ext i
    fin_cases i
    · simp [circleCurve, swell_two_mul, ht, hcos]
      linarith
    · simp [circleCurve, h1]
    · simp [circleCurve, ht, hsin]
  · rintro ⟨t, rfl⟩
    exact ⟨circleEquation_circleCurve t, by simp [circleCurve]⟩

/-- The velocity of the circle. -/
lemma deriv_circleCurve (t : ℝ) :
    deriv circleCurve t =
      !₂[deriv swell (2 * t) * 2, 0, π * cos (2 * π * t) / 2] := by
  have hs : HasDerivAt (fun u => swell (2 * u)) (deriv swell (2 * t) * 2) t := by
    simpa [Function.comp_def] using
      ((contDiff_swell.differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul 2))
  rw [show circleCurve = fun t =>
      (!₂[1 + swell (2 * t), 0, 1 + sin (2 * π * t) / 4] : EuclideanSpace ℝ (Fin 3)) from rfl,
    deriv_vec (hs.const_add 1) (hasDerivAt_const t 0)
      (((((hasDerivAt_id' t).const_mul (2 * π)).sin).div_const 4).const_add 1)]
  ext i
  fin_cases i <;> simp
  ring

lemma deriv_swell_eq (t : ℝ) :
    deriv swell t = deriv smoothTransition ((1 - cos (π * t)) / 2) * (sin (π * t) * π / 2) := by
  have hin : HasDerivAt (fun u : ℝ => (1 - cos (π * u)) / 2) (sin (π * t) * π / 2) t := by
    simpa using ((((hasDerivAt_id t).const_mul π).cos).const_sub 1).div_const 2
  exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t hin
    |>.deriv

/-- The plane framing of the circle points out of the disc. -/
theorem circleDifferential_planeFraming_pos (t : ℝ) :
    0 < circleDifferential (circleCurve t) (planeFraming (deriv circleCurve t)) := by
  set c := cos (2 * π * t) with hc
  set s := sin (2 * π * t) with hs
  set a := deriv swell (2 * t) * 2 with ha
  set P := deriv halfWidthSq (1 + s / 4) with hP
  have hval : circleDifferential (circleCurve t) (planeFraming (deriv circleCurve t)) =
      2 * (offset c) * (π * c / 2) - P * a := by
    simp [circleDifferential, planeFraming, deriv_circleCurve, circleCurve, swell_two_mul,
      offset_neg, ← hc, ← hs, ← ha, ← hP]
    ring
  rw [hval]
  have hker : -(2 * offset c) * a - P * (π * c / 2) = 0 := by
    have h1 : HasDerivAt (fun u => circleEquation (circleCurve u))
        (circleDifferential (circleCurve t) (deriv circleCurve t)) t :=
      (hasFDerivAt_circleEquation (by simp [circleCurve])).comp_hasDerivAt t
        (contDiff_circleCurve.differentiable (by simp) _).hasDerivAt
    have h0 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall circleEquation_circleCurve))
    simp [circleDifferential, deriv_circleCurve, circleCurve, swell_two_mul, offset_neg, ← hc,
      ← hs, ← ha, ← hP] at h0
    linarith
  rcases eq_or_ne c 0 with h0 | h0
  · have hsq : s ^ 2 = 1 := by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [← hc, ← hs, h0] at this
      linarith
    have hPv : P = -8 * s := by
      have hin : HasDerivAt (fun z : ℝ => 1 - 16 * (z - 1) ^ 2) (-8 * s) (1 + s / 4) :=
        (((((hasDerivAt_id' (1 + s / 4)).sub_const 1).pow 2).const_mul 16).const_sub 1).congr_deriv
          (by norm_num; ring)
      have hout : HasDerivAt offsetSq 1 (1 - 16 * (1 + s / 4 - 1) ^ 2) := by
        rw [show 1 - 16 * (1 + s / 4 - 1) ^ 2 = (0 : ℝ) by linear_combination -hsq]
        exact hasDerivAt_offsetSq_zero
      have h : HasDerivAt halfWidthSq (1 * (-8 * s)) (1 + s / 4) := hout.comp (1 + s / 4) hin
      rw [hP, h.deriv, one_mul]
    have hav : a = 2 * π * s := by
      rw [ha, deriv_swell_eq, show π * (2 * t) = 2 * π * t by ring, ← hc, ← hs, h0, sub_zero,
        smoothTransition_hasDerivAt_half.deriv]
      ring
    rw [hPv, hav, h0]
    nlinarith [pi_pos]
  · have hpos : 0 < offset c * c := by
      have hc1 := neg_one_le_cos (2 * π * t)
      have hc2 := cos_le_one (2 * π * t)
      have hmono : StrictMonoOn offset (Icc (-1) 1) := fun u hu v hv huv => by
        have := smoothTransition_strictMonoOn (show (1 + u) / 2 ∈ Icc (0 : ℝ) 1 by
          constructor <;> linarith [hu.1, hu.2]) (show (1 + v) / 2 ∈ Icc (0 : ℝ) 1 by
          constructor <;> linarith [hv.1, hv.2]) (by linarith)
        rw [offset, offset]
        linarith
      rw [← hc] at hc1 hc2
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact mul_pos_of_neg_of_neg (offset_zero ▸ hmono ⟨hc1, hc2⟩ ⟨by norm_num, by norm_num⟩ hlt)
          hlt
      · exact mul_pos (offset_zero ▸ hmono ⟨by norm_num, by norm_num⟩ ⟨hc1, hc2⟩ hgt) hgt
    have : 0 ≤ -(P * a) := by
      have hq : -(P * a) * (π * c / 2) ^ 2 = 2 * (offset c) * (π * c / 2) * a ^ 2 := by
        linear_combination (π * c / 2) * a * hker
      have hp2 : 0 < (π * c / 2) ^ 2 := by positivity
      have : 0 ≤ 2 * (offset c) * (π * c / 2) * a ^ 2 := by
        have := pi_pos
        have : 0 ≤ offset c * c * π * a ^ 2 := by positivity
        linarith
      exact nonneg_of_mul_nonneg_left (hq ▸ this) hp2
    nlinarith [pi_pos]

end Canon.RibbonGraphExamples

end
