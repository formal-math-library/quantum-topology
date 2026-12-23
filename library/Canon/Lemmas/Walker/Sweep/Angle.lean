/-
The angles of the bent sides on the diagonal torus.
-/
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.Walker.Sweep.Path
import Canon.Lemmas.Walker.Triangle.Moving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The angles of the bent sides

On the diagonal torus of `SU(2)` sliding and bending are functions of the angle.  The two angles of
the bent sides increase, and at every angle one of them has a positive derivative.  So the bent
sides give a moving arc in the torus.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.slideAngle t θ`, `ComparisonTheorems.Walker.Sweep.bendAngle δ e s θ`

## Main results

* `ComparisonTheorems.Walker.Sweep.slide_torusSU2`, `ComparisonTheorems.Walker.Sweep.bendBy_torusSU2`
* `ComparisonTheorems.Walker.Sweep.exists_hasDerivAt_bendAngle`
* `ComparisonTheorems.Walker.Sweep.movingArc_bend`
-/

open Matrix SU2Rep Real Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {δ e s t θ : ℝ}

/-! ### Sliding -/

/-- The angle of `slide t A`, if `A` has the angle `θ` and `1 + t cos θ` is not zero. If it is zero,
`slide t A` has the angle `θ + π`, but this formula gives `θ`. In bending it is always positive. -/
def slideAngle (t θ : ℝ) : ℝ :=
  θ - 2 * arctan (t * sin θ / (1 + t * cos θ))

/-- The determinant of `1 + t A` for `A` of the angle `θ` is positive. -/
theorem slideDet_angle_pos (h : 1 + t * cos θ ≠ 0) : 0 < 1 + 2 * t * cos θ + t ^ 2 := by
  have h1 : 1 + 2 * t * cos θ + t ^ 2 = (1 + t * cos θ) ^ 2 + (t * sin θ) ^ 2 := by
    linear_combination -t ^ 2 * sin_sq_add_cos_sq θ
  rw [h1]
  positivity

/-- The trigonometric functions of twice an arc tangent. -/
theorem cos_sin_two_mul_arctan (x : ℝ) :
    cos (2 * arctan x) = (1 - x ^ 2) / (1 + x ^ 2) ∧ sin (2 * arctan x) = 2 * x / (1 + x ^ 2) := by
  have h0 : 1 + x ^ 2 ≠ 0 := by positivity
  constructor
  · rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  · have h1 : sin (arctan x) = x * cos (arctan x) := by rw [sin_arctan, cos_arctan, mul_one_div]
    rw [sin_two_mul, h1, mul_assoc, mul_assoc, ← sq, cos_sq_arctan]
    ring

/-- The cosine and the sine of the angle. -/
theorem cos_sin_slideAngle (h : 1 + t * cos θ ≠ 0) :
    cos (slideAngle t θ) = (2 * t + (1 + t ^ 2) * cos θ) / (1 + 2 * t * cos θ + t ^ 2) ∧
      sin (slideAngle t θ) = (1 - t ^ 2) * sin θ / (1 + 2 * t * cos θ + t ^ 2) := by
  have hD := (slideDet_angle_pos h).ne'
  obtain ⟨h1, h2⟩ := cos_sin_two_mul_arctan (t * sin θ / (1 + t * cos θ))
  have h3 : 1 + (t * sin θ / (1 + t * cos θ)) ^ 2 =
      (1 + 2 * t * cos θ + t ^ 2) / (1 + t * cos θ) ^ 2 := by
    field_simp
    linear_combination t ^ 2 * sin_sq_add_cos_sq θ
  rw [h3] at h1 h2
  have h4 : cos (2 * arctan (t * sin θ / (1 + t * cos θ))) =
      ((1 + t * cos θ) ^ 2 - (t * sin θ) ^ 2) / (1 + 2 * t * cos θ + t ^ 2) := by
    rw [h1]
    field_simp
  have h5 : sin (2 * arctan (t * sin θ / (1 + t * cos θ))) =
      2 * (t * sin θ) * (1 + t * cos θ) / (1 + 2 * t * cos θ + t ^ 2) := by
    rw [h2]
    field_simp
  constructor
  · rw [slideAngle, cos_sub, h4, h5, mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    linear_combination (2 * t + t ^ 2 * cos θ) * sin_sq_add_cos_sq θ
  · rw [slideAngle, sin_sub, h4, h5, mul_div_assoc', mul_div_assoc', ← sub_div]
    congr 1
    linear_combination (-t ^ 2 * sin θ) * sin_sq_add_cos_sq θ

/-- Half the trace of an element of the torus. -/
theorem halfTrace_torusSU2 (θ : ℝ) : halfTrace (Gauge.torusSU2 (Circle.exp θ)) = cos θ := by
  rw [halfTrace, Gauge.coe_torusSU2_exp]
  simp [Complex.exp_ofReal_mul_I_re]

/-- **Sliding on the torus.** -/
theorem slide_torusSU2 (h : 1 + t * cos θ ≠ 0) : slide t (Gauge.torusSU2 (Circle.exp θ)) =
    Gauge.torusSU2 (Circle.exp (slideAngle t θ)) := by
  have hD := (slideDet_angle_pos h).ne'
  have hd : slideDet t (Gauge.torusSU2 (Circle.exp θ)) = 1 + 2 * t * cos θ + t ^ 2 := by
    rw [slideDet, halfTrace_torusSU2]
  obtain ⟨h1, h2⟩ := cos_sin_slideAngle h
  have hDc : (1 + 2 * t * cos θ + t ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hD
  refine Subtype.ext ?_
  rw [coe_slide (by rwa [hd]), hd, halfTrace_torusSU2, Gauge.coe_torusSU2_exp,
    Gauge.coe_torusSU2_exp]
  have hexp : ∀ φ : ℝ, Complex.exp (φ * Complex.I) = (cos φ : ℂ) + sin φ * Complex.I := fun φ => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp' : ∀ φ : ℝ, Complex.exp (-(φ * Complex.I)) = (cos φ : ℂ) - sin φ * Complex.I :=
    fun φ => by
      rw [← neg_mul, ← Complex.ofReal_neg, hexp, cos_neg, sin_neg, Complex.ofReal_neg, neg_mul,
        sub_eq_add_neg]
  rw [hexp, hexp, hexp', hexp', h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
    ring
  · field_simp
    ring

/-- The derivative of the angle, if `t` depends on `θ` as well. -/
theorem hasDerivAt_slideAngle {T : ℝ → ℝ} {T' : ℝ} (hT : HasDerivAt T T' θ)
    (h : 1 + T θ * cos θ ≠ 0) : HasDerivAt (fun θ => slideAngle (T θ) θ)
      ((1 - T θ ^ 2 - 2 * (T' * sin θ)) / (1 + 2 * T θ * cos θ + T θ ^ 2)) θ := by
  have hD := (slideDet_angle_pos h).ne'
  have h1 := ((hT.mul (hasDerivAt_sin θ)).div ((hT.mul (hasDerivAt_cos θ)).const_add 1) h).arctan
  refine ((hasDerivAt_id θ).sub (h1.const_mul 2)).congr_deriv ?_
  have h3 : 1 + (T θ * sin θ / (1 + T θ * cos θ)) ^ 2 =
      (1 + 2 * T θ * cos θ + T θ ^ 2) / (1 + T θ * cos θ) ^ 2 := by
    field_simp
    linear_combination T θ ^ 2 * sin_sq_add_cos_sq θ
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [h3, eq_div_iff hD]
  field_simp
  linear_combination (-2 * T θ ^ 2) * sin_sq_add_cos_sq θ

/-! ### Bending -/

/-- The angle of `bendBy δ e s A`, if `A` has the angle `θ`. -/
def bendAngle (δ e s θ : ℝ) : ℝ :=
  slideAngle (-(e * bendTime δ s (e * cos θ))) θ

/-- The condition of the formulas above. -/
theorem one_add_mul_cos_pos (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s θ : ℝ) :
    0 < 1 + -(e * bendTime δ s (e * cos θ)) * cos θ := by
  have h1 : e * cos θ ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, he, one_mul]
    exact abs_cos_le_one θ
  have h2 := bendTime_nonneg hδ.le hδ' s (e * cos θ)
  have h3 := bendTime_le_one hδ.le hδ' s (e * cos θ)
  rcases le_or_gt (e * cos θ) 0 with h | h
  · nlinarith
  · have h4 := bendTime_lt_one hδ hδ' s (c := e * cos θ) (by linarith)
    nlinarith

/-- **Bending on the torus.** -/
theorem bendBy_torusSU2 (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s θ : ℝ) :
    bendBy δ e s (Gauge.torusSU2 (Circle.exp θ)) =
      Gauge.torusSU2 (Circle.exp (bendAngle δ e s θ)) := by
  rw [bendBy, halfTrace_torusSU2, slide_torusSU2 (one_add_mul_cos_pos hδ hδ' he s θ).ne', bendAngle]

/-- The angle is a smooth function of the time and the angle at the start. -/
theorem contDiff_bendAngle (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => bendAngle δ e z.1 z.2 := by
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => cos z.2 := contDiff_cos.comp contDiff_snd
  have hT : ContDiff ℝ ∞ fun z : ℝ × ℝ => -(e * bendTime δ z.1 (e * cos z.2)) :=
    (contDiff_const.mul ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_bend δ).comp (contDiff_const.mul hc)))).neg
  exact contDiff_snd.sub (contDiff_const.mul (((hT.mul (contDiff_sin.comp contDiff_snd)).div
    (contDiff_const.add (hT.mul hc)) fun z => (one_add_mul_cos_pos hδ hδ' he z.1 z.2).ne').arctan))

/-- **The angle increases**, and its derivative is positive where `A` has not slid to `-e`. -/
theorem exists_hasDerivAt_bendAngle (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s θ : ℝ) :
    ∃ d, HasDerivAt (bendAngle δ e s) d θ ∧ 0 ≤ d ∧ (-1 / 2 < e * cos θ → 0 < d) := by
  have he2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have h1 : HasDerivAt (bend δ) (deriv (bend δ) (e * cos θ)) (e * cos θ) :=
    ((contDiff_bend δ).differentiable (by simp) _).hasDerivAt
  have h2 : deriv (bend δ) (e * cos θ) ≤ 0 := (antitone_bend hδ.le).deriv_nonpos
  have hT : HasDerivAt (fun θ => -(e * bendTime δ s (e * cos θ)))
      (-(e * (Real.smoothTransition s * (deriv (bend δ) (e * cos θ) * (e * -sin θ))))) θ :=
    (((h1.comp θ ((hasDerivAt_cos θ).const_mul e)).const_mul _).const_mul e).neg
  have h0 := (one_add_mul_cos_pos hδ hδ' he s θ).ne'
  have hD := slideDet_angle_pos h0
  have h3 := bendTime_nonneg hδ.le hδ' s (e * cos θ)
  have h4 := bendTime_le_one hδ.le hδ' s (e * cos θ)
  have h5 : (-(e * bendTime δ s (e * cos θ))) ^ 2 = bendTime δ s (e * cos θ) ^ 2 := by
    rw [neg_sq, mul_pow, sq e, he2, one_mul]
  have h6 : -(e * (Real.smoothTransition s * (deriv (bend δ) (e * cos θ) * (e * -sin θ)))) * sin θ ≤
      0 := by
    have h7 : -(e * (Real.smoothTransition s * (deriv (bend δ) (e * cos θ) * (e * -sin θ)))) *
        sin θ = (e * e) * (Real.smoothTransition s * sin θ ^ 2) * deriv (bend δ) (e * cos θ) := by
      ring
    rw [h7, he2, one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.smoothTransition.nonneg s) (sq_nonneg _)) h2
  refine ⟨_, hasDerivAt_slideAngle hT h0, div_nonneg ?_ hD.le, fun h => div_pos ?_ hD⟩
  · rw [h5]
    nlinarith
  · have h8 := bendTime_lt_one hδ hδ' s h
    rw [h5]
    nlinarith

/-- The angle increases. -/
theorem monotone_bendAngle (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) :
    Monotone (bendAngle δ e s) := by
  choose d hd h0 _ using exists_hasDerivAt_bendAngle hδ hδ' he s
  exact monotone_of_deriv_nonneg (fun θ => (hd θ).differentiableAt) fun θ => (hd θ).deriv ▸ h0 θ

/-- The sum of the two angles of the bent side increases strictly. -/
theorem strictMono_bendAngle_add (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) :
    StrictMono fun θ => bendAngle δ e s θ + bendAngle δ (-e) s θ := by
  refine strictMono_of_deriv_pos fun θ => ?_
  obtain ⟨d, hd, h0, h1⟩ := exists_hasDerivAt_bendAngle hδ hδ' he s θ
  obtain ⟨d', hd', h0', h1'⟩ := exists_hasDerivAt_bendAngle hδ hδ' (e := -e) (by rwa [abs_neg]) s θ
  rw [(hd.fun_add hd').deriv]
  rcases lt_or_ge (-1 / 2) (e * cos θ) with h | h
  · exact add_pos_of_pos_of_nonneg (h1 h) h0'
  · exact add_pos_of_nonneg_of_pos h0 (h1' (by linarith))

/-- Bending is symmetric. -/
theorem bendAngle_neg (δ e s θ : ℝ) : bendAngle δ e s (-θ) = -bendAngle δ e s θ := by
  rw [bendAngle, bendAngle, slideAngle, slideAngle, cos_neg, sin_neg, mul_neg, neg_div, arctan_neg]
  ring

/-- The angle `0` does not move. -/
theorem bendAngle_zero (δ e s : ℝ) : bendAngle δ e s 0 = 0 := by
  simp [bendAngle, slideAngle]

/-- The angle `π` does not move. -/
theorem bendAngle_pi (δ e s : ℝ) : bendAngle δ e s π = π := by
  simp [bendAngle, slideAngle]

/-- The two angles do not reach a corner of the square. -/
theorem bendAngle_pos_of_eq_pi (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : bendAngle δ e s θ = π) : 0 < bendAngle δ (-e) s θ := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  by_contra hcon
  rw [not_lt] at hcon
  have hθ0 : 0 < θ := by
    by_contra h0
    have := monotone_bendAngle hδ hδ' he s (not_lt.1 h0)
    rw [h, bendAngle_zero] at this
    exact absurd pi_pos this.not_gt
  have hθ1 : θ < π := by
    by_contra h0
    have := monotone_bendAngle hδ hδ' he' s (not_lt.1 h0)
    rw [bendAngle_pi] at this
    exact absurd pi_pos (this.trans hcon).not_gt
  have h' : bendAngle δ (-e) s θ = 0 := by
    refine le_antisymm hcon ?_
    have := monotone_bendAngle hδ hδ' he' s hθ0.le
    rwa [bendAngle_zero] at this
  have hs : cos θ ^ 2 < 1 := by
    have := sin_pos_of_pos_of_lt_pi hθ0 hθ1
    nlinarith [sin_sq_add_cos_sq θ]
  have hc := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hs)
  -- sliding reaches `-1` and `1` only in time `1`
  have h1 := (cos_sin_slideAngle (one_add_mul_cos_pos hδ hδ' he s θ).ne').1
  have h2 := (cos_sin_slideAngle (one_add_mul_cos_pos hδ hδ' he' s θ).ne').1
  have hD1 := slideDet_angle_pos (one_add_mul_cos_pos hδ hδ' he s θ).ne'
  have hD2 := slideDet_angle_pos (one_add_mul_cos_pos hδ hδ' he' s θ).ne'
  rw [← bendAngle, h, cos_pi, eq_div_iff hD1.ne'] at h1
  rw [← bendAngle, h', cos_zero, eq_div_iff hD2.ne'] at h2
  have h3 : e * bendTime δ s (e * cos θ) = 1 := by
    have : (1 - e * bendTime δ s (e * cos θ)) ^ 2 * (1 + cos θ) = 0 := by linear_combination -h1
    have := (mul_eq_zero.1 this).resolve_right (by linarith)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  have h4 : e * bendTime δ s (-e * cos θ) = 1 := by
    have : (1 - e * bendTime δ s (-e * cos θ)) ^ 2 * (1 - cos θ) = 0 := by linear_combination h2
    have := (mul_eq_zero.1 this).resolve_right (by linarith)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  have h5 : ∀ c, e * bendTime δ s c = 1 → bendTime δ s c = 1 := fun c h => by
    have h' := congrArg abs h
    rwa [abs_mul, he, one_mul, abs_one, abs_of_nonneg (bendTime_nonneg hδ.le hδ' s c)] at h'
  rcases lt_or_ge (-1 / 2) (e * cos θ) with h | h
  · exact (bendTime_lt_one hδ hδ' s h).ne (h5 _ h3)
  · exact (bendTime_lt_one hδ hδ' s (c := -e * cos θ) (by linarith)).ne (h5 _ h4)

/-- **The bent sides are a moving arc** in the torus. -/
theorem movingArc_bend (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) :
    MovingArc (fun t θ => bendAngle δ e t (2 * π * θ) / (2 * π))
      fun t θ => bendAngle δ (-e) t (2 * π * θ) / (2 * π) := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hc : ∀ {e : ℝ}, |e| = 1 →
      Continuous fun x : ℝ × ℝ => bendAngle δ e x.1 (2 * π * x.2) / (2 * π) := fun he =>
    ((contDiff_bendAngle hδ hδ' he).continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).div_const _
  have hm : ∀ {e : ℝ}, |e| = 1 → ∀ t, Monotone fun θ => bendAngle δ e t (2 * π * θ) / (2 * π) :=
    fun he t θ η h => div_le_div_of_nonneg_right
      (monotone_bendAngle hδ hδ' he t (mul_le_mul_of_nonneg_left h hπ.le)) hπ.le
  have hneg : ∀ e t θ, bendAngle δ e t (2 * π * -θ) / (2 * π) =
      -(bendAngle δ e t (2 * π * θ) / (2 * π)) := fun e t θ => by
    rw [mul_neg, bendAngle_neg, neg_div]
  have hhalf : ∀ e t, bendAngle δ e t (2 * π * (1 / 2)) / (2 * π) = 1 / 2 := fun e t => by
    rw [show 2 * π * (1 / 2) = π by ring, bendAngle_pi]
    field_simp
  have hpi : ∀ {r : ℝ}, r / (2 * π) = 1 / 2 → r = π := fun h => by
    field_simp at h
    linarith
  refine ⟨(hc he).continuousOn, (hc he').continuousOn, fun t => (hm he t).monotoneOn _,
    fun t => (hm he' t).monotoneOn _, fun t => Function.Injective.injOn fun θ η h => ?_, hneg e,
    hneg (-e), hhalf e, hhalf (-e),
    fun t θ h => div_pos (bendAngle_pos_of_eq_pi hδ hδ' he (hpi h)) hπ, fun t θ h => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := (strictMono_bendAngle_add hδ hδ' he t).injective (a₁ := 2 * π * θ) (a₂ := 2 * π * η)
      (congrArg₂ (· + ·) ((div_left_inj' hπ.ne').1 h1) ((div_left_inj' hπ.ne').1 h2))
    exact mul_left_cancel₀ hπ.ne' h3
  · have := bendAngle_pos_of_eq_pi hδ hδ' he' (hpi h)
    rw [neg_neg] at this
    exact div_pos this hπ

end ComparisonTheorems.Walker.Sweep
