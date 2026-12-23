import Canon.Lemmas.SurfaceSubgroups.Model.Axis

/-!
# Ping-pong in the plane model

A vector of the plane stands for a point of the circle at infinity, its slope. For large `R` the
move across a seam takes the wide interval (slopes at most `e^(-R)`, at least `e^R`, or negative)
into the narrow one (slopes of the order of `e^(± R / 2)`); the moves along a cuff by at least
`2 R`, or across it, take the narrow interval back into the wide one.

## Main results

* `SurfaceSubgroups.IsWide.seam`, `SurfaceSubgroups.IsNarrow.translation`,
  `SurfaceSubgroups.IsNarrow.gluing`: the ping-pong.
* `SurfaceSubgroups.two_mul_le_re_div_im`: a line between two nearby slopes is far from the axis.
-/

open scoped MatrixGroups
open Matrix Real UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation)

/-- The quadratic form whose sign says whether the slope of a vector is between the two roots of
`x² - μ x + 1`. -/
def slopeForm (μ : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 - μ * (v 0 * v 1)

/-- The slopes of the narrow interval have `x + 1/x` at most this. -/
def narrowSlope (R : ℝ) : ℝ :=
  2 * (cosh (halfSeam R) / sinh (halfSeam R)) + sinh (halfSeam R) / (2 * cosh (halfSeam R))

/-- The slopes of the wide interval have `x + 1/x` at least this, or are negative. -/
def wideSlope (R : ℝ) : ℝ :=
  2 * cosh R

/-- The vector has a slope in the narrow interval. -/
def IsNarrow (R : ℝ) (v : Fin 2 → ℝ) : Prop :=
  v ≠ 0 ∧ slopeForm (narrowSlope R) v ≤ 0

/-- The vector has a slope in the wide interval. -/
def IsWide (R : ℝ) (v : Fin 2 → ℝ) : Prop :=
  v ≠ 0 ∧ 0 ≤ slopeForm (wideSlope R) v

variable {R : ℝ} {v : Fin 2 → ℝ}

/-- A half seam is positive. -/
theorem sinh_halfSeam_pos (hR : 0 < R) : 0 < sinh (halfSeam R) := by
  rw [sinh_halfSeam]
  have := sinh_pos_iff.2 (half_pos hR)
  positivity

/-- A half seam is short. -/
theorem sinh_halfSeam_le (hR : 2 ≤ R) : sinh (halfSeam R) ≤ 1 / 2 := by
  rw [sinh_halfSeam]
  have h : R / 2 ≤ sinh (R / 2) := self_le_sinh_iff.2 (by linarith)
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith

/-- The hyperbolic cosine of a half seam is at most two. -/
theorem cosh_halfSeam_le (hR : 2 ≤ R) : cosh (halfSeam R) ≤ 2 := by
  have h := sinh_halfSeam_le hR
  have h0 := sinh_halfSeam_pos (by linarith : 0 < R)
  nlinarith [cosh_sq_sub_sinh_sq (halfSeam R), cosh_pos (halfSeam R)]

/-- For `R ≥ 20` the exponential of `R / 2` exceeds a hundred. -/
theorem hundred_le_exp_half (hR : 20 ≤ R) : 100 ≤ exp (R / 2) := by
  refine le_trans ?_ (exp_le_exp.2 (by linarith : (10 : ℝ) ≤ R / 2))
  have h2 : exp (10 : ℝ) = exp 5 * exp 5 := by rw [← exp_add]; norm_num
  have := add_one_le_exp (5 : ℝ)
  have := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)
  rw [h2]; nlinarith

/-- The narrow bound is positive. -/
theorem narrowSlope_pos (hR : 0 < R) : 0 < narrowSlope R := by
  have := sinh_halfSeam_pos hR
  have := cosh_pos (halfSeam R)
  unfold narrowSlope
  positivity

/-- The narrow bound is of the order of `e^(R/2)`. -/
theorem narrowSlope_le (hR : 20 ≤ R) : narrowSlope R ≤ 5 * exp (R / 2) := by
  have hs := sinh_halfSeam_pos (by linarith : 0 < R)
  have hh := sinh_pos_iff.2 (by linarith : 0 < R / 2)
  have hc := cosh_halfSeam_le (by linarith : 2 ≤ R)
  have hc1 := one_le_cosh (halfSeam R)
  have h1 : cosh (halfSeam R) / sinh (halfSeam R) ≤ 2 * exp (R / 2) := by
    rw [sinh_halfSeam, div_div_eq_mul_div, div_one]
    have he : sinh (R / 2) ≤ exp (R / 2) / 2 := by
      rw [sinh_eq]; linarith [exp_pos (-(R / 2))]
    nlinarith [exp_pos (R / 2)]
  have h2 : sinh (halfSeam R) / (2 * cosh (halfSeam R)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [sinh_halfSeam_le (by linarith : 2 ≤ R)]
  unfold narrowSlope
  linarith [hundred_le_exp_half hR]

/-- A vector in the narrow interval has entries of one sign. -/
theorem IsNarrow.mul_pos (hR : 0 < R) (h : IsNarrow R v) : 0 < v 0 * v 1 := by
  obtain ⟨hv, hq⟩ := h
  unfold slopeForm at hq
  have hμ := narrowSlope_pos hR
  by_contra hle
  rw [not_lt] at hle
  have h0 : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := by nlinarith
  exact hv (funext fun i => by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])

/-- An invertible matrix keeps vectors nonzero. -/
theorem mulVec_ne_zero (g : SL(2, ℝ)) (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 := fun h => hv (by
  have h' := congrArg (((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) h
  simp only [mulVec_mulVec, mulVec_zero, ← SpecialLinearGroup.coe_mul] at h'
  simpa using h')

/-- The move across a seam takes the wide interval into the narrow one. -/
theorem IsWide.seam (hR : 20 ≤ R) (h : IsWide R v) :
    IsNarrow R ((seamMove R : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  refine ⟨mulVec_ne_zero _ h.1, ?_⟩
  have hs := sinh_halfSeam_pos (by linarith : 0 < R)
  have hs2 := sinh_halfSeam_le (by linarith : 2 ≤ R)
  have hc2 := cosh_halfSeam_le (by linarith : 2 ≤ R)
  have hc1 := one_le_cosh (halfSeam R)
  have hsq := cosh_sq_sub_sinh_sq (halfSeam R)
  have hμ := narrowSlope_pos (by linarith : 0 < R)
  have hμ' := narrowSlope_le hR
  have hb := hundred_le_exp_half hR
  obtain ⟨-, hq⟩ := h
  unfold slopeForm wideSlope at hq
  have hν : exp (R / 2) * exp (R / 2) ≤ 2 * cosh R := by
    rw [← exp_add, add_halves, cosh_eq]; linarith [exp_pos (-R)]
  have hμsc : narrowSlope R * (sinh (halfSeam R) * cosh (halfSeam R)) =
      2 * cosh (halfSeam R) ^ 2 + sinh (halfSeam R) ^ 2 / 2 := by
    rw [narrowSlope]; field_simp
  set s := sinh (halfSeam R)
  set c := cosh (halfSeam R)
  set μ := narrowSlope R
  have key : slopeForm μ ((seamMove R : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      -(c ^ 2 - s ^ 2 / 2) * (v 0 ^ 2 + v 1 ^ 2) +
        (μ * (s ^ 2 + c ^ 2) - 4 * s * c) * (v 0 * v 1) := by
    simp [slopeForm, coe_seamMove, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hμsc
  rw [key]
  have hβ : 0 ≤ μ * (s ^ 2 + c ^ 2) - 4 * s * c := by
    have : μ * (2 * (s * c)) ≤ μ * (s ^ 2 + c ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - c)]) hμ.le
    nlinarith
  have hα : 1 / 2 ≤ c ^ 2 - s ^ 2 / 2 := by nlinarith
  rcases le_or_gt (v 0 * v 1) 0 with hP | hP
  · nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), mul_nonpos_of_nonneg_of_nonpos hβ hP]
  · have hm : μ * (s ^ 2 + c ^ 2) - 4 * s * c ≤ 5 * exp (R / 2) * 5 := by
      have : μ * (s ^ 2 + c ^ 2) ≤ 5 * exp (R / 2) * 5 :=
        mul_le_mul hμ' (by nlinarith) (by positivity) (by positivity)
      nlinarith
    have hN : exp (R / 2) * exp (R / 2) * (v 0 * v 1) ≤ v 0 ^ 2 + v 1 ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hν hP.le]
    have := mul_le_mul_of_nonneg_right hm hP.le
    have := mul_le_mul_of_nonneg_right hb (mul_nonneg (exp_pos (R / 2)).le hP.le)
    have := mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ v 0 ^ 2 + v 1 ^ 2)
    nlinarith

/-- A translation by at least `2 R` takes the narrow interval into the wide one. -/
theorem IsNarrow.translation (hR : 20 ≤ R) (h : IsNarrow R v) {u : ℝ} (hu : 2 * R ≤ |u|) :
    IsWide R ((realTranslation u : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  refine ⟨mulVec_ne_zero _ h.1, ?_⟩
  have hp := h.mul_pos (by linarith)
  have hμ := narrowSlope_le hR
  have hb := hundred_le_exp_half hR
  obtain ⟨-, hq⟩ := h
  unfold slopeForm at hq
  have e0 : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← exp_add]; simp
  have hν : 2 * cosh R ≤ 2 * (exp (R / 2) * exp (R / 2)) := by
    rw [← exp_add, add_halves, cosh_eq]
    linarith [exp_le_exp.2 (by linarith : -R ≤ R)]
  have hcoe : slopeForm (wideSlope R)
      ((realTranslation u : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      exp u * v 0 ^ 2 + exp (-u) * v 1 ^ 2 - 2 * cosh R * (v 0 * v 1) := by
    simp [slopeForm, wideSlope, mulVec, dotProduct, Fin.sum_univ_two]
    have e1 : exp (u / 2) ^ 2 = exp u := by rw [sq, ← exp_add]; ring_nf
    have e2 : exp (-(u / 2)) ^ 2 = exp (-u) := by rw [sq, ← exp_add]; ring_nf
    linear_combination v 0 ^ 2 * e1 + v 1 ^ 2 * e2 - 2 * cosh R * (v 0 * v 1) * e0
  rw [hcoe]
  have key : ∀ {x y w : ℝ}, 0 < x * y → x ^ 2 + y ^ 2 - narrowSlope R * (x * y) ≤ 0 →
      2 * R ≤ w → 2 * cosh R * (x * y) ≤ exp w * x ^ 2 := by
    intro x y w hxy hxyq hw
    have hE : exp (R / 2) ^ 4 ≤ exp w := by
      rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith)
    set E := exp (R / 2)
    have hy : y ^ 2 ≤ 5 * E * (x * y) := by nlinarith [mul_le_mul_of_nonneg_right hμ hxy.le]
    have hx2 : x * y ≤ 5 * E * x ^ 2 := by
      nlinarith [mul_self_nonneg (x * y), sq_nonneg x, sq_nonneg y]
    have := mul_le_mul_of_nonneg_right hν hxy.le
    have := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 2 * (E * E))
    have := mul_le_mul_of_nonneg_right hE (sq_nonneg x)
    have := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ E ^ 3 * x ^ 2)
    nlinarith [mul_nonneg (pow_nonneg (exp_pos (R / 2)).le 3) (sq_nonneg x)]
  rcases le_abs'.1 hu with hu' | hu'
  · have := key (x := v 1) (y := v 0) (w := -u) (by linarith [mul_comm (v 0) (v 1)])
      (by linarith [mul_comm (v 0) (v 1)]) (by linarith)
    nlinarith [mul_nonneg (exp_pos u).le (sq_nonneg (v 0))]
  · have := key (x := v 0) (y := v 1) (w := u) hp hq hu'
    nlinarith [mul_nonneg (exp_pos (-u)).le (sq_nonneg (v 1))]

/-- The move across a cuff, followed by a translation, takes the narrow interval into the wide
one. -/
theorem IsNarrow.gluing (hR : 0 < R) (h : IsNarrow R v) (u : ℝ) :
    IsWide R
      (((realTranslation u * gluingMove : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  refine ⟨mulVec_ne_zero _ h.1, ?_⟩
  have hp := h.mul_pos hR
  have hcoe : ((realTranslation u * gluingMove : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v =
      ![exp (u / 2) * exp (1 / 2) * v 1, -(exp (-(u / 2)) * exp (-(1 / 2)) * v 0)] := by
    ext i
    fin_cases i <;> simp [gluingMove, mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
  rw [hcoe, slopeForm, wideSlope]
  simp
  have : 0 ≤ cosh R := (cosh_pos R).le
  have : 0 ≤ exp (u / 2) * exp (1 / 2) * (exp (-(u / 2)) * exp (-(1 / 2))) := by positivity
  nlinarith [sq_nonneg (exp (u / 2) * exp (1 / 2) * v 1),
    sq_nonneg (exp (-(u / 2)) * exp (-(1 / 2)) * v 0), mul_nonneg ‹0 ≤ cosh R› (mul_nonneg
    ‹0 ≤ exp (u / 2) * exp (1 / 2) * (exp (-(u / 2)) * exp (-(1 / 2)))› hp.le)]

/-- The real part over the height of a point of the line of a matrix. -/
theorem re_div_im_smul_axisPoint (g : SL(2, ℝ)) (b : ℝ) :
    (g • axisPoint b).re / (g • axisPoint b).im =
      (g 0 0 * g 1 0 * exp b ^ 2 + g 0 1 * g 1 1) / exp b := by
  have hden : (g 1 0 * exp b) ^ 2 + g 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0 * exp b)]
    have h2 : g 1 0 * exp b = 0 := by nlinarith
    have hdet := g.2
    rw [det_fin_two, h1, (mul_eq_zero.1 h2).resolve_right (exp_ne_zero b)] at hdet
    simp at hdet
  have hw : ((g • axisPoint b : ℍ) : ℂ) =
      (g 0 0 * ⟨0, exp b⟩ + g 0 1) / (g 1 0 * ⟨0, exp b⟩ + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [axisPoint]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, hw]
  have him : (g 1 0 * exp b) * (g 1 0 * exp b) + g 1 1 * g 1 1 ≠ 0 := by
    simpa [sq] using hden
  simp [-Complex.ofReal_exp, Complex.div_re, Complex.div_im, Complex.normSq]
  rw [← add_div, ← sub_div, div_div_div_cancel_right₀ (by simpa [add_comm, sq] using him)]
  congr 1
  · ring
  · linear_combination exp b * hdet

/-- A point is at least as far from the axis as its real part over its height says. -/
theorem abs_re_div_im_le_cosh_dist (z : ℍ) (u : ℝ) :
    |z.re / z.im| ≤ cosh (dist (axisPoint u) z) := by
  have hz := z.im_pos
  have hu := exp_pos u
  rw [UpperHalfPlane.cosh_dist', axisPoint_re, axisPoint_im, zero_sub, neg_sq,
    abs_div, abs_of_pos hz, div_le_div_iff₀ hz (by positivity)]
  nlinarith [sq_nonneg (|z.re| - exp u), sq_abs z.re, sq_nonneg z.im]

/-- A line whose ends have products of the entries `a b c d` at least `m ^ 2` is far from the
axis. -/
theorem two_mul_le_re_div_im (g : SL(2, ℝ)) (b : ℝ) {m : ℝ}
    (h : m ^ 2 ≤ g 0 0 * g 0 1 * g 1 0 * g 1 1) :
    2 * |m| ≤ |(g • axisPoint b).re / (g • axisPoint b).im| := by
  rw [re_div_im_smul_axisPoint, abs_div, abs_of_pos (exp_pos b), le_div_iff₀ (exp_pos b)]
  refine abs_le_of_sq_le_sq' (a := 2 * |m| * exp b) ?_ (abs_nonneg _) |>.2
  rw [sq_abs]
  nlinarith [sq_nonneg (g 0 0 * g 1 0 * exp b ^ 2 - g 0 1 * g 1 1), sq_abs m,
    mul_le_mul_of_nonneg_right h (sq_nonneg (exp b))]

end SurfaceSubgroups
