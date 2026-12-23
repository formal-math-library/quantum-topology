/-
The entries of the matrices that carry the standard frame to secant directions.
-/
import Canon.Lemmas.Teichmuller.SecantLift

/-!
# The entries of frames of secants

A matrix that carries `i` with the upward direction to the direction at `z` of the geodesic to
`w` has a nonzero lower left entry unless this direction is straight up and a nonzero lower right
entry unless it is straight down.  So one of these entries does not vanish while `w` stays lower,
or higher, than `z`, and both do not while `w` stays to the right of `z`.  When `w` runs up into
the cusp at infinity, the two coordinates of the cusp at infinity and of a second cusp relate
these entries by the sign of the lower left entry of the change of coordinates.

## Main statements

* `Teichmuller.CarriesFrame.secant_ne_zero_of_im_lt`, `secant_ne_zero_of_lt_im`: one entry.
* `Teichmuller.CarriesFrame.secant_mul_pos_of_re_lt`: the product of the two entries.
* `Teichmuller.exists_secant_corner`: the change of the coordinate at a high target.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

variable {G : SL(2, ℝ)} {z w : ℍ} {d : ℂ}

/-- The direction to which a matrix carries the upward direction at `i`, by its lower entries. -/
theorem CarriesFrame.exists_re_im
    (h : CarriesFrame G UpperHalfPlane.I Complex.I z d) :
    ∃ c : ℝ, 0 < c ∧ d.re = c * (2 * (G 1 0 * G 1 1)) ∧
      d.im = c * (G 1 1 ^ 2 - G 1 0 ^ 2) := by
  obtain ⟨-, μ, hμ, hd⟩ := h
  rw [UpperHalfPlane.coe_I] at hd
  have hdet := sl2_det G
  generalize G 1 0 = a at hd hdet ⊢
  generalize G 1 1 = b at hd hdet ⊢
  have hn : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · have : b ≠ 0 := by rintro rfl; simp at hdet
      positivity
    · positivity
  refine ⟨1 / (μ * (a ^ 2 + b ^ 2) ^ 2), by positivity, ?_⟩
  have hre := congrArg Complex.re hd
  have him := congrArg Complex.im hd
  simp [pow_two] at hre him
  field_simp
  constructor
  · linear_combination (-(b * b - a * a)) * hre - 2 * a * b * him
  · linear_combination (2 * a * b) * hre - (b * b - a * a) * him

/-- Towards a lower point the lower left entry does not vanish. -/
theorem CarriesFrame.secant_ne_zero_of_im_lt
    (h : CarriesFrame G UpperHalfPlane.I Complex.I z (secantDir z w)) (hwz : w.im < z.im) :
    G 1 0 ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hre, him⟩ := h.exists_re_im
  rw [secantDir_re, h0] at hre
  rw [secantDir_im, h0] at him
  simp [z.im_pos.ne', sub_eq_zero] at hre
  rw [hre] at him
  have := sq_nonneg (G 1 1)
  nlinarith [w.im_pos]

/-- Towards a higher point the lower right entry does not vanish. -/
theorem CarriesFrame.secant_ne_zero_of_lt_im
    (h : CarriesFrame G UpperHalfPlane.I Complex.I z (secantDir z w)) (hzw : z.im < w.im) :
    G 1 1 ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hre, him⟩ := h.exists_re_im
  rw [secantDir_im, h0] at him
  have := sq_nonneg (G 1 0)
  nlinarith [z.im_pos, sq_nonneg (w.re - z.re)]

/-- Towards a point to the right the two lower entries have the same sign. -/
theorem CarriesFrame.secant_mul_pos_of_re_lt
    (h : CarriesFrame G UpperHalfPlane.I Complex.I z (secantDir z w)) (hzw : z.re < w.re) :
    0 < G 1 0 * G 1 1 := by
  obtain ⟨c, hc, hre, -⟩ := h.exists_re_im
  rw [secantDir_re] at hre
  have : 0 < z.im * (w.re - z.re) := mul_pos z.im_pos (sub_pos.2 hzw)
  nlinarith

/-- The matrix of a secant has the target straight above `i`. -/
theorem CarriesFrame.inv_smul_secant
    (h : CarriesFrame G UpperHalfPlane.I Complex.I z (secantDir z w)) :
    (G⁻¹ • w).re = 0 ∧ 1 < (G⁻¹ • w).im := by
  have hz : G⁻¹ • z = UpperHalfPlane.I := h.inv.1
  obtain ⟨-, μ, hμ, h1⟩ := h.inv
  obtain ⟨-, ν, hν, h2⟩ := carriesFrame_secantDir G⁻¹ z w
  rw [hz] at h2
  have hne : ((G⁻¹ 1 0 : ℝ) * (z : ℂ) + (G⁻¹ 1 1 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sl2_denom_ne_zero _ _)
  have h3 : (μ : ℂ) * Complex.I = ν * secantDir UpperHalfPlane.I (G⁻¹ • w) :=
    mul_left_cancel₀ hne (by linear_combination h2 - h1)
  generalize G⁻¹ • w = u at h3 ⊢
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp [secantDir_re, secantDir_im, hν.ne'] at hre him
  refine ⟨hre, ?_⟩
  rw [hre] at him
  by_contra h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hν.le
    (sub_nonpos.2 (show u.im ^ 2 ≤ 1 by nlinarith [u.im_pos, not_lt.1 h]))]

/-- The sign in the corner, in real numbers: a small `r` does not change the sign of `a s`. -/
theorem corner_sign {a b p q r s u L T : ℝ} (ha : a ≠ 0) (hu : 1 < u)
    (hdet : p * s - q * r = 1) (hs : |s| ≤ T) (hq : |q| ≤ L * T) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hw : ((a ^ 2 * L + |b * a|) * T / a ^ 2) ^ 2 < u / (s ^ 2 + (r * u) ^ 2)) :
    0 < a * s * (a * p + b * r) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have h3 : a * s * (a * p + b * r) = a ^ 2 + r * (a ^ 2 * q + b * a * s) := by
    linear_combination a ^ 2 * hdet
  rcases eq_or_ne r 0 with rfl | hr
  · rw [h3]
    simpa using ha2
  set M := (a ^ 2 * L + |b * a|) * T / a ^ 2 with hM
  have hru : 0 < (r * u) ^ 2 := by
    have := mul_ne_zero hr (zero_lt_one.trans hu).ne'
    positivity
  have h1 : u / (s ^ 2 + (r * u) ^ 2) ≤ u / (r * u) ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) hru (le_add_of_nonneg_left (sq_nonneg s))
  have h2 : u / (r * u) ^ 2 = 1 / (r ^ 2 * u) := by
    have := (zero_lt_one.trans hu).ne'
    field_simp
  have h4 : M ^ 2 * (r ^ 2 * u) < 1 := by
    have hlt := hw.trans_le (h1.trans h2.le)
    rwa [lt_div_iff₀ (by positivity)] at hlt
  have h5 : M * |r| < 1 := by
    refine (pow_lt_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg r)) (sub_pos.2 hu).le]
  have h6 : |a ^ 2 * q + b * a * s| ≤ a ^ 2 * M := by
    rw [hM, mul_div_cancel₀ _ ha2.ne', add_mul, mul_assoc (a ^ 2)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos ha2]
      exact mul_le_mul_of_nonneg_left hq ha2.le
    · rw [abs_mul (b * a)]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have h7 : |r * (a ^ 2 * q + b * a * s)| < a ^ 2 := by
    rw [abs_mul]
    calc |r| * |a ^ 2 * q + b * a * s| ≤ |r| * (a ^ 2 * M) :=
          mul_le_mul_of_nonneg_left h6 (abs_nonneg r)
      _ = a ^ 2 * (M * |r|) := by ring
      _ < a ^ 2 := mul_lt_of_lt_one_right ha2 h5
  rw [h3]
  linarith [(abs_lt.1 h7).1]

/-- **The change of the coordinate at a high target.**  For a fixed origin `z` and a change of
coordinates `A` with nonzero lower left entry, the lower left entry of the frame of the secant to
a high enough target has in the new coordinate the sign of the product of the lower left entry of
`A` and the lower right entry of the frame. -/
theorem exists_secant_corner {A : SL(2, ℝ)} (hA : A 1 0 ≠ 0) (z : ℍ) :
    ∃ B : ℝ, ∀ (K : SL(2, ℝ)) (w : ℍ),
      CarriesFrame K UpperHalfPlane.I Complex.I z (secantDir z w) → B < w.im →
        0 < A 1 0 * K 1 1 * (A * K) 1 0 := by
  refine ⟨((A 1 0 ^ 2 * (Complex.normSq (z : ℂ) + 1) + |A 1 1 * A 1 0|) * (1 + 1 / z.im) /
    A 1 0 ^ 2) ^ 2, fun K w hK hw => ?_⟩
  obtain ⟨hre, him⟩ := hK.inv_smul_secant
  have hzK : K • UpperHalfPlane.I = z := hK.1
  have hz : z.im = 1 / (K 1 1 ^ 2 + K 1 0 ^ 2) := by
    rw [← hzK, sl2_smul_im]
    simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have hyi : 1 / z.im = K 1 1 ^ 2 + K 1 0 ^ 2 := by rw [hz, one_div_one_div]
  have hn : Complex.normSq (z : ℂ) * (K 1 1 ^ 2 + K 1 0 ^ 2) = K 0 1 ^ 2 + K 0 0 ^ 2 := by
    have e := sl2_smul_coe K UpperHalfPlane.I
    rw [hzK, eq_div_iff (sl2_denom_ne_zero _ _)] at e
    have := congrArg Complex.normSq e
    rw [map_mul, UpperHalfPlane.coe_I] at this
    simpa [Complex.normSq_apply, pow_two] using this
  have hN := Complex.normSq_nonneg (z : ℂ)
  have hy : 0 ≤ 1 / z.im := one_div_nonneg.2 z.im_pos.le
  have hAK : (A * K) 1 0 = A 1 0 * K 0 0 + A 1 1 * K 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hAK]
  rw [← smul_inv_smul K w, sl2_smul_im, hre] at hw
  simp only [mul_zero, zero_add] at hw
  refine corner_sign hA him (sl2_det K) ?_ ?_ (by positivity) (by positivity) hw
  · nlinarith [sq_abs (K 1 1), sq_nonneg (|K 1 1| - 1), sq_nonneg (K 1 0)]
  · nlinarith [sq_abs (K 0 1), sq_nonneg (|K 0 1| - 1), sq_nonneg (K 0 0), mul_nonneg hN hy]

end Teichmuller
