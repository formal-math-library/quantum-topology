import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# The gauge of a cut on the unit circle

For unit complex numbers with positive real part the squared distance `d` to one lies between `v²`
and `2 v²` for the imaginary part `v`, and with `v` it increases at least like `v²`, while `v / d²`
falls at least like a quarter of `1 / v³` and `1 / d` at most like `2 / v²`. These are the
estimates by which the suture function of a thin cut is monotone across the rim.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {z z₁ z₂ : ℂ}

/-- On the unit circle the squared distance to one is `2 (1 - re)`. -/
theorem normSq_sub_one_eq (hz : ‖z‖ = 1) : Complex.normSq (z - 1) = 2 * (1 - z.re) := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith [h]

/-- It is at least the square of the imaginary part. -/
theorem sq_im_le_normSq_sub_one (z : ℂ) : z.im ^ 2 ≤ Complex.normSq (z - 1) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith [mul_self_nonneg (z.re - 1)]

/-- For positive real part it is at most twice that square. -/
theorem normSq_sub_one_le_two_mul (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    Complex.normSq (z - 1) ≤ 2 * z.im ^ 2 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [normSq_sub_one_eq hz]
  nlinarith

/-- For positive real parts it increases with the imaginary part at least like the square. -/
theorem sq_im_sub_le_normSq_sub (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (r₁ : 0 < z₁.re) (r₂ : 0 < z₂.re)
    (hv : |z₁.im| ≤ |z₂.im|) :
    z₂.im ^ 2 - z₁.im ^ 2 ≤ Complex.normSq (z₂ - 1) - Complex.normSq (z₁ - 1) := by
  have e₁ : z₁.re * z₁.re + z₁.im * z₁.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₁, one_pow]
  have e₂ : z₂.re * z₂.re + z₂.im * z₂.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₂, one_pow]
  have hsq : z₁.im ^ 2 ≤ z₂.im ^ 2 := sq_le_sq.2 hv
  rw [normSq_sub_one_eq h₁, normSq_sub_one_eq h₂]
  have h3 : (z₁.re - z₂.re) * (z₁.re + z₂.re) = z₂.im ^ 2 - z₁.im ^ 2 := by linarith
  have h4 : 0 ≤ z₁.re - z₂.re := by
    by_contra hc
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show z₁.re + z₂.re ≤ 2 by nlinarith) h4]

/-- The square of the imaginary part over the gauge is a quarter of `(1 + re)²`. -/
theorem im_div_gauge_sq_eq (hz : ‖z‖ = 1) (hv : z.im ≠ 0) :
    |z.im| / Complex.normSq (z - 1) ^ 2 = (1 + z.re) ^ 2 / (4 * |z.im| ^ 3) := by
  have e : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hpos : 0 < Complex.normSq (z - 1) :=
    lt_of_lt_of_le (by positivity) (sq_im_le_normSq_sub_one z)
  have ha : 0 < |z.im| := abs_pos.2 hv
  have hkey : Complex.normSq (z - 1) * (1 + z.re) = 2 * |z.im| ^ 2 := by
    rw [normSq_sub_one_eq hz, sq_abs]
    nlinarith
  field_simp
  nlinarith [congrArg (· ^ 2) hkey]

/-- With the imaginary part `v / d²` falls at least like a quarter of `1 / v³`. -/
theorem inv_cube_sub_le_im_div_gauge_sq (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (r₁ : 0 < z₁.re)
    (r₂ : 0 < z₂.re) (v₁ : z₁.im ≠ 0) (hv : |z₁.im| ≤ |z₂.im|) :
    (1 / |z₁.im| ^ 3 - 1 / |z₂.im| ^ 3) / 4 ≤
      |z₁.im| / Complex.normSq (z₁ - 1) ^ 2 - |z₂.im| / Complex.normSq (z₂ - 1) ^ 2 := by
  have ha₁ : 0 < |z₁.im| := abs_pos.2 v₁
  have ha₂ : 0 < |z₂.im| := ha₁.trans_le hv
  rw [im_div_gauge_sq_eq h₁ v₁, im_div_gauge_sq_eq h₂ (abs_pos.1 ha₂)]
  have hre : z₂.re ≤ z₁.re := by
    have := sq_im_sub_le_normSq_sub h₁ h₂ r₁ r₂ hv
    rw [normSq_sub_one_eq h₁, normSq_sub_one_eq h₂] at this
    nlinarith [sq_le_sq.2 hv]
  have hA : 0 ≤ 1 / |z₁.im| ^ 3 - 1 / |z₂.im| ^ 3 :=
    sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha₁.le hv 3))
  have hsq : (1 + z₂.re) ^ 2 ≤ (1 + z₁.re) ^ 2 := by nlinarith
  have h1 : 1 ≤ (1 + z₂.re) ^ 2 := by nlinarith
  have hB : 0 < 1 / |z₁.im| ^ 3 := by positivity
  calc (1 / |z₁.im| ^ 3 - 1 / |z₂.im| ^ 3) / 4
      ≤ (1 + z₂.re) ^ 2 * ((1 / |z₁.im| ^ 3 - 1 / |z₂.im| ^ 3) / 4) :=
        le_mul_of_one_le_left (by positivity) h1
    _ ≤ (1 + z₁.re) ^ 2 * (1 / |z₁.im| ^ 3 / 4) - (1 + z₂.re) ^ 2 * (1 / |z₂.im| ^ 3 / 4) := by
        nlinarith
    _ = _ := by ring

/-- With the imaginary part `1 / d` falls at most like `2 / v²`, for small `v`. -/
theorem inv_gauge_sub_le (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (r₁ : 1 / 2 ≤ z₁.re)
    (r₂ : 1 / 2 ≤ z₂.re) (v₁ : z₁.im ≠ 0) (hv : |z₁.im| ≤ |z₂.im|) :
    1 / Complex.normSq (z₁ - 1) - 1 / Complex.normSq (z₂ - 1) ≤
      2 * (1 / |z₁.im| ^ 2 - 1 / |z₂.im| ^ 2) := by
  have ha₁ : 0 < |z₁.im| := abs_pos.2 v₁
  have ha₂ : 0 < |z₂.im| := ha₁.trans_le hv
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → z.im ≠ 0 →
      1 / Complex.normSq (z - 1) = (1 + z.re) / 2 * (1 / |z.im| ^ 2) := fun z hz hv => by
    have e : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    have hpos : 0 < Complex.normSq (z - 1) :=
      lt_of_lt_of_le (by positivity) (sq_im_le_normSq_sub_one z)
    have : 0 < |z.im| := abs_pos.2 hv
    field_simp
    rw [normSq_sub_one_eq hz, sq_abs]
    linarith [show (1 - z.re) * (1 + z.re) = z.im ^ 2 by linarith]
  rw [hinv z₁ h₁ v₁, hinv z₂ h₂ (abs_pos.1 ha₂)]
  set A := 1 / |z₁.im| ^ 2 with hA
  set B := 1 / |z₂.im| ^ 2 with hB
  have hBA : B ≤ A :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha₁.le hv 2)
  have hd : z₁.re - z₂.re ≤ z₂.im ^ 2 - z₁.im ^ 2 := by
    have e₁ : z₁.re * z₁.re + z₁.im * z₁.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₁, one_pow]
    have e₂ : z₂.re * z₂.re + z₂.im * z₂.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₂, one_pow]
    nlinarith [sq_le_sq.2 hv]
  have hfrac : (z₂.im ^ 2 - z₁.im ^ 2) * B ≤ A - B := by
    rw [hA, hB, sq_abs, sq_abs]
    have hz₁ : 0 < z₁.im ^ 2 := by positivity
    have hz₂ : 0 < z₂.im ^ 2 := hz₁.trans_le (sq_le_sq.2 hv)
    have hle : z₁.im ^ 2 ≤ 1 := by
      nlinarith [show z₁.re * z₁.re + z₁.im * z₁.im = 1 by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₁, one_pow]]
    rw [div_sub_div _ _ hz₁.ne' hz₂.ne', mul_one_div, div_le_div_iff₀ hz₂ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle
      (mul_nonneg (sub_nonneg.2 (sq_le_sq.2 hv)) hz₂.le)]
  have hre1 : z₁.re ≤ 1 := by
    nlinarith [show z₁.re * z₁.re + z₁.im * z₁.im = 1 by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h₁, one_pow]]
  have hB0 : 0 < B := by positivity
  nlinarith

end Canon.Sutured

end
