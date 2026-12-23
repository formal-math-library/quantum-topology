/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.WPClosedGeodesic
import Canon.Teichmuller.TwistCoordinate
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Semicircles, radial arcs and Möbius maps on the boundary

The semicircle over the interval between two real numbers `u`, `v` is the zero set of
`lineForm u v`.  A Möbius map carries it to the semicircle over the images of `u` and `v`.  The
radial arc at height `R` meets it at the point with real part `(R² + uv)/(u + v)`.

## Main definitions and statements

* `Teichmuller.lineForm`, `Teichmuller.boundaryMob`: semicircles and the action on the real line.
* `Teichmuller.lineForm_smul`: semicircles go to semicircles.
* `Teichmuller.boost`: the translation along the unit circle.
* `Teichmuller.radial_end_eq`: the isometries that continue a radial arc.
-/

open UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The function whose zero set is the semicircle with ends `u` and `v`. -/
def lineForm (u v : ℝ) (z : ℍ) : ℝ :=
  z.re ^ 2 + z.im ^ 2 - (u + v) * z.re + u * v

/-- The action of a matrix on the real line, away from its pole. -/
def boundaryMob (g : SL(2, ℝ)) (u : ℝ) : ℝ :=
  (g 0 0 * u + g 0 1) / (g 1 0 * u + g 1 1)

/-- The squared modulus of the denominator of a Möbius map. -/
theorem denom_sq_pos (g : SL(2, ℝ)) (z : ℍ) :
    0 < (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
  have h := (g • z).im_pos
  rw [sl2_smul_im] at h
  rcases (div_pos_iff.1 h) with h' | h'
  · exact h'.2
  · exact absurd h'.1 z.im_pos.not_gt

/-- The real part of a moved point. -/
theorem re_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re =
      (g 0 0 * g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * z.re +
        g 0 1 * g 1 1) / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h := re_div_im_smul g z
  have hD := (denom_sq_pos g z).ne'
  rw [sl2_smul_im, div_eq_iff (div_ne_zero z.im_ne_zero hD)] at h
  rw [h]
  field_simp
  ring

/-- The squared modulus of a moved point. -/
theorem normSq_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re ^ 2 + (g • z).im ^ 2 =
      (g 0 0 ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * g 0 0 * g 0 1 * z.re + g 0 1 ^ 2) /
        ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h := congrArg Complex.normSq (sl2_smul_coe g z)
  rw [Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
  ring_nf at h ⊢
  linear_combination h

/-- **Semicircles go to semicircles.** -/
theorem lineForm_smul (g : SL(2, ℝ)) {u v : ℝ} (hu : g 1 0 * u + g 1 1 ≠ 0)
    (hv : g 1 0 * v + g 1 1 ≠ 0) (z : ℍ) :
    lineForm (boundaryMob g u) (boundaryMob g v) (g • z) *
        (((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) *
          ((g 1 0 * u + g 1 1) * (g 1 0 * v + g 1 1))) =
      lineForm u v z := by
  have key : ∀ n m A B D P Q : ℝ, D ≠ 0 → P ≠ 0 → Q ≠ 0 →
      (n / D - (A / P + B / Q) * (m / D) + A / P * (B / Q)) * (D * (P * Q)) =
        n * P * Q - m * (A * Q + B * P) + A * B * D := fun n m A B D P Q hD hP hQ => by
    field_simp
  simp only [lineForm, boundaryMob]
  rw [normSq_smul_eq, re_smul_eq, key _ _ _ _ _ _ _ (denom_sq_pos g z).ne' hu hv]
  linear_combination (z.re ^ 2 + z.im ^ 2 - (u + v) * z.re + u * v) *
    (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * sl2_det g

/-- The coordinates of a radial point. -/
theorem radialPoint_coords (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s).re = R * Real.tanh s ∧ (radialPoint R s).im = R / Real.cosh s :=
  ⟨by rw [Real.tanh_eq_sinh_div_cosh]; rfl, rfl⟩

/-- A radial point lies on its circle. -/
theorem radialPoint_normSq (R : {R : ℝ // 0 < R}) (s : ℝ) :
    (radialPoint R s).re ^ 2 + (radialPoint R s).im ^ 2 = (R : ℝ) ^ 2 := by
  rw [(radialPoint_coords R s).1, (radialPoint_coords R s).2, Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos s).ne'
  field_simp
  linear_combination -(R : ℝ) ^ 2 * Real.cosh_sq s

/-- Positive parameters are on the right. -/
theorem radialPoint_re_pos (R : {R : ℝ // 0 < R}) {s : ℝ} (hs : 0 < s) :
    0 < (radialPoint R s).re ∧ (radialPoint R s).re < R := by
  rw [(radialPoint_coords R s).1]
  exact ⟨mul_pos R.2 ((by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hs) (Real.cosh_pos s))),
    mul_lt_of_lt_one_right R.2 (Real.tanh_lt_one s)⟩

/-- The real part increases along a radial arc. -/
theorem radialPoint_re_lt_iff (R : {R : ℝ // 0 < R}) {s s' : ℝ} :
    (radialPoint R s).re < (radialPoint R s').re ↔ s < s' := by
  rw [(radialPoint_coords R s).1, (radialPoint_coords R s').1, mul_lt_mul_iff_right₀ R.2,
    ← Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩
      ⟨Real.neg_one_lt_tanh s', Real.tanh_lt_one s'⟩, Real.artanh_tanh, Real.artanh_tanh]

/-- The points on the right of a circle about the origin are radial points. -/
theorem exists_radialPoint_eq_of_re {R : {R : ℝ // 0 < R}} {z : ℍ} (hz : 0 < z.re)
    (h : z.re ^ 2 + z.im ^ 2 = (R : ℝ) ^ 2) : ∃ s, 0 < s ∧ radialPoint R s = z := by
  have hlt : z.re < R := by
    nlinarith [z.im_pos, R.2, mul_pos z.im_pos z.im_pos]
  have hI : z.re / R ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) (div_pos hz R.2), (div_lt_one R.2).2 hlt⟩
  refine ⟨Real.artanh (z.re / R), Real.artanh_pos ⟨div_pos hz R.2, hI.2⟩, ?_⟩
  have hre : (radialPoint R (Real.artanh (z.re / R))).re = z.re := by
    rw [(radialPoint_coords R _).1, Real.tanh_artanh hI, mul_div_cancel₀ _ R.2.ne']
  have him : (radialPoint R (Real.artanh (z.re / R))).im = z.im := by
    have := radialPoint_normSq R (Real.artanh (z.re / R))
    rw [hre, ← h] at this
    nlinarith [(radialPoint R (Real.artanh (z.re / R))).im_pos, z.im_pos]
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-- The values of a semicircle along a radial arc. -/
theorem lineForm_radialPoint (u v : ℝ) (R : {R : ℝ // 0 < R}) (s : ℝ) :
    lineForm u v (radialPoint R s) =
      (R : ℝ) ^ 2 + u * v - (u + v) * (radialPoint R s).re := by
  rw [lineForm, radialPoint_normSq]
  ring

/-- A semicircle with positive ends that meets a radial arc separates its two ends. -/
theorem between_of_lineForm_eq_zero {u v : ℝ} (hu : 0 < u) (huv : u < v) {R : {R : ℝ // 0 < R}}
    {s : ℝ} (hs : 0 < s) (h : lineForm u v (radialPoint R s) = 0) : u < R ∧ (R : ℝ) < v := by
  rw [lineForm_radialPoint] at h
  obtain ⟨-, hlt⟩ := radialPoint_re_pos R hs
  have : ((R : ℝ) - u) * (R - v) < 0 := by nlinarith
  rcases mul_neg_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A semicircle whose ends separate `R` from the origin meets the radial arc. -/
theorem exists_radialPoint_of_between {u v : ℝ} (hu : 0 < u) {R : {R : ℝ // 0 < R}} (huR : u < R)
    (hRv : (R : ℝ) < v) :
    ∃ s, 0 < s ∧ lineForm u v (radialPoint R s) = 0 ∧
      (radialPoint R s).re = ((R : ℝ) ^ 2 + u * v) / (u + v) := by
  have huv : 0 < u + v := by linarith [R.2]
  have hv : 0 < v := by linarith [R.2]
  set x := ((R : ℝ) ^ 2 + u * v) / (u + v)
  have hx : 0 < x := div_pos (by nlinarith [R.2, mul_pos hu hv]) huv
  have hxR : x < R := by
    rw [div_lt_iff₀ huv]
    nlinarith [mul_pos (sub_pos.2 huR) (sub_pos.2 hRv)]
  have hy : 0 < (R : ℝ) ^ 2 - x ^ 2 := by nlinarith
  obtain ⟨s, hs, he⟩ := exists_radialPoint_eq_of_re (R := R)
    (z := UpperHalfPlane.mk ⟨x, √((R : ℝ) ^ 2 - x ^ 2)⟩ (Real.sqrt_pos.2 hy)) hx (by
      show x ^ 2 + √((R : ℝ) ^ 2 - x ^ 2) ^ 2 = _
      rw [Real.sq_sqrt hy.le]
      ring)
  have hre : (radialPoint R s).re = x := by rw [he]; rfl
  refine ⟨s, hs, ?_, hre⟩
  rw [lineForm_radialPoint, hre, mul_div_cancel₀ _ huv.ne', sub_self]

/-- The comparison of the crossings of two semicircles with one radial arc. -/
theorem crossing_sub_crossing (R u v z₁ z₂ : ℝ) (h : R ^ 2 = z₁ * z₂) :
    (R ^ 2 + u * v) * (z₁ + z₂) - 2 * R ^ 2 * (u + v) =
      z₁ * (v - z₂) * (u - z₂) + z₂ * (v - z₁) * (u - z₁) := by
  rw [h]
  ring

/-- The crossing of a semicircle enclosing `[z₁, z₂]` comes first. -/
theorem crossing_lt_of_encloses {R u v z₁ z₂ : ℝ} (h : R ^ 2 = z₁ * z₂) (hu : 0 < u)
    (hu1 : u < z₁) (h12 : z₁ ≤ z₂) (hv : z₂ < v) :
    (R ^ 2 + u * v) / (u + v) < 2 * R ^ 2 / (z₁ + z₂) := by
  have e := crossing_sub_crossing R u v z₁ z₂ h
  have h1 : z₁ * (v - z₂) * (u - z₂) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.2 hv)) (by linarith)
  have h2 : z₂ * (v - z₁) * (u - z₁) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The crossing of an enclosed semicircle comes later. -/
theorem lt_crossing_of_enclosed {R u v z₁ z₂ : ℝ} (h : R ^ 2 = z₁ * z₂) (hz : 0 < z₁)
    (hu : z₁ < u) (huv : u < v) (hv : v < z₂) :
    2 * R ^ 2 / (z₁ + z₂) < (R ^ 2 + u * v) / (u + v) := by
  have e := crossing_sub_crossing R u v z₁ z₂ h
  have h1 : 0 < z₁ * (v - z₂) * (u - z₂) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hz (by linarith)) (by linarith)
  have h2 : 0 < z₂ * (v - z₁) * (u - z₁) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The translation by `L` along the unit circle, towards `1`. -/
def boost (L : ℝ) : SL(2, ℝ) :=
  slMk (Real.cosh (L / 2)) (Real.sinh (L / 2)) (Real.sinh (L / 2)) (Real.cosh (L / 2))
    (by linear_combination Real.cosh_sq (L / 2))

/-- The translation carries the radial arc at height one along itself. -/
theorem boost_smul_radialPoint (L s : ℝ) :
    boost L • radialPoint ⟨1, one_pos⟩ s = radialPoint ⟨1, one_pos⟩ (L + s) := by
  have h1 := radialPoint_normSq ⟨1, one_pos⟩ s
  have e1 : Real.cosh L = Real.cosh (L / 2) ^ 2 + Real.sinh (L / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have e2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hD : (boost L 1 0 * (radialPoint ⟨1, one_pos⟩ s).re + boost L 1 1) ^ 2 +
      (boost L 1 0 * (radialPoint ⟨1, one_pos⟩ s).im) ^ 2 =
        Real.cosh (L + s) / Real.cosh s := by
    rw [(radialPoint_coords _ s).1, (radialPoint_coords _ s).2, Real.cosh_add,
      Real.tanh_eq_sinh_div_cosh, e1, e2]
    simp only [boost, coe_slMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have := (Real.cosh_pos s).ne'
    field_simp
    linear_combination Real.sinh (L / 2) ^ 2 * (-Real.cosh_sq s)
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (boost L • radialPoint ⟨1, one_pos⟩ s).re = (radialPoint ⟨1, one_pos⟩ (L + s)).re
    rw [re_smul_eq, hD, h1, (radialPoint_coords _ s).1, (radialPoint_coords _ (L + s)).1,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, e1, e2]
    simp only [boost, coe_slMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have := (Real.cosh_pos s).ne'
    have := (Real.cosh_pos (L + s)).ne'
    field_simp
    ring
  · show (boost L • radialPoint ⟨1, one_pos⟩ s).im = (radialPoint ⟨1, one_pos⟩ (L + s)).im
    rw [sl2_smul_im, hD, (radialPoint_coords _ s).2, (radialPoint_coords _ (L + s)).2]
    have := (Real.cosh_pos s).ne'
    have := (Real.cosh_pos (L + s)).ne'
    field_simp

/-- The isometry that continues the radial arc at height `R` after length `L`. -/
def radialFrame (R : {R : ℝ // 0 < R}) (L : ℝ) : SL(2, ℝ) :=
  dil (Real.log R / 2) * boost L

/-- It continues the radial arc. -/
theorem radialFrame_smul (R : {R : ℝ // 0 < R}) (L s : ℝ) :
    radialFrame R L • radialPoint ⟨1, one_pos⟩ s = radialPoint R (L + s) := by
  rw [radialFrame, mul_smul, boost_smul_radialPoint, dil_smul_radialPoint]
  congr 1
  refine Subtype.ext ?_
  show Real.exp (2 * (Real.log R / 2)) * 1 = R
  rw [mul_one, mul_div_cancel₀ _ two_ne_zero, Real.exp_log R.2]

/-- An isometry that fixes `i` and one further point of the unit circle fixes everything. -/
theorem smul_eq_of_fix {g : SL(2, ℝ)} {w : ℍ} (h1 : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (h2 : g • w = w) (hw : w ≠ UpperHalfPlane.I) (z : ℍ) : g • z = z := by
  have h : ∀ v : ℍ, g • v = v →
      (g 0 0 : ℂ) * v + g 0 1 = (v : ℂ) * ((g 1 0 : ℂ) * v + g 1 1) := fun v hv => by
    have e := sl2_smul_coe g v
    rw [hv, eq_div_iff] at e
    · exact e.symm
    · intro e'
      have := denom_sq_pos g v
      have hre := congrArg Complex.re e'
      have him := congrArg Complex.im e'
      simp at hre him
      rcases him with him | him
      · simp [him] at this hre
        simp [hre] at this
      · exact v.im_ne_zero him
  have e1 := h _ h1
  rw [UpperHalfPlane.coe_I] at e1
  have hb : g 0 1 = -g 1 0 := by simpa using congrArg Complex.re e1
  have ha : g 0 0 = g 1 1 := by simpa using congrArg Complex.im e1
  have e2 := h _ h2
  rw [hb, ha] at e2
  have hc : (g 1 0 : ℂ) * (((w : ℂ) - Complex.I) * ((w : ℂ) + Complex.I)) = 0 := by
    push_cast at e2
    linear_combination -e2 - (g 1 0 : ℂ) * Complex.I_mul_I
  rcases mul_eq_zero.1 hc with hc | hc
  · have hc' : g 1 0 = 0 := by exact_mod_cast hc
    rw [hc', neg_zero] at hb
    have hd := sl2_det g
    rw [hc', hb, ← ha] at hd
    apply UpperHalfPlane.ext
    rw [sl2_smul_coe, hc', hb, ← ha]
    have : g 0 0 ≠ 0 := fun e => by rw [e] at hd; norm_num at hd
    have : (g 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this
    push_cast
    rw [zero_mul, zero_add, add_zero, mul_div_assoc, mul_comm, div_mul_cancel₀ _ this]
  · rcases mul_eq_zero.1 hc with hc | hc
    · exact absurd (UpperHalfPlane.ext (by rw [sub_eq_zero] at hc; simpa using hc)) hw
    · exfalso
      have := congrArg Complex.im hc
      simp at this
      linarith [w.im_pos]

/-- **The end of a radial arc.** The isometries that continue a radial arc act alike. -/
theorem radial_end_eq {g : SL(2, ℝ)} {R : {R : ℝ // 0 < R}} {L : ℝ}
    (h : ∀ s, g • radialPoint ⟨1, one_pos⟩ s = radialPoint R (L + s)) (z : ℍ) :
    g • z = radialFrame R L • z := by
  have hI : radialPoint ⟨1, one_pos⟩ 0 = UpperHalfPlane.I := by
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · simp [radialPoint]
    · simp [radialPoint]
  have hfix : ∀ s, ((radialFrame R L)⁻¹ * g) • radialPoint ⟨1, one_pos⟩ s =
      radialPoint ⟨1, one_pos⟩ s := fun s => by
    rw [mul_smul, h, ← radialFrame_smul, inv_smul_smul]
  have := smul_eq_of_fix (hI ▸ hfix 0) (hfix 1) (fun e => by
    have := (radialPoint_re_pos ⟨1, one_pos⟩ one_pos).1
    rw [e, UpperHalfPlane.I_re] at this
    exact lt_irrefl _ this) z
  rwa [mul_smul, inv_smul_eq_iff] at this

/-- The squared modulus and both parameters of the frame. -/
theorem coe_radialFrame (R : {R : ℝ // 0 < R}) (L : ℝ) :
    (radialFrame R L : Matrix (Fin 2) (Fin 2) ℝ) =
      !![√R * Real.cosh (L / 2), √R * Real.sinh (L / 2);
        (√R)⁻¹ * Real.sinh (L / 2), (√R)⁻¹ * Real.cosh (L / 2)] := by
  rw [radialFrame, Matrix.SpecialLinearGroup.coe_mul, dil_apply, boost, coe_slMk, Real.exp_neg,
    Real.exp_half, Real.exp_log R.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The smaller end of the geodesic at the end of a radial arc. -/
def endLow (R : {R : ℝ // 0 < R}) (L : ℝ) : ℝ :=
  R * Real.sinh (L / 2) / Real.cosh (L / 2)

/-- The larger end of the geodesic at the end of a radial arc. -/
def endHigh (R : {R : ℝ // 0 < R}) (L : ℝ) : ℝ :=
  R * Real.cosh (L / 2) / Real.sinh (L / 2)

/-- **The geodesic at the end of a radial arc** is the semicircle over its two ends. -/
theorem lineForm_radialFrame_iff {R : {R : ℝ // 0 < R}} {L : ℝ} (hL : 0 < L) (w : ℍ) :
    lineForm (endLow R L) (endHigh R L) (radialFrame R L • w) = 0 ↔ w.re = 0 := by
  have hS : 0 < Real.sinh (L / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hC := Real.cosh_pos (L / 2)
  set g := radialFrame R L with hg
  set z := g • w with hz
  have hw : w = g⁻¹ • z := (inv_smul_smul g w).symm
  have hσ : √(R : ℝ) ^ 2 = R := Real.sq_sqrt R.2.le
  have hσ0 : √(R : ℝ) ≠ 0 := (Real.sqrt_pos.2 R.2).ne'
  have hD := denom_sq_pos g⁻¹ z
  set D := ((g⁻¹) 1 0 * z.re + (g⁻¹) 1 1) ^ 2 + ((g⁻¹) 1 0 * z.im) ^ 2
  have key : w.re = -(Real.sinh (L / 2) * Real.cosh (L / 2) / R) *
      lineForm (endLow R L) (endHigh R L) z / D := by
    conv_lhs => rw [hw, re_smul_eq]
    congr 1
    rw [Matrix.SpecialLinearGroup.coe_inv, hg, coe_radialFrame, Matrix.adjugate_fin_two,
      lineForm, endLow, endHigh]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    generalize √(R : ℝ) = σ at hσ hσ0 ⊢
    rw [← hσ]
    field_simp
    ring
  rw [key, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, div_eq_zero_iff, mul_eq_zero]
  simp [hS.ne', hC.ne', R.2.ne', hD.ne']

/-- The ends are ordered and have geometric mean `R`. -/
theorem end_facts (R : {R : ℝ // 0 < R}) {L : ℝ} (hL : 0 < L) :
    0 < endLow R L ∧ endLow R L < endHigh R L ∧ (R : ℝ) ^ 2 = endLow R L * endHigh R L ∧
      (radialPoint R L).re = 2 * (R : ℝ) ^ 2 / (endLow R L + endHigh R L) := by
  have hS : 0 < Real.sinh (L / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hC := Real.cosh_pos (L / 2)
  have hSC := Real.sinh_lt_cosh (L / 2)
  have e1 : Real.cosh L = Real.cosh (L / 2) ^ 2 + Real.sinh (L / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have e2 : Real.sinh L = 2 * Real.sinh (L / 2) * Real.cosh (L / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have := R.2.ne'
  simp only [endLow, endHigh]
  refine ⟨div_pos (mul_pos R.2 hS) hC, ?_, by field_simp, ?_⟩
  · rw [div_lt_div_iff₀ hC hS, mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) R.2
  · rw [(radialPoint_coords R L).1, Real.tanh_eq_sinh_div_cosh, e1, e2]
    have : Real.cosh (L / 2) ^ 2 + Real.sinh (L / 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- The radial arcs are continuous. -/
theorem continuous_radialPoint (R : {R : ℝ // 0 < R}) : Continuous (radialPoint R) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have : (UpperHalfPlane.coe ∘ radialPoint R) = fun s : ℝ =>
      ((R * (Real.sinh s / Real.cosh s) : ℝ) : ℂ) + ((R / Real.cosh s : ℝ) : ℂ) * Complex.I := by
    funext s
    exact Complex.ext (by simp [radialPoint, -Complex.ofReal_div, -Complex.ofReal_mul])
      (by simp [radialPoint, -Complex.ofReal_div, -Complex.ofReal_mul])
  rw [this]
  fun_prop (disch := intro s; exact (Real.cosh_pos s).ne')

end Teichmuller
