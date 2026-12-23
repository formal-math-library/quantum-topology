/-
The torus chart of real projective three-space in the coordinates of the tube.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Tube
import Canon.Lemmas.Skein.ProjectiveSpace.TorusChart
import Canon.Lemmas.Skein.ProjectiveSpace.CircleSqrt
import Canon.Lemmas.Skein.ProjectiveSpace.CoreBand

/-!
# The torus chart in the coordinates of the tube

The negative levels of the torus chart `Skein.RP3.torusChart` of real projective three-space fill
the open solid torus `|w| < |z|` without its core, which the tube `Skein.RP3.tube` covers.  In the
coordinates of the tube the level `t < 0` is the cylinder of radius `-1 / t` about the first axis,
and the band around the core is a strip in the plane of the first two axes.

The computation behind both is the half-angle formula: the point `[cos θ · a, sin θ · b]` is the
point `[(1 + √(1 + r²)) · a, r · b]` when `tan θ = r / (1 + √(1 + r²))`, that is, when
`tan (2 θ) = r`.

## Main results

* `Skein.RP3.torusChart_mem_openSolidA_iff`: the torus chart at the level `t` lies in the open
  solid torus exactly when `t` is negative.
* `Skein.RP3.torusChart_eq_tube`, `Skein.RP3.torusChart_down_eq_tube`: the torus chart at a
  negative level in the coordinates of the tube.
* `Skein.RP3.coreBand_eq_tube`: the band around the core in the coordinates of the tube.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### The open solid torus -/

/-- The cosine of twice the colatitude of the level `t` is `-t / √(1 + t²)`. -/
theorem cos_two_mul_angle (t : ℝ) : Real.cos (2 * angle t) = -(t / √(1 + t ^ 2)) := by
  have h : 2 * angle t = Real.arctan t + Real.pi / 2 := by
    unfold angle
    ring
  rw [h, Real.cos_add_pi_div_two, Real.sin_arctan]

/-- The point `[cos θ · a, sin θ · b]` with `θ` the colatitude of the level `t` lies in the open
solid torus `|w| < |z|` exactly when `t` is negative. -/
theorem point_torusVec_angle_mem_openSolidA_iff (t : ℝ) (a b : Circle) :
    point (torusVec (angle t) a b) ∈ openSolidA ↔ t < 0 := by
  rw [point_mem_openSolidA (ne_zero_of_norm_eq_one (norm_torusVec _ _ _))]
  have ha : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (a : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hb : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (b : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have h2 := cos_two_mul_angle t
  rw [Real.cos_two_mul, Real.cos_sq'] at h2
  have hpos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e1 : torusVec (angle t) a b 2 ^ 2 + torusVec (angle t) a b 3 ^ 2 =
      Real.sin (angle t) ^ 2 := by
    simp only [torusVec, Matrix.cons_val]
    linear_combination Real.sin (angle t) ^ 2 * hb
  have e2 : torusVec (angle t) a b 0 ^ 2 + torusVec (angle t) a b 1 ^ 2 =
      1 - Real.sin (angle t) ^ 2 := by
    simp only [torusVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos (angle t) ^ 2 * ha + Real.cos_sq_add_sin_sq (angle t)
  rw [e1, e2]
  have h3 : 0 < -(t / √(1 + t ^ 2)) ↔ t < 0 := by
    rw [neg_pos, div_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd hpos (not_lt.2 h.le)
      · exact h
    · intro h
      exact Or.inr ⟨h, hpos⟩
  rw [← h3, ← h2]
  constructor <;> intro h <;> linarith

/-- The torus chart at the level `t` lies in the open solid torus `|w| < |z|` exactly when `t` is
negative. -/
theorem torusChart_mem_openSolidA_iff (p : Circle × Circle) (t : ℝ) :
    torusChart (p, t) ∈ openSolidA ↔ t < 0 :=
  point_torusVec_angle_mem_openSolidA_iff t _ _

/-! ### The coordinates of the tube -/

/-- The point `[cos θ · e^{iπx}, sin θ · e^{i(πx + ψ)}]` is the image under the tube of the point
`(x, r cos ψ, r sin ψ)`, if `cos θ` is positive and `tan θ = r / (1 + √(1 + r²))`. -/
theorem point_torusVec_eq_tube {θ r : ℝ} (x ψ : ℝ) (hθ : 0 < Real.cos θ)
    (h : Real.cos θ * r = Real.sin θ * (1 + √(1 + r ^ 2))) :
    point (torusVec θ (Circle.exp (Real.pi * x)) (Circle.exp (Real.pi * x + ψ))) =
      tube !₂[x, r * Real.cos ψ, r * Real.sin ψ] := by
  have hrad : tubeRad !₂[x, r * Real.cos ψ, r * Real.sin ψ] = √(1 + r ^ 2) := by
    unfold tubeRad
    congr 1
    simp only [Matrix.cons_val_one, Matrix.cons_val]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ψ
  have hA : 0 < 1 + √(1 + r ^ 2) := by positivity
  have hvec : torusVec θ (Circle.exp (Real.pi * x)) (Circle.exp (Real.pi * x + ψ)) =
      (Real.cos θ / (1 + √(1 + r ^ 2))) • tubeVec !₂[x, r * Real.cos ψ, r * Real.sin ψ] := by
    have hs : Real.sin θ = Real.cos θ / (1 + √(1 + r ^ 2)) * r := by
      field_simp
      linarith
    rw [torusVec_exp]
    ext i
    fin_cases i <;> simp [tubeVec, hrad, Real.cos_add, Real.sin_add]
    · field_simp
    · field_simp
    · rw [hs]
      ring
    · rw [hs]
      ring
  rw [hvec, tube, point_smul (div_pos hθ hA).ne']

/-- The sine of twice the colatitude of the level `t` is `1 / √(1 + t²)`. -/
theorem sin_two_mul_angle (t : ℝ) : Real.sin (2 * angle t) = 1 / √(1 + t ^ 2) := by
  have h : 2 * angle t = Real.arctan t + Real.pi / 2 := by
    unfold angle
    ring
  rw [h, Real.sin_add_pi_div_two, Real.cos_arctan]

/-- The cotangent of the colatitude of the level `t` is `√(1 + t²) - t`. -/
theorem cos_angle_eq_sin_angle_mul (t : ℝ) :
    Real.cos (angle t) = Real.sin (angle t) * (√(1 + t ^ 2) - t) := by
  have hc := cos_angle_pos t
  have h1 := cos_two_mul_angle t
  have h2 := sin_two_mul_angle t
  rw [Real.cos_two_mul] at h1
  rw [Real.sin_two_mul] at h2
  have hB : √(1 + t ^ 2) * (√(1 + t ^ 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
  have key : 2 * Real.cos (angle t) *
      (Real.cos (angle t) - Real.sin (angle t) * (√(1 + t ^ 2) - t)) = 0 := by
    linear_combination h1 - (√(1 + t ^ 2) - t) * h2 - hB
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

/-- The torus chart at a negative level `t` in the coordinates of the tube: the level is the
cylinder of radius `-1 / t` about the first axis. -/
theorem torusChart_eq_tube (s ψ : ℝ) {t : ℝ} (ht : t < 0) :
    torusChart ((Circle.exp (2 * Real.pi * s), Circle.exp (-ψ)), t) =
      tube !₂[s, -t⁻¹ * Real.cos ψ, -t⁻¹ * Real.sin ψ] := by
  have ha : Circle.exp (2 * Real.pi * s) = Circle.exp (Real.pi * s) ^ 2 := by
    rw [← Circle.exp_nsmul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hb : Circle.exp (-ψ) = Circle.exp (Real.pi * s) / Circle.exp (Real.pi * s + ψ) := by
    rw [← Circle.exp_sub]
    congr 1
    ring
  rw [ha, hb, torusChart_sq_div]
  refine point_torusVec_eq_tube s ψ (cos_angle_pos t) ?_
  have hr : 0 < -t⁻¹ := neg_pos.2 (inv_lt_zero.2 ht)
  have hsq : √(1 + (-t⁻¹) ^ 2) = √(1 + t ^ 2) * -t⁻¹ := by
    have h : 1 + (-t⁻¹) ^ 2 = (1 + t ^ 2) * (-t⁻¹) ^ 2 := by
      have h' : t ^ 2 * (-t⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_neg, mul_inv_cancel₀ ht.ne]
        norm_num
      linear_combination -h'
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne
  rw [hsq, cos_angle_eq_sin_angle_mul t]
  linear_combination Real.sin (angle t) * ht'

/-- The band around the circle `w = 0` in the coordinates of the tube. -/
theorem coreBand_eq_tube (s u : ℝ) (hu : |u| < 2) :
    coreBand (s, u) = tube !₂[s, Real.tan (Real.pi * u / 4), 0] := by
  have hπ := Real.pi_pos
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  have hc : 0 < Real.cos (Real.pi / 8 * u) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hC : 0 < Real.cos (Real.pi * u / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h2 : Real.pi * u / 4 = 2 * (Real.pi / 8 * u) := by ring
  have key : Real.cos (Real.pi / 8 * u) * Real.tan (Real.pi * u / 4) =
      Real.sin (Real.pi / 8 * u) * (1 + √(1 + Real.tan (Real.pi * u / 4) ^ 2)) := by
    have hsq : √(1 + Real.tan (Real.pi * u / 4) ^ 2) = (Real.cos (Real.pi * u / 4))⁻¹ := by
      rw [← Real.inv_sqrt_one_add_tan_sq hC, inv_inv]
    rw [hsq, Real.tan_eq_sin_div_cos]
    have hC2 : Real.cos (Real.pi * u / 4) = 2 * Real.cos (Real.pi / 8 * u) ^ 2 - 1 := by
      rw [h2, Real.cos_two_mul]
    have hS2 : Real.sin (Real.pi * u / 4) =
        2 * Real.sin (Real.pi / 8 * u) * Real.cos (Real.pi / 8 * u) := by
      rw [h2, Real.sin_two_mul]
    have alg : ∀ c σ C : ℝ, C ≠ 0 → C = 2 * c ^ 2 - 1 →
        c * (2 * σ * c / C) = σ * (1 + C⁻¹) := by
      intro c σ C hC0 hC2
      field_simp
      rw [hC2]
      ring
    rw [hS2]
    exact alg _ _ _ hC.ne' hC2
  have h := point_torusVec_eq_tube s 0 hc key
  simp only [add_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero] at h
  exact h

/-- The torus chart at the level `-e^{-τ}` in the coordinates of the tube: the level is the
cylinder of radius `e^τ` about the first axis. -/
theorem torusChart_down_eq_tube (s ψ τ : ℝ) :
    torusChart ((Circle.exp (2 * Real.pi * s), Circle.exp (-ψ)), Height.down τ) =
      tube !₂[s, Real.exp τ * Real.cos ψ, Real.exp τ * Real.sin ψ] := by
  have h : -(Height.down τ)⁻¹ = Real.exp τ := by
    unfold Height.down
    rw [inv_neg, neg_neg, Real.exp_neg, inv_inv]
  rw [torusChart_eq_tube s ψ (Height.down_neg τ), h]

end Skein.RP3
