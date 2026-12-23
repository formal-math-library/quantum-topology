import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ExteriorCurves
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cylindrical coordinates beside the round circle

A point at the radius `R` and the height `Z` over the angle `a` lies, in the coordinates beside
the round circle, over the point `2R / (R² + Z² + 1) · exp (ia)` of the disc, at the angle of
`(R² + Z² - 1) - 2Zi` about the circle. Along smooth loops that angle has a smooth lift, located
by the half lines through zero that the loop does not meet.

## Main definitions

* `Canon.cylinderModulus`, `Canon.cylinderDirection`: the coordinates;
* `Canon.IsCylinderAngle`: angles about the circle.

## Main results

* `Canon.chartPoint_cylinder`;
* `Canon.exists_cylinderAngle`;
* `Canon.mem_Ioo_of_avoids`.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff Real

namespace Canon

/-- The distance in the disc of the points at the radius and height. -/
def cylinderModulus (p : ℝ × ℝ) : ℝ := 2 * p.1 / (p.1 ^ 2 + p.2 ^ 2 + 1)

/-- A number whose direction is that of the points at the radius and height about the circle. -/
def cylinderDirection (p : ℝ × ℝ) : ℂ := ⟨p.1 ^ 2 + p.2 ^ 2 - 1, -(2 * p.2)⟩

/-- The number `φ` is an angle, in half turns, of the points at the radius and height. -/
def IsCylinderAngle (p : ℝ × ℝ) (φ : ℝ) : Prop :=
  cylinderDirection p = ‖cylinderDirection p‖ * (Circle.exp (π * φ) : ℂ)

variable {p : ℝ × ℝ} {φ : ℝ}

theorem IsCylinderAngle.re_eq (h : IsCylinderAngle p φ) :
    p.1 ^ 2 + p.2 ^ 2 - 1 = ‖cylinderDirection p‖ * Real.cos (π * φ) := by
  have e := congrArg re h
  rwa [re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re] at e

theorem IsCylinderAngle.im_eq (h : IsCylinderAngle p φ) :
    -(2 * p.2) = ‖cylinderDirection p‖ * Real.sin (π * φ) := by
  have e := congrArg im h
  rwa [im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im] at e

theorem cylinderDirection_ne_zero (h1 : 0 < p.1) (h2 : p ≠ (1, 0)) : cylinderDirection p ≠ 0 := by
  intro h
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 h
  simp [cylinderDirection] at e1 e2
  refine h2 (Prod.ext ?_ (by linarith))
  rw [show p.2 = 0 by linarith] at e1
  nlinarith

theorem cylinderModulus_pos (h1 : 0 < p.1) : 0 < cylinderModulus p :=
  div_pos (by linarith) (by positivity)

theorem sq_norm_cylinderDirection (p : ℝ × ℝ) :
    ‖cylinderDirection p‖ ^ 2 = (p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 - 4 * p.1 ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [cylinderDirection]
  ring

theorem cylinderModulus_lt_one (h1 : 0 < p.1) (h2 : p ≠ (1, 0)) : cylinderModulus p < 1 := by
  have hd : 0 < ‖cylinderDirection p‖ := norm_pos_iff.2 (cylinderDirection_ne_zero h1 h2)
  rw [cylinderModulus, div_lt_one (by positivity)]
  nlinarith [sq_norm_cylinderDirection p]

theorem fibreHeight_cylinder (h1 : 0 < p.1) (a : ℝ) :
    fibreHeight ((cylinderModulus p : ℝ) * exp (a * I)) =
      ‖cylinderDirection p‖ / (p.1 ^ 2 + p.2 ^ 2 + 1) := by
  have hs : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
  rw [fibreHeight, norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (cylinderModulus_pos h1).le, Real.sqrt_eq_iff_eq_sq _ (by positivity)]
  · rw [div_pow, sq_norm_cylinderDirection, cylinderModulus, div_pow, eq_div_iff (by positivity),
      sub_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  · rw [sub_nonneg, sq_le_one_iff₀ (cylinderModulus_pos h1).le, cylinderModulus,
      div_le_one hs]
    nlinarith [sq_nonneg (p.1 - 1)]

/-- The coordinates of a point given by radius, angle and height. -/
theorem chartPoint_cylinder (h1 : 0 < p.1) (hφ : IsCylinderAngle p φ) (a : ℝ) :
    chartPoint (φ, (cylinderModulus p : ℝ) * exp (a * I)) =
      !₂[p.1 * Real.cos a, p.1 * Real.sin a, p.2] := by
  have hs : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
  rw [chartPoint_apply, fibreHeight_cylinder h1, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← hφ.re_eq, ← hφ.im_eq]
  have he : (1 - (p.1 ^ 2 + p.2 ^ 2 - 1) / (p.1 ^ 2 + p.2 ^ 2 + 1))⁻¹ =
      (p.1 ^ 2 + p.2 ^ 2 + 1) / 2 := by
    field_simp
    ring
  rw [he]
  ext i
  fin_cases i <;> simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, cylinderModulus,
    -ofReal_div] <;> field_simp

theorem IsCylinderAngle.sin_pos (h : IsCylinderAngle p φ) (hz : p.2 < 0) :
    0 < Real.sin (π * φ) :=
  pos_of_mul_pos_right (h.im_eq ▸ by linarith : 0 < ‖cylinderDirection p‖ * Real.sin (π * φ))
    (norm_nonneg _)

theorem IsCylinderAngle.sin_neg (h : IsCylinderAngle p φ) (hz : 0 < p.2) :
    Real.sin (π * φ) < 0 :=
  neg_of_mul_neg_right (h.im_eq ▸ by linarith : ‖cylinderDirection p‖ * Real.sin (π * φ) < 0)
    (norm_nonneg _)

/-- An angle on the half line through `1` or `-1` comes from height zero, outside or inside the
circle. -/
theorem IsCylinderAngle.ne_intCast (h : IsCylinderAngle p φ) (h1 : 0 < p.1) (h2 : p ≠ (1, 0))
    {k : ℤ} (hk : p.2 = 0 → if Even k then p.1 < 1 else 1 < p.1) : φ ≠ k := by
  rintro rfl
  have hd : 0 < ‖cylinderDirection p‖ := norm_pos_iff.2 (cylinderDirection_ne_zero h1 h2)
  have e1 := h.re_eq
  have e2 := h.im_eq
  rw [mul_comm π, Real.cos_int_mul_pi] at e1
  rw [mul_comm π, Real.sin_int_mul_pi, mul_zero] at e2
  have hz : p.2 = 0 := by linarith
  have := hk hz
  rw [hz] at e1
  split_ifs at this with he
  · rw [he.neg_one_zpow] at e1
    nlinarith
  · rw [(Int.not_even_iff_odd.1 he).neg_one_zpow] at e1
    nlinarith

/-- A continuous function which avoids an integer `c` and `c + 2` stays between them. -/
theorem mem_Ioo_of_avoids {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) {l u : ℝ}
    (hne : ∀ t ∈ Icc a b, f t ≠ l ∧ f t ≠ u) {s : ℝ} (hs : s ∈ Icc a b) (h : f s ∈ Ioo l u)
    {t : ℝ} (ht : t ∈ Icc a b) : f t ∈ Ioo l u := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hI := intermediate_value_uIcc (hf.mono hsub)
  refine ⟨not_le.1 fun e => ?_, not_le.1 fun e => ?_⟩
  · obtain ⟨v, hv, e'⟩ := hI (mem_uIcc.2 (.inr ⟨e, h.1.le⟩))
    exact (hne v (hsub hv)).1 e'
  · obtain ⟨v, hv, e'⟩ := hI (mem_uIcc.2 (.inl ⟨h.2.le, e⟩))
    exact (hne v (hsub hv)).2 e'

/-- Along a smooth loop the angle about the circle has a smooth lift, periodic up to whole
turns, with a given value at zero. -/
theorem exists_cylinderAngle {g : ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (hper : Periodic g 1)
    (h1 : ∀ t, 0 < (g t).1) (h2 : ∀ t, g t ≠ (1, 0)) {φ₀ : ℝ} (h0 : IsCylinderAngle (g 0) φ₀) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ φ 0 = φ₀ ∧ (∀ t, IsCylinderAngle (g t) (φ t)) ∧
      ∀ t, φ (t + 1) = φ t + 2 * k := by
  let c : ℝ → ℂ := fun t => cylinderDirection (g t)
  have hne : ∀ t, c t ≠ 0 := fun t => cylinderDirection_ne_zero (h1 t) (h2 t)
  have hre : ContDiff ℝ ∞ fun t => ((g t).1 ^ 2 + (g t).2 ^ 2 - 1, -(2 * (g t).2)) := by fun_prop
  have hc : ContDiff ℝ ∞ c := equivRealProdCLM.symm.contDiff.comp hre
  obtain ⟨k, θ, hθ, eθ, pθ⟩ :=
    exists_hasLogShift hc.continuous (fun t => by simp [c, hper t]) hne
  have hs : ContDiff ℝ ∞ θ := contDiff_of_exp_eq hθ hc eθ
  have hang : ∀ (t : ℝ) (n : ℤ), IsCylinderAngle (g t) ((θ t).im / π + 2 * n) := fun t n => by
    have hn : ‖c t‖ = Real.exp (θ t).re := by rw [← eθ t, Complex.norm_exp]
    show c t = ‖c t‖ * _
    rw [hn, Circle.coe_exp, ← eθ t, ofReal_exp, ← exp_add]
    have e : (θ t).re + ((π * ((θ t).im / π + 2 * n) : ℝ) : ℂ) * I = θ t + n * (2 * π * I) := by
      rw [show π * ((θ t).im / π + 2 * n) = (θ t).im + n * (2 * π) by
        field_simp]
      apply Complex.ext <;> simp
    rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, φ₀ = (θ 0).im / π + 2 * n := by
    have e := (hang 0 0).symm.trans h0
    simp only [Int.cast_zero, mul_zero, add_zero] at e
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext
      (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne 0))) e))
    refine ⟨-n, ?_⟩
    push_cast
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linear_combination -hn
  refine ⟨fun t => (θ t).im / π + 2 * n, k,
    ((imCLM.contDiff.comp hs).div_const π).add contDiff_const, hn.symm,
    fun t => hang t n, fun t => ?_⟩
  simp only [pθ t, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
  simp
  field_simp
  ring

end Canon

end
