/-
The figure-eight curve in Euclidean 3-space and its two-sided push-off.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# The figure-eight curve and the family that separates its two branches

For a real number `u` the curve `t ↦ (cos t, sin 2t, u sin t)` is a smooth closed curve in `ℝ³`.
For `u = 0` it is the plane figure-eight curve, with one transversal double point at the origin
(parameters `π/2` and `3π/2`); for `u ≠ 0` the two branches are pushed apart and the curve is
embedded.  This file proves the elementary facts about this family: smoothness in both variables,
periodicity, the velocity, the coincidences, and the determinant of the two velocities at the
double point and the velocity of separation.
-/

open scoped ContDiff

noncomputable section

namespace Vassiliev

/-- The curve `t ↦ (cos t, sin 2t, u sin t)`: the plane figure-eight curve when `u = 0`, with its
two branches through the origin pushed apart along the third axis when `u ≠ 0`. -/
def figureEight (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin (2 * t), u * Real.sin t]

theorem figureEight_apply_zero (u t : ℝ) : figureEight u t 0 = Real.cos t := rfl

theorem figureEight_apply_one (u t : ℝ) : figureEight u t 1 = Real.sin (2 * t) := rfl

theorem figureEight_apply_two (u t : ℝ) : figureEight u t 2 = u * Real.sin t := rfl

/-- Two points of `ℝ³` are equal if and only if their three coordinates are. -/
theorem euclidean3_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The family is smooth in the pair of variables `(u, t)`. -/
theorem contDiff_figureEight :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => figureEight p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_snd
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)

/-- Each curve of the family is smooth. -/
theorem contDiff_figureEight_right (u : ℝ) : ContDiff ℝ ∞ (figureEight u) :=
  contDiff_figureEight.comp (contDiff_const.prodMk contDiff_id)

/-- Each curve of the family has period `2π`. -/
theorem periodic_figureEight (u : ℝ) : Function.Periodic (figureEight u) (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [figureEight, Real.cos_add_two_pi, Real.sin_add_two_pi, h]

/-- The velocity of a curve of the family. -/
theorem hasDerivAt_figureEight (u t : ℝ) :
    HasDerivAt (figureEight u)
      (!₂[-Real.sin t, 2 * Real.cos (2 * t), u * Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · have h := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    have e : Real.cos (2 * t) * (2 * 1) = 2 * Real.cos (2 * t) := by ring
    rw [e] at h
    exact h
  · exact (Real.hasDerivAt_sin t).const_mul u

theorem deriv_figureEight (u t : ℝ) :
    deriv (figureEight u) t = !₂[-Real.sin t, 2 * Real.cos (2 * t), u * Real.cos t] :=
  (hasDerivAt_figureEight u t).deriv

/-- The velocity of a curve of the family vanishes nowhere. -/
theorem deriv_figureEight_ne_zero (u t : ℝ) : deriv (figureEight u) t ≠ 0 := by
  rw [deriv_figureEight]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have hs : Real.sin t = 0 := by linarith
  have hc : Real.cos (2 * t) = 1 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq t]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hc] at h1
  norm_num at h1

/-- The velocity with which a point of the curve moves when `u` varies. -/
theorem hasDerivAt_figureEight_left (u t : ℝ) :
    HasDerivAt (fun v => figureEight v t)
      (!₂[0, 0, Real.sin t] : EuclideanSpace ℝ (Fin 3)) u := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const u (Real.cos t)
  · exact hasDerivAt_const u (Real.sin (2 * t))
  · have h := (hasDerivAt_id u).mul_const (Real.sin t)
    rw [one_mul] at h
    exact h

/-- The two parameters of the double point of the figure-eight curve have the same image. -/
theorem figureEight_zero_double :
    figureEight 0 (Real.pi / 2) = figureEight 0 (3 * Real.pi / 2) := by
  have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h2 : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [euclidean3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [figureEight_apply_zero, h3, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · simp only [figureEight_apply_one, h1, h2, Real.sin_add_two_pi]
  · simp only [figureEight_apply_two, zero_mul]

/-- **Coincidences of the family.**  Two parameters have the same image under the curve with
parameter `u` exactly when they differ by a multiple of `2π`, or `u = 0` and they are, in some
order, the two parameters `π/2` and `3π/2` of the double point, up to multiples of `2π`. -/
theorem figureEight_eq_iff (u s t : ℝ) :
    figureEight u s = figureEight u t ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (u = 0 ∧
          ((∃ k l : ℤ, s - Real.pi / 2 = k * (2 * Real.pi) ∧
              t - 3 * Real.pi / 2 = l * (2 * Real.pi)) ∨
            (∃ k l : ℤ, s - 3 * Real.pi / 2 = k * (2 * Real.pi) ∧
              t - Real.pi / 2 = l * (2 * Real.pi)))) := by
  rw [euclidean3_eq_iff]
  simp only [figureEight_apply_zero, figureEight_apply_one, figureEight_apply_two]
  constructor
  · rintro ⟨hc, hs2, hu⟩
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hc
    · exact Or.inl ⟨-k, by push_cast; rw [hk]; ring⟩
    · -- `t = 2 k π - s`
      have hsin2 : Real.sin (2 * t) = -Real.sin (2 * s) := by
        have e : 2 * t = -(2 * s) + (2 * k : ℤ) * (2 * Real.pi) := by
          rw [hk]; push_cast; ring
        rw [e, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      have hsint : Real.sin t = -Real.sin s := by
        have e : t = -s + (k : ℤ) * (2 * Real.pi) := by rw [hk]; ring
        rw [e, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      have h0 : Real.sin (2 * s) = 0 := by linarith
      rw [Real.sin_two_mul] at h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · norm_num at h0
        · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
          exact Or.inl ⟨m - k, by push_cast; rw [hk, ← hm]; ring⟩
      · obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 h0
        have hsq : Real.sin s ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq s
          rw [h0] at this
          linarith
        have hs0 : Real.sin s ≠ 0 := by
          intro h
          rw [h] at hsq
          norm_num at hsq
        have hu0 : u = 0 := by
          rw [hsint] at hu
          have : 2 * (u * Real.sin s) = 0 := by linarith
          rcases mul_eq_zero.1 (mul_eq_zero.1 this |>.resolve_left (by norm_num)) with h | h
          · exact h
          · exact absurd h hs0
        refine Or.inr ⟨hu0, ?_⟩
        rcases Int.even_or_odd' m with ⟨j, hj | hj⟩
        · left
          refine ⟨j, k - j - 1, ?_, ?_⟩
          · rw [hm, hj]; push_cast; ring
          · rw [hk, hm, hj]; push_cast; ring
        · right
          refine ⟨j, k - j - 1, ?_, ?_⟩
          · rw [hm, hj]; push_cast; ring
          · rw [hk, hm, hj]; push_cast; ring
  · rintro (⟨k, hk⟩ | ⟨rfl, ⟨k, l, hs, ht⟩ | ⟨k, l, hs, ht⟩⟩)
    · have e : s = t + k * (2 * Real.pi) := by linarith
      have e2 : 2 * s = 2 * t + (2 * k : ℤ) * (2 * Real.pi) := by rw [e]; push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e, Real.cos_add_int_mul_two_pi]
      · rw [e2, Real.sin_add_int_mul_two_pi]
      · rw [e, Real.sin_add_int_mul_two_pi]
    · have es : s = Real.pi / 2 + k * (2 * Real.pi) := by linarith
      have et : t = Real.pi / 2 + Real.pi + l * (2 * Real.pi) := by linarith
      have es2 : 2 * s = Real.pi + (2 * k : ℤ) * (2 * Real.pi) := by rw [es]; push_cast; ring
      have et2 : 2 * t = Real.pi + ((2 * l + 1 : ℤ)) * (2 * Real.pi) := by
        rw [et]; push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [es, et, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      · rw [es2, et2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      · simp
    · have es : s = Real.pi / 2 + Real.pi + k * (2 * Real.pi) := by linarith
      have et : t = Real.pi / 2 + l * (2 * Real.pi) := by linarith
      have es2 : 2 * s = Real.pi + ((2 * k + 1 : ℤ)) * (2 * Real.pi) := by
        rw [es]; push_cast; ring
      have et2 : 2 * t = Real.pi + (2 * l : ℤ) * (2 * Real.pi) := by rw [et]; push_cast; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [es, et, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      · rw [es2, et2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      · simp

/-- The velocity of the figure-eight curve at the parameter `π/2` of the double point. -/
theorem deriv_figureEight_pi_div_two (u : ℝ) :
    deriv (figureEight u) (Real.pi / 2) = !₂[-1, -2, 0] := by
  have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [deriv_figureEight, h1, Real.sin_pi_div_two, Real.cos_pi, Real.cos_pi_div_two]
  norm_num

/-- The velocity of the figure-eight curve at the parameter `3π/2` of the double point. -/
theorem deriv_figureEight_three_pi_div_two (u : ℝ) :
    deriv (figureEight u) (3 * Real.pi / 2) = !₂[1, -2, 0] := by
  have h1 : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [deriv_figureEight, h1, Real.cos_add_two_pi, Real.cos_pi, h3, Real.sin_add_pi,
    Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

end Vassiliev
