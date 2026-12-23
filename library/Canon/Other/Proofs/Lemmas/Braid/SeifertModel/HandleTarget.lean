import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ExteriorCurves
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPieces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two loops which clasp as the ellipses of a handle

Both loops go once round a point of a disc at the angle `2πx`. Their angles about the circle that
the disc is transverse to are sinusoids about `0` and `1`, their distances from the point are even
functions of the sine and of the cosine. They are the midway stage between the closure of a
commutator and the two ellipses of a handle: the first is made planar by a shift proportional to
the sine of the angle, the second by the same shift.

## Main definitions

* `Canon.HandleTarget.profile`: the function `sin (3πx/4) / x`;
* `Canon.HandleTarget.lift`, `Canon.HandleTarget.modulus`: the loops;
* `Canon.HandleTarget.curve`: the loops in the coordinates beside the round circle;
* `Canon.blockCentre`, `Canon.handlePattern`: the discs of the blocks, the ellipses in them.

## Main results

* `Canon.HandleTarget.modulus_ne`: the loops are disjoint;
* `Canon.HandleTarget.modulus_lt_of_cos_pos`, `Canon.HandleTarget.lift_sub_eq`: where one passes
  the other.
-/

noncomputable section

open Real Set Function
open scoped ContDiff

namespace Canon.HandleTarget

/-- The even function `sin (3πx/4) / x`. -/
def profile (x : ℝ) : ℝ := 3 * π / 4 * sinc (3 * π / 4 * x)

/-- The angles of the loops, in half turns. -/
def lift : Fin 2 → ℝ → ℝ :=
  ![fun x => -(3 / 4 * sin (2 * π * x)), fun x => 1 + 3 / 4 * cos (2 * π * x)]

/-- The distances of the loops from their point. -/
def modulus : Fin 2 → ℝ → ℝ :=
  ![fun x => profile (sin (2 * π * x)) / 4, fun x => profile (cos (2 * π * x)) / 4]

theorem profile_mul_self (x : ℝ) : profile x * x = sin (3 * π / 4 * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [profile, sinc_of_ne_zero (by positivity)]
    field_simp

theorem profile_neg (x : ℝ) : profile (-x) = profile x := by simp [profile, sinc_neg]

theorem profile_le (x : ℝ) : profile x ≤ 3 * π / 4 :=
  mul_le_of_le_one_right (by positivity) (sinc_le_one _)

theorem profile_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < profile x := by
  wlog h : 0 ≤ x generalizing x
  · rw [← profile_neg]; exact this (by rwa [abs_neg]) (by linarith [not_le.1 h])
  rcases h.eq_or_lt with rfl | h
  · simp [profile, pi_pos]
  · refine pos_of_mul_pos_left ?_ h.le
    rw [profile_mul_self]
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by
      nlinarith [(abs_le.1 hx).2, pi_pos])

theorem profile_lt {x y : ℝ} (h : |x| < |y|) (hy : |y| ≤ 1) : profile y < profile x := by
  wlog hy0 : 0 ≤ y generalizing y
  · rw [← profile_neg y]
    exact this (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith [not_le.1 hy0])
  wlog hx0 : 0 ≤ x generalizing x
  · rw [← profile_neg x]; exact this (by rwa [abs_neg]) (by linarith [not_le.1 hx0])
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at h
  rw [abs_of_nonneg hy0] at hy
  have hy' : 0 < y := hx0.trans_lt h
  rcases hx0.eq_or_lt with rfl | hx
  · have h1 : profile y * y < 3 * π / 4 * y :=
      (profile_mul_self y).trans_lt (sin_lt (by positivity))
    simpa [profile] using lt_of_mul_lt_mul_right h1 hy'.le
  have h1 := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) (x := 3 * π / 4 * x)
    (y := 3 * π / 4 * y) ⟨le_rfl, pi_pos.le⟩ ⟨by positivity, by nlinarith [pi_pos]⟩
    ⟨by positivity, by nlinarith [pi_pos]⟩ (by positivity) (by positivity)
    (by gcongr)
  simp only [sin_zero, sub_zero, ← profile_mul_self] at h1
  have hc : ∀ z : ℝ, 0 < z → profile z * z / (3 * π / 4 * z) = profile z / (3 * π / 4) :=
    fun z hz => by field_simp
  rw [hc x hx, hc y hy'] at h1
  exact (div_lt_div_iff_of_pos_right (by positivity)).1 h1

theorem contDiff_sinc : ContDiff ℝ ∞ sinc := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sinc_eq_dslope]
    obtain ⟨p, hp⟩ := (analyticAt_sin (x := (0 : ℝ)))
    exact (hp.has_fpower_series_dslope_fslope.analyticAt).contDiffAt
  · refine (contDiffAt_id.sin.div contDiffAt_id hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz using sinc_of_ne_zero hz

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_const.mul (contDiff_sinc.comp (contDiff_const.mul contDiff_id))

theorem contDiff_lift (i : Fin 2) : ContDiff ℝ ∞ (lift i) := by
  fin_cases i <;> simp [lift] <;> fun_prop

theorem contDiff_modulus (i : Fin 2) : ContDiff ℝ ∞ (modulus i) := by
  fin_cases i <;> simp [modulus] <;>
    exact ((contDiff_profile.comp (by fun_prop)).div_const 4)

theorem lift_periodic (i : Fin 2) : Periodic (lift i) 1 := by
  intro x
  fin_cases i <;> simp [lift, mul_add, sin_add, cos_add]

theorem modulus_periodic (i : Fin 2) : Periodic (modulus i) 1 := by
  intro x
  fin_cases i <;> simp [modulus, mul_add, sin_add, cos_add]

theorem modulus_pos (i : Fin 2) (x : ℝ) : 0 < modulus i x := by
  fin_cases i <;> simp [modulus] <;>
    exact profile_pos (by first | exact abs_sin_le_one _ | exact abs_cos_le_one _)

theorem modulus_le (i : Fin 2) (x : ℝ) : modulus i x ≤ 3 / 5 := by
  have := pi_lt_d2
  fin_cases i <;> simp [modulus] <;> linarith [profile_le (sin (2 * π * x)),
    profile_le (cos (2 * π * x))]

theorem cos_double_eq (x : ℝ) : cos (4 * π * x) = cos (2 * π * x) ^ 2 - sin (2 * π * x) ^ 2 := by
  rw [← cos_two_mul', show 4 * π * x = 2 * (2 * π * x) by ring]

/-- Where the double angle has positive cosine the second loop is the inner one. -/
theorem modulus_lt_of_cos_pos {x : ℝ} (h : 0 < cos (4 * π * x)) : modulus 1 x < modulus 0 x := by
  rw [cos_double_eq, sub_pos] at h
  simp only [modulus, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [profile_lt (sq_lt_sq.1 h) (abs_cos_le_one _)]

/-- Where the double angle has negative cosine the first loop is the inner one. -/
theorem modulus_lt_of_cos_neg {x : ℝ} (h : cos (4 * π * x) < 0) : modulus 0 x < modulus 1 x := by
  rw [cos_double_eq, sub_neg] at h
  simp only [modulus, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [profile_lt (sq_lt_sq.1 h) (abs_sin_le_one _)]

/-- The difference of the angles. -/
theorem lift_sub_eq (x : ℝ) :
    lift 1 x - lift 0 x = 1 + 3 / 4 * √2 * sin (2 * π * x + π / 4) := by
  simp [lift, sin_add, cos_pi_div_four, sin_pi_div_four]
  linear_combination (-(3 / 8) * (sin (2 * π * x) + cos (2 * π * x))) *
    mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- The loops are disjoint: where their angles agree their distances differ. -/
theorem modulus_ne {x : ℝ} {k : ℤ} (h : lift 1 x - lift 0 x = 2 * k) :
    modulus 1 x ≠ modulus 0 x := by
  have hc := cos_double_eq x
  rcases lt_trichotomy (cos (4 * π * x)) 0 with hn | hz | hp
  · exact (modulus_lt_of_cos_neg hn).ne'
  · exfalso
    have h1 := sin_sq_add_cos_sq (2 * π * x)
    simp [lift] at h
    set s := sin (2 * π * x)
    set c := cos (2 * π * x)
    have hq : (s + c) ^ 2 = 0 ∨ (s + c) ^ 2 = 2 := by
      rcases mul_self_eq_mul_self_iff.1 (show c * c = s * s by nlinarith) with e | e
      · exact .inr (by rw [e]; nlinarith)
      · exact .inl (by rw [e]; ring)
    have hk : (2 * (k : ℝ) - 1) ^ 2 = 9 / 16 * (s + c) ^ 2 := by
      rw [← h]; ring
    rcases hq with e | e <;> rw [e] at hk
    · have : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast sq_eq_zero_iff.1 (hk.trans (mul_zero _))
      omega
    · have : 8 * (2 * k - 1) ^ 2 = (9 : ℤ) := by
        have : 8 * (2 * (k : ℝ) - 1) ^ 2 = 9 := by linarith
        exact_mod_cast this
      omega
  · exact (modulus_lt_of_cos_pos hp).ne

/-- The loops about the point `y` at the scale `ε`, the time of their shapes given by `τ`. -/
def curve (y : ℂ) (ε : ℝ) (τ : ℝ → ℝ) (i : Fin 2) (x : ℝ) : ℝ × ℂ :=
  (lift i (τ x),
    y + (ε * modulus i (τ x) : ℝ) * Complex.exp ((2 * π * x : ℝ) * Complex.I))

end Canon.HandleTarget

namespace Canon

/-- The centres of `N` discs about the circle of radius one half. -/
def blockCentre (N i : ℕ) : ℂ :=
  Complex.exp ((2 * π * ((i + 1 / 2) / N) : ℝ) * Complex.I) / 2

/-- An ellipse of a handle in the block over the disc about `y`. -/
def handlePattern (y : ℂ) (ρ : ℝ) (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun z : Circle => blockTube y ρ (SeifertHandle.placing (SeifertHandle.curve i z))

end Canon

end
