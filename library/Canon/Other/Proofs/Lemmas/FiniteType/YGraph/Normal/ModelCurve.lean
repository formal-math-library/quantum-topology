import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two crossings that undo the Borromean rings of a Y-graph

Lifted near the two points where it pierces the disc of the next ellipse, the first ellipse of
the standard Y-graph link comes free. On the way it passes the next ellipse at these two points
and meets nothing else. In suitable coordinates the half of the first ellipse and the arc of the
next between the two points run with increasing second coordinate, so both can be made to turn
about an origin in the same sense.

## Main definitions

* `Canon.YGraphModel.liftedEllipse`: the first ellipse, lifted by `h`;
* `Canon.YGraphModel.nextEllipse`: the next one;
* `Canon.YGraphModel.tilt`: the coordinates.

## Main results

* `Canon.YGraphModel.liftedEllipse_mem_domain`;
* `Canon.YGraphModel.liftedEllipse_notMem`;
* `Canon.YGraphModel.deriv_tilt_liftedEllipse_pos`, `Canon.YGraphModel.deriv_tilt_nextEllipse_pos`.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.YGraphModel

/-- The profile of the lift: `1` at `0` and `0` outside `(-1/4, 1/4)`. -/
def profile (x : ℝ) : ℝ := smoothTransition (1 - 16 * x ^ 2)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The profile at `0`. -/
@[simp] theorem profile_zero : profile 0 = 1 := by simp [profile]

/-- The profile vanishes outside the short interval. -/
theorem profile_eq_zero {x : ℝ} (h : 1 / 4 ≤ |x|) : profile x = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  nlinarith [sq_abs x, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 4) h]

/-- The profile lies in `[0, 1]`. -/
theorem profile_mem (x : ℝ) : profile x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The first ellipse, lifted by `h` where it pierces the disc of the next one. -/
def liftedEllipse (h t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * cos (2 * π * t), sin (2 * π * t), h * profile (cos (2 * π * t))]

/-- The next ellipse, its upper half run with increasing second coordinate. -/
def nextEllipse (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 2 * sin (2 * π * t), cos (2 * π * t)]

/-- The lifted ellipse stays in the handlebody. -/
theorem liftedEllipse_mem_domain {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    liftedEllipse h t ∈ yGraphDomain := by
  intro j hj
  have h1 := profile_mem (cos (2 * π * t))
  have h2 : h * profile (cos (2 * π * t)) ≤ 1 := mul_le_one₀ hh.2 h1.1 h1.2
  have h3 := neg_one_le_cos (2 * π * t)
  have h4 := cos_le_one (2 * π * t)
  have h5 := sin_le_one (2 * π * t)
  fin_cases j <;> simp [liftedEllipse] at hj <;> linarith [hj.1]

/-- The lifted ellipse misses the other curves, except that it passes the next ellipse, at both
points at once, at the height `√3 / 2`. -/
theorem liftedEllipse_notMem {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (t : ℝ) {c : Bool × Fin 3}
    (hc : c ≠ (false, 0)) (hmem : liftedEllipse h t ∈ yGraphComponent c) :
    c = (false, 1) ∧ h ^ 2 = 3 / 4 ∧ cos (2 * π * t) = 0 := by
  have hsc := sin_sq_add_cos_sq (2 * π * t)
  have h1 := profile_mem (cos (2 * π * t))
  have h2 : h * profile (cos (2 * π * t)) ≤ 1 := mul_le_one₀ hh.2 h1.1 h1.2
  have h3 := neg_one_le_sin (2 * π * t)
  have h4 := sin_le_one (2 * π * t)
  obtain ⟨b, j⟩ := c
  cases b <;> fin_cases j <;> simp at hc <;>
    obtain ⟨e₁, e₂⟩ := hmem <;> simp [liftedEllipse] at e₁ e₂
  · refine ⟨rfl, ?_, e₂⟩
    rw [e₂] at hsc e₁
    rw [profile_zero] at e₁
    nlinarith
  · have hcs : cos (2 * π * t) ^ 2 = 1 := by rw [e₂] at hsc; linarith
    rw [profile_eq_zero (by nlinarith [sq_abs (cos (2 * π * t)), abs_nonneg (cos (2 * π * t))])]
      at e₁
    nlinarith
  · have hcs : cos (2 * π * t) ^ 2 = 1 := by rw [e₂] at hsc; linarith
    rw [profile_eq_zero (by nlinarith [sq_abs (cos (2 * π * t)), abs_nonneg (cos (2 * π * t))])]
      at e₁
    nlinarith [sq_nonneg (cos (2 * π * t) - 1), sq_nonneg (cos (2 * π * t) + 1)]
  · nlinarith [sq_nonneg (sin (2 * π * t) - 1), sq_nonneg (cos (2 * π * t))]
  · rw [e₂] at hsc e₁
    rw [profile_zero, mul_one] at e₁
    nlinarith [sq_nonneg (h - 2)]

/-- The slope of the coordinates. -/
def tiltSlope (x : ℝ) : ℝ := x / (2 * √(1 + x ^ 2))

/-- The slope lies in `(-1/2, 1/2)`. -/
theorem abs_tiltSlope_lt (x : ℝ) : |tiltSlope x| < 1 / 2 := by
  have h := sqrt_pos.2 (show (0 : ℝ) < 1 + x ^ 2 by positivity)
  have hx : |x| < √(1 + x ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  rw [tiltSlope, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(1 + x ^ 2)),
    div_lt_iff₀ (by positivity)]
  linarith

/-- The factor of the second coordinate is positive. -/
theorem one_sub_tiltSlope_pos (x : ℝ) : 0 < 1 - tiltSlope x := by
  linarith [abs_tiltSlope_lt x, le_abs_self (tiltSlope x)]

/-- The slope is smooth. -/
theorem contDiff_tiltSlope : ContDiff ℝ ∞ tiltSlope :=
  contDiff_id.div (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun x => by positivity)) fun x => by positivity

/-- The slope increases. -/
theorem deriv_tiltSlope_pos (x : ℝ) : 0 < deriv tiltSlope x := by
  have h := sqrt_pos.2 (show (0 : ℝ) < 1 + x ^ 2 by positivity)
  have hd := (hasDerivAt_id x).div
    ((((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)).const_mul 2) (by positivity)
  rw [show deriv tiltSlope x = _ from hd.deriv]
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  refine div_pos ?_ (by positivity)
  have hs := sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  field_simp
  nlinarith

/-- Coordinates in which both arcs rise: the second coordinate is tilted against the first. -/
def tilt (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 * (1 - tiltSlope (p 0)), p 2]

/-- The way back from the coordinates. -/
def untilt (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 / (1 - tiltSlope (p 0)), p 2]

/-- The coordinates undone. -/
@[simp] theorem untilt_tilt (p : EuclideanSpace ℝ (Fin 3)) : untilt (tilt p) = p := by
  ext i
  fin_cases i <;> simp [tilt, untilt, (one_sub_tiltSlope_pos (p 0)).ne']

/-- The coordinates redone. -/
@[simp] theorem tilt_untilt (p : EuclideanSpace ℝ (Fin 3)) : tilt (untilt p) = p := by
  ext i
  fin_cases i <;> simp [tilt, untilt, (one_sub_tiltSlope_pos (p 0)).ne']

/-- The coordinates are smooth. -/
theorem contDiff_tilt : ContDiff ℝ ∞ tilt := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [tilt]
  exacts [hc 0, (hc 1).mul (contDiff_const.sub (contDiff_tiltSlope.comp (hc 0))), hc 2]

/-- The way back is smooth. -/
theorem contDiff_untilt : ContDiff ℝ ∞ untilt := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [untilt]
  exacts [hc 0, (hc 1).div (contDiff_const.sub (contDiff_tiltSlope.comp (hc 0)))
    fun p => (one_sub_tiltSlope_pos _).ne', hc 2]

/-- The box in the coordinates that holds both arcs lies in the handlebody. -/
theorem untilt_mem_domain {p : EuclideanSpace ℝ (Fin 3)} (h₀ : p 0 < 11 / 5) (h₁ : |p 1| < 2)
    (h₂ : p 2 < 2) : untilt p ∈ yGraphDomain := by
  intro j hj
  fin_cases j <;> simp [untilt] at hj
  · linarith [hj.1]
  · rw [hj.2, tiltSlope] at hj
    simp at hj
    linarith [hj, le_abs_self (p 1)]
  · linarith [hj.1]

/-- The second coordinate of the half of the lifted ellipse between the crossings increases. -/
theorem deriv_tilt_liftedEllipse_pos (h : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    0 < deriv (fun u => tilt (liftedEllipse h u) 1) t := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hs := (contDiff_tiltSlope.differentiable (by simp) (2 * cos (2 * π * t))).hasDerivAt.comp t
    (hl.cos.const_mul 2)
  have hd := hl.sin.mul (hs.const_sub 1)
  rw [show (fun u => tilt (liftedEllipse h u) 1) =
      fun u => sin (2 * π * u) * (1 - (tiltSlope ∘ fun v => 2 * cos (2 * π * v)) u) from
    funext fun u => by simp [tilt, liftedEllipse]]
  refine lt_of_lt_of_eq ?_ (HasDerivAt.deriv hd).symm
  simp only [comp_apply]
  set θ := 2 * π * t with hθ
  have hθb : |θ| ≤ π / 2 := by
    rw [hθ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [pi_pos]
  rw [abs_le] at hθb
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨hθb.1, hθb.2⟩
  have ha := one_sub_tiltSlope_pos (2 * cos θ)
  have hb := deriv_tiltSlope_pos (2 * cos θ)
  have hsc := sin_sq_add_cos_sq θ
  suffices 0 < cos θ * (1 - tiltSlope (2 * cos θ)) +
      2 * (deriv tiltSlope (2 * cos θ) * sin θ ^ 2) by nlinarith [pi_pos]
  rcases hcos.eq_or_lt with h0 | h0
  · rw [← h0] at hsc ⊢
    rw [show sin θ ^ 2 = 1 by linarith]
    rw [← h0] at hb
    simpa using hb
  · have := mul_nonneg hb.le (sq_nonneg (sin θ))
    have := mul_pos h0 ha
    linarith

/-- The second coordinate of the upper half of the next ellipse increases. -/
theorem deriv_tilt_nextEllipse_pos {t : ℝ} (ht : |t| < 1 / 4) :
    0 < deriv (fun u => tilt (nextEllipse u) 1) t := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  rw [show (fun u => tilt (nextEllipse u) 1) = fun u => 2 * sin (2 * π * u) from
    funext fun u => by simp [tilt, nextEllipse, tiltSlope]]
  rw [(hl.sin.const_mul 2).deriv]
  have : 0 < cos (2 * π * t) := by
    rw [abs_lt] at ht
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  positivity

end Canon.YGraphModel
