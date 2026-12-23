/-
The angle of the exchange of two copies of a manifold along rays and on strips.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale

/-!
# The angle of an exchange on the strip

Two copies of a manifold exchange the fields near the rays of the handles.  The exchange is complete
up to the barriers, and it has not begun where the rays end.  In between an angle says how far it
has gone.  On the strip of the surface of a disc the angle is the same.

## Main definitions

* `SeibergWitten.HeegaardPlug.FineScale.exchangePart`: the exchange along a ray.
* `SeibergWitten.HeegaardPlug.FineScale.stripAngle`: the angle on the strip.

## Main results

* `SeibergWitten.HeegaardPlug.FineScale.exists_abs_deriv_stripAngle_le`: **the exchange is slow.**
* `SeibergWitten.HeegaardPlug.FineScale.stripAngle_eq_zero`: it is complete at the barriers.
* `SeibergWitten.HeegaardPlug.FineScale.stripAngle_axis`: **the angle on the ray.**
-/

open Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- **The exchange along a ray**: at the distance `r` from the zero it is one until the middle of
the room behind the barrier, and it is zero from three quarters of this room on. -/
def FineScale.exchangePart (s : FineScale w d) (r : ℝ) : ℝ :=
  Real.smoothTransition (3 - 4 * (r - s.right) / s.room)

/-- **The angle of the exchange on the strip.** The places of the ends of the barriers are `x₀` and
`1 - x₀`, and the unit of the strip is `k` units of the ray. -/
def FineScale.stripAngle (s : FineScale w d) (k x₀ x : ℝ) : ℝ :=
  Real.pi / 2 * (1 - s.exchangePart (s.right + k * (x - x₀)) -
    s.exchangePart (s.right + k * (1 - x - x₀)))

namespace FineScale

variable (s : FineScale w d)

theorem nine_le_room : 9 ≤ s.room := s.hasLongRay.nine_le

theorem contDiff_exchangePart : ContDiff ℝ ∞ s.exchangePart :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _))

theorem exchangePart_eq_one {r : ℝ} (hr : r ≤ s.right + s.room / 2) : s.exchangePart r = 1 := by
  have h1 := s.nine_le_room
  refine Real.smoothTransition.one_of_one_le ?_
  have h2 : 4 * (r - s.right) / s.room ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem exchangePart_eq_zero {r : ℝ} (hr : s.right + 3 / 4 * s.room ≤ r) :
    s.exchangePart r = 0 := by
  have h1 := s.nine_le_room
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h2 : 3 ≤ 4 * (r - s.right) / s.room := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

theorem contDiff_stripAngle (k x₀ : ℝ) : ContDiff ℝ ∞ (s.stripAngle k x₀) := by
  have h1 (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => s.exchangePart (f x) :=
    s.contDiff_exchangePart.comp hf
  exact contDiff_const.mul ((contDiff_const.sub (h1 _ (by fun_prop))).sub (h1 _ (by fun_prop)))

/-- **The exchange on the strip is slow**, with an absolute bound. -/
theorem exists_abs_deriv_stripAngle_le : ∃ K > 0, ∀ {w d : ℝ} (s : FineScale w d) {k : ℝ}
    (x₀ x : ℝ), 0 ≤ k → |deriv (s.stripAngle k x₀) x| ≤ K * k := by
  obtain ⟨c, hc⟩ := Real.smoothTransition.exists_norm_iteratedFDeriv_le 1
  have hc' (t : ℝ) : |deriv Real.smoothTransition t| ≤ c := by
    have h1 := hc t
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at h1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc' 0)
  refine ⟨2 * c + 1, by positivity, fun {w d} s {k} x₀ x hk => ?_⟩
  have h1 := s.nine_le_room
  have h2 (a b : ℝ) : HasDerivAt (fun x => s.exchangePart (s.right + (a * x + b)))
      (deriv Real.smoothTransition (3 - 4 * (a * x + b) / s.room) * -(4 * a / s.room)) x := by
    have h2 : HasDerivAt (fun x => 3 - 4 * (a * x + b) / s.room) (-(4 * a / s.room)) x := by
      simpa using ((((hasDerivAt_id x).const_mul a).add_const b).const_mul 4 |>.div_const
        s.room).const_sub 3
    have h3 := (Real.smoothTransition.contDiff.differentiable (n := 1)
      one_ne_zero (3 - 4 * (a * x + b) / s.room)).hasDerivAt.comp x h2
    refine h3.congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp [exchangePart]
  have h3 := (((h2 k (-(k * x₀))).const_sub 1).sub (h2 (-k) (k * (1 - x₀)))).const_mul (Real.pi / 2)
  have h4 : s.stripAngle k x₀ = fun x => Real.pi / 2 * (1 - s.exchangePart (s.right +
      (k * x + -(k * x₀))) - s.exchangePart (s.right + (-k * x + k * (1 - x₀)))) := by
    funext x
    simp only [stripAngle]
    ring_nf
  rw [h4]
  refine (congrArg abs h3.deriv).trans_le ?_
  set D₁ := deriv Real.smoothTransition (3 - 4 * (k * x + -(k * x₀)) / s.room)
  set D₂ := deriv Real.smoothTransition (3 - 4 * (-k * x + k * (1 - x₀)) / s.room)
  have h5 : k / s.room ≤ k / 9 := div_le_div_of_nonneg_left hk (by norm_num) h1
  have h6 : |D₁ - D₂| ≤ 2 * c :=
    (abs_sub _ _).trans ((add_le_add (hc' _) (hc' _)).trans_eq (two_mul c).symm)
  have h7 : Real.pi / 2 * (-(D₁ * -(4 * k / s.room)) - D₂ * -(4 * -k / s.room)) =
      2 * Real.pi * (k / s.room) * (D₁ - D₂) := by ring
  have h8 : 0 ≤ k / s.room := div_nonneg hk (by linarith)
  rw [h7, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * Real.pi * (k / s.room) * |D₁ - D₂| ≤ 2 * 4 * (k / 9) * (2 * c) := by
        gcongr
        exact Real.pi_le_four
    _ ≤ (2 * c + 1) * k := by nlinarith [mul_nonneg hc0 hk]

variable {k x₀ : ℝ} (hk : 0 < k) (hx₀ : s.room ≤ -(k * x₀))
include hk hx₀

/-- Between the edges there is no exchange. -/
theorem stripAngle_eq {x : ℝ} (hx : x ∈ Icc 0 1) : s.stripAngle k x₀ x = Real.pi / 2 := by
  have h1 := s.nine_le_room
  have h2 := mul_nonneg hk.le hx.1
  have h3 := mul_nonneg hk.le (sub_nonneg.2 hx.2)
  rw [stripAngle, exchangePart_eq_zero, exchangePart_eq_zero, sub_zero, sub_zero, mul_one]
  · linear_combination h3 + hx₀ + h1 / 4
  · linear_combination h2 + hx₀ + h1 / 4

/-- At the barriers the exchange is complete. -/
theorem stripAngle_eq_zero {x : ℝ}
    (hx : x ∉ Ioo (x₀ + s.room / (2 * k)) (1 - (x₀ + s.room / (2 * k)))) :
    s.stripAngle k x₀ x = 0 := by
  have h1 := s.nine_le_room
  have h2 : k * (s.room / (2 * k)) = s.room / 2 := by field_simp
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  obtain hx | hx := hx
  · have h3 := mul_le_mul_of_nonneg_left hx hk.le
    rw [stripAngle, exchangePart_eq_one, exchangePart_eq_zero, sub_self, sub_zero, mul_zero]
    · linear_combination h3 + h2 + 2 * hx₀ + hk + 3 / 4 * h1
    · linear_combination h3 + h2
  · have h3 := mul_le_mul_of_nonneg_left hx hk.le
    rw [stripAngle, exchangePart_eq_zero, exchangePart_eq_one, sub_zero, sub_self, mul_zero]
    · linear_combination h3 + h2
    · linear_combination h3 + h2 + 2 * hx₀ + hk + 3 / 4 * h1

/-- **The angle on the strip is that on the ray.** -/
theorem stripAngle_axis {r : ℝ} (hr : r ≤ s.right + s.room) (e : Bool) :
    s.stripAngle k x₀ (if e then 1 - (x₀ + (r - s.right) / k) else x₀ + (r - s.right) / k) =
      Real.pi / 2 * (1 - s.exchangePart r) := by
  have h1 := s.nine_le_room
  have h2 : k * ((r - s.right) / k) = r - s.right := by field_simp
  have h3 : s.exchangePart (s.right + k * (1 - (x₀ + (r - s.right) / k) - x₀)) = 0 :=
    s.exchangePart_eq_zero (by linear_combination h2 + 2 * hx₀ + hk + hr + h1 / 4)
  have h4 : s.right + k * ((r - s.right) / k) = r := by rw [h2, add_sub_cancel]
  cases e
  · simp only [Bool.false_eq_true, if_false, stripAngle, add_sub_cancel_left, h3, h4, sub_zero]
  · simp only [if_true, stripAngle, sub_sub_cancel, add_sub_cancel_left, h3, h4, sub_zero]

end FineScale

end SeibergWitten.HeegaardPlug
