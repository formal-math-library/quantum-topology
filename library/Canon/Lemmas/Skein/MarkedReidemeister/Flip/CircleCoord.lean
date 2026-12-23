/-
A local coordinate on the circle of parameters around a base point.
-/
import Canon.Diagram.Plane
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A local coordinate on the circle of parameters

The components of a diagram are parametrised by the circle `ℝ / 2π`.  For a base parameter `s₀`
and a scale `ρ > 0`, `Diagram.circleCoord s₀ ρ u` is the representative of `u - s₀` modulo `2π`
which is nearest to zero, divided by `ρ`.  It is a coordinate on the arc of the circle around
`s₀`: it has period `2π`, it is affine of slope `1 / ρ` near every parameter at which its absolute
value is less than `π / ρ`, and two parameters with the same coordinate are the same point of
the circle.

## Main results

* `Diagram.circleCoord_of_abs_lt`: the value at a parameter close to a translate of `s₀`.
* `Diagram.abs_circleCoord_lt_iff`: the coordinate is small exactly near the translates of `s₀`.
* `Diagram.eventually_circleCoord_eq`: the coordinate is locally affine.
* `Diagram.eventually_abs_circleCoord_lt`, `Diagram.abs_circleCoord_lt_of_near`: the windows of
  the coordinate are open, and a parameter near a window lies in a slightly larger window.
* `Diagram.sameParam_of_circleCoord_eq`: equal coordinates give the same point of the circle.
-/

open scoped Topology

noncomputable section

namespace Diagram

/-- The local coordinate of the parameter `u` around the base parameter `s₀` at the scale `ρ`:
the representative of `u - s₀` modulo `2π` nearest to zero, divided by `ρ`. -/
def circleCoord (s₀ ρ u : ℝ) : ℝ :=
  (u - s₀ - round ((u - s₀) / (2 * Real.pi)) * (2 * Real.pi)) / ρ

/-- The local coordinate of the base parameter is zero. -/
theorem circleCoord_self (s₀ ρ : ℝ) : circleCoord s₀ ρ s₀ = 0 := by
  simp [circleCoord]

/-- The local coordinate does not change when the parameter moves by a multiple of `2π`. -/
theorem circleCoord_add_int_mul (s₀ ρ u : ℝ) (m : ℤ) :
    circleCoord s₀ ρ (u + m * (2 * Real.pi)) = circleCoord s₀ ρ u := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : (u + m * (2 * Real.pi) - s₀) / (2 * Real.pi) = (u - s₀) / (2 * Real.pi) + m := by
    field_simp
    ring
  unfold circleCoord
  rw [h1, round_add_intCast]
  push_cast
  ring

/-- The local coordinate has period `2π`. -/
theorem circleCoord_add_two_pi (s₀ ρ u : ℝ) :
    circleCoord s₀ ρ (u + 2 * Real.pi) = circleCoord s₀ ρ u := by
  have h := circleCoord_add_int_mul s₀ ρ u 1
  simpa using h

/-- At a parameter within less than `π` of the translate `s₀ + m * 2π` of the base parameter, the
local coordinate is the difference with this translate, divided by the scale. -/
theorem circleCoord_of_abs_lt {s₀ ρ u : ℝ} {m : ℤ} (h : |u - s₀ - m * (2 * Real.pi)| < Real.pi) :
    circleCoord s₀ ρ u = (u - s₀ - m * (2 * Real.pi)) / ρ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : round ((u - s₀) / (2 * Real.pi) - m) = 0 := by
    rw [round_eq_zero_iff]
    have h2 := abs_lt.1 h
    have h3 : (u - s₀) / (2 * Real.pi) - m = (u - s₀ - m * (2 * Real.pi)) / (2 * Real.pi) := by
      field_simp
    rw [h3]
    constructor
    · rw [le_div_iff₀ hpi]
      linarith [h2.1]
    · rw [div_lt_iff₀ hpi]
      linarith [h2.2]
  have h4 : round ((u - s₀) / (2 * Real.pi)) = m := by
    have h5 := round_sub_intCast ((u - s₀) / (2 * Real.pi)) m
    rw [h1] at h5
    linarith
  unfold circleCoord
  rw [h4]

/-- A parameter is the translate of the base parameter by its local coordinate, up to a multiple
of `2π`. -/
theorem exists_int_eq_add_circleCoord (s₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u : ℝ) :
    ∃ m : ℤ, u = s₀ + ρ * circleCoord s₀ ρ u + m * (2 * Real.pi) := by
  refine ⟨round ((u - s₀) / (2 * Real.pi)), ?_⟩
  unfold circleCoord
  rw [mul_div_cancel₀ _ hρ]
  ring

/-- The local coordinate is smaller than `R` exactly at the parameters within less than `R * ρ`
of a translate of the base parameter, when `R * ρ` is less than `π`. -/
theorem abs_circleCoord_lt_iff {s₀ ρ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi) (u : ℝ) :
    |circleCoord s₀ ρ u| < R ↔ ∃ m : ℤ, |u - s₀ - m * (2 * Real.pi)| < R * ρ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hρ.ne' u
    refine ⟨m, ?_⟩
    have h1 : u - s₀ - m * (2 * Real.pi) = ρ * circleCoord s₀ ρ u := by linarith
    rw [h1, abs_mul, abs_of_pos hρ, mul_comm]
    exact mul_lt_mul_of_pos_right h hρ
  · rintro ⟨m, hm⟩
    rw [circleCoord_of_abs_lt (hm.trans hR), abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
    exact hm

/-- The local coordinate of the translate of the base parameter by `ρ * X` is `X`, when `ρ * X`
is less than `π` in absolute value. -/
theorem circleCoord_base_add {s₀ ρ X : ℝ} (hρ : ρ ≠ 0) (h : |ρ * X| < Real.pi) :
    circleCoord s₀ ρ (s₀ + ρ * X) = X := by
  have h1 : |s₀ + ρ * X - s₀ - ((0 : ℤ) : ℝ) * (2 * Real.pi)| < Real.pi := by
    have : s₀ + ρ * X - s₀ - ((0 : ℤ) : ℝ) * (2 * Real.pi) = ρ * X := by push_cast; ring
    rw [this]
    exact h
  rw [circleCoord_of_abs_lt h1]
  push_cast
  field_simp
  ring

/-- Near a parameter at which the local coordinate is less than `R` in absolute value, where
`R * ρ` is less than `π`, the local coordinate is affine of slope `1 / ρ`. -/
theorem eventually_circleCoord_eq {s₀ ρ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi) {u₀ : ℝ}
    (h : |circleCoord s₀ ρ u₀| < R) :
    ∀ᶠ u in 𝓝 u₀, circleCoord s₀ ρ u = circleCoord s₀ ρ u₀ + (u - u₀) / ρ := by
  obtain ⟨m, hm⟩ := (abs_circleCoord_lt_iff hρ hR u₀).1 h
  have hm' : |u₀ - s₀ - m * (2 * Real.pi)| < Real.pi := hm.trans hR
  have hc : Continuous fun u : ℝ => |u - s₀ - m * (2 * Real.pi)| := by fun_prop
  have h1 : ∀ᶠ u in 𝓝 u₀, |u - s₀ - m * (2 * Real.pi)| < Real.pi :=
    hc.continuousAt.eventually (gt_mem_nhds hm')
  filter_upwards [h1] with u hu
  rw [circleCoord_of_abs_lt hu, circleCoord_of_abs_lt hm']
  field_simp
  ring

/-- The parameters at which the local coordinate is less than `R` in absolute value form an open
set, when `R * ρ` is less than `π`. -/
theorem eventually_abs_circleCoord_lt {s₀ ρ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi) {u₀ : ℝ}
    (h : |circleCoord s₀ ρ u₀| < R) : ∀ᶠ u in 𝓝 u₀, |circleCoord s₀ ρ u| < R := by
  have hc : Continuous fun u : ℝ => |circleCoord s₀ ρ u₀ + (u - u₀) / ρ| := by fun_prop
  have h1 : ∀ᶠ u in 𝓝 u₀, |circleCoord s₀ ρ u₀ + (u - u₀) / ρ| < R := by
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using h
  filter_upwards [eventually_circleCoord_eq hρ hR h, h1] with u hu1 hu2
  rw [hu1]
  exact hu2

/-- If the local coordinate is less than `R` in absolute value at a parameter within less than
`r * ρ` of `u`, then it is less than `R + r` at `u`, when `(R + r) * ρ` is less than `π`. -/
theorem abs_circleCoord_lt_of_near {s₀ ρ R r : ℝ} (hρ : 0 < ρ) (hR : (R + r) * ρ < Real.pi)
    (hr : 0 ≤ r) {u w : ℝ} (hw : |circleCoord s₀ ρ w| < R) (huw : |u - w| < r * ρ) :
    |circleCoord s₀ ρ u| < R + r := by
  have hR' : R * ρ < Real.pi := by nlinarith
  obtain ⟨m, hm⟩ := (abs_circleCoord_lt_iff hρ hR' w).1 hw
  refine (abs_circleCoord_lt_iff hρ hR u).2 ⟨m, ?_⟩
  have h1 : u - s₀ - m * (2 * Real.pi) = (u - w) + (w - s₀ - m * (2 * Real.pi)) := by ring
  rw [h1]
  refine (abs_add_le _ _).trans_lt ?_
  linarith

/-- Two parameters with the same local coordinate are the same point of the circle. -/
theorem sameParam_of_circleCoord_eq {s₀ ρ : ℝ} (hρ : ρ ≠ 0) {n : ℕ} (i : Fin n) {u w : ℝ}
    (h : circleCoord s₀ ρ u = circleCoord s₀ ρ w) : SameParam i i u w := by
  obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hρ u
  obtain ⟨m', hm'⟩ := exists_int_eq_add_circleCoord s₀ hρ w
  refine ⟨rfl, m - m', ?_⟩
  push_cast
  rw [h] at hm
  linarith

/-- The same point of the circle has the same local coordinate. -/
theorem circleCoord_eq_of_sameParam {s₀ ρ : ℝ} {n : ℕ} {i j : Fin n} {u w : ℝ}
    (h : SameParam i j u w) : circleCoord s₀ ρ u = circleCoord s₀ ρ w := by
  obtain ⟨-, m, hm⟩ := h
  have h1 : u = w + m * (2 * Real.pi) := by linarith
  rw [h1, circleCoord_add_int_mul]

end Diagram
