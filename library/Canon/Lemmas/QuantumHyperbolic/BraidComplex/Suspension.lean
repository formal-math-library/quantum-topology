/-
Coordinates on the 3-sphere as the suspension of the 2-sphere of the diagram of a closed braid.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The 3-sphere over the 2-sphere of a diagram

A point of `S³ ⊂ ℝ⁴` other than `± e₂` lies over a point of the great sphere `x₂ = 0`, at the
height `h = x₂`; on that sphere the angle `θ` about the axis through `± e₃` and the third
coordinate `c` are cylindrical coordinates.  The two poles `± e₂` are over every point.

## Main definitions

* `QuantumHyperbolic.BraidComplex.suspensionPoint θ c h`: the point with these coordinates.
* `QuantumHyperbolic.BraidComplex.outerMeridian`: the half circle through the poles over `c = 1`.
-/

noncomputable section

open Metric Real

namespace QuantumHyperbolic.BraidComplex

/-- The vector of `ℝ⁴` with the suspension coordinates `θ`, `c`, `h`. -/
def suspensionVec (θ c h : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - h ^ 2) * √(1 - c ^ 2) * cos θ, √(1 - h ^ 2) * √(1 - c ^ 2) * sin θ, h, √(1 - h ^ 2) * c]

/-- It is a unit vector when `c` and `h` are in `[-1, 1]`. -/
theorem norm_suspensionVec {c h : ℝ} (hc : |c| ≤ 1) (hh : |h| ≤ 1) (θ : ℝ) :
    ‖suspensionVec θ c h‖ = 1 := by
  have hc' : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc
  have hh' : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).2 hh
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [suspensionVec, Fin.sum_univ_four, mul_pow, Real.sq_sqrt (sub_nonneg.2 hc'),
    Real.sq_sqrt (sub_nonneg.2 hh')]
  linear_combination (1 - h ^ 2) * (1 - c ^ 2) * Real.cos_sq_add_sin_sq θ

/-- The point of `S³` with the suspension coordinates `θ`, `c`, `h`, the latter two cut to
`[-1, 1]`. -/
def suspensionPoint (θ c h : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨suspensionVec θ (max (-1) (min c 1)) (max (-1) (min h 1)), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_suspensionVec (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
      (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩) θ⟩

/-- The point varies continuously with its coordinates. -/
theorem continuous_suspensionPoint :
    Continuous fun x : ℝ × ℝ × ℝ => suspensionPoint x.1 x.2.1 x.2.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The half circle of the points over `c = 1`, from one pole to the other. -/
def outerMeridian : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p.1 0 = 0 ∧ p.1 1 = 0 ∧ 0 ≤ p.1 3}

end QuantumHyperbolic.BraidComplex

end
