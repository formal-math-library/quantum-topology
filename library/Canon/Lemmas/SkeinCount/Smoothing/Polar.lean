/-
Polar coordinates on the two sides of the core of an annulus.
-/
import Canon.Lemmas.Topology.CircleWinding

/-!
# Polar coordinates on the two sides of the core of an annulus

On the annulus `xy = 1` the coordinates `x` and `y` vanish at one end each.  In polar coordinates
`(ζ, t)` the side `t > 0` of the core has the coordinate `t ζ`, and the side `t < 0` the coordinate
`-t ζ⁻¹`.

## Main results

* `SkeinsOnBranes.polar_polarSymm`, `SkeinsOnBranes.polarSymm_polar`
-/

noncomputable section

namespace SkeinsOnBranes

/-- The coordinate on the side `ε` of the core of an annulus; it is zero off this side. -/
def polar (ε : ℤˣ) (x : Circle × ℝ) : ℂ :=
  (max ((ε : ℤ) * x.2) 0 : ℝ) * ((x.1 ^ (ε : ℤ) : Circle) : ℂ)

/-- The point of the annulus on the side `ε` of its core with the coordinate `z`. -/
def polarSymm (ε : ℤˣ) (z : {z : ℂ // z ≠ 0}) : Circle × ℝ :=
  (Circle.direction z z.2 ^ (ε : ℤ), (ε : ℤ) * ‖(z : ℂ)‖)

variable (ε : ℤˣ)

/-- The coordinate depends continuously on the point. -/
theorem continuous_polar : Continuous (polar ε) := by
  have h : Continuous fun ζ : Circle => (ζ : ℂ) := by fun_prop
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (h.comp (continuous_fst.zpow _))

/-- The point depends continuously on its coordinate. -/
theorem continuous_polarSymm : Continuous (polarSymm ε) :=
  ((Circle.continuous_direction continuous_subtype_val _).zpow _).prodMk (by fun_prop)

variable {ε}

/-- A sign taken twice. -/
theorem unit_mul_unit_mul (t : ℝ) : ((ε : ℤ) : ℝ) * ((ε : ℤ) * t) = t := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The inverse taken twice. -/
theorem zpow_unit_zpow_unit (ζ : Circle) : (ζ ^ (ε : ℤ)) ^ (ε : ℤ) = ζ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The point with the coordinate `z` has the coordinate `z`. -/
theorem polar_polarSymm (z : {z : ℂ // z ≠ 0}) : polar ε (polarSymm ε z) = z := by
  rw [polar, polarSymm, unit_mul_unit_mul, zpow_unit_zpow_unit, max_eq_left (norm_nonneg _),
    Circle.coe_direction, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)

/-- The coordinate vanishes exactly off its side. -/
theorem polar_eq_zero_iff {x : Circle × ℝ} : polar ε x = 0 ↔ (ε : ℤ) * x.2 ≤ 0 := by
  rw [polar, mul_eq_zero, or_iff_left (Circle.coe_ne_zero _), Complex.ofReal_eq_zero,
    max_eq_right_iff]

/-- A point on the side is given by its coordinate. -/
theorem polarSymm_polar {x : Circle × ℝ} (h : 0 < (ε : ℤ) * x.2) :
    polarSymm ε ⟨polar ε x, fun h' => h.not_ge (polar_eq_zero_iff.1 h')⟩ = x := by
  have h1 : ‖polar ε x‖ = (ε : ℤ) * x.2 := by
    rw [polar, max_eq_left h.le, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h.le]
  refine Prod.ext ?_ ?_
  · have h2 : Circle.direction (polar ε x) (fun h' => h.not_ge (polar_eq_zero_iff.1 h')) =
        x.1 ^ (ε : ℤ) := by
      refine Circle.ext ?_
      rw [Circle.coe_direction, h1, polar, max_eq_left h.le]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h.ne')
    rw [polarSymm, h2, zpow_unit_zpow_unit]
  · rw [polarSymm, h1, unit_mul_unit_mul]

/-- The coordinate keeps the right half-plane. -/
theorem re_polar_nonneg {x : Circle × ℝ} (h : 0 ≤ (x.1 : ℂ).re) : 0 ≤ (polar ε x).re := by
  rw [polar, Complex.re_ofReal_mul]
  refine mul_nonneg (le_max_right _ _) ?_
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa

/-- Points with a coordinate in the right half-plane have their direction there. -/
theorem re_polarSymm_nonneg {z : {z : ℂ // z ≠ 0}} (h : 0 ≤ (z : ℂ).re) :
    0 ≤ ((polarSymm ε z).1 : ℂ).re := by
  have h1 : 0 ≤ (Circle.direction z z.2 : ℂ).re := by
    rw [Circle.coe_direction, Complex.div_ofReal_re]
    positivity
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa [polarSymm]

end SkeinsOnBranes
