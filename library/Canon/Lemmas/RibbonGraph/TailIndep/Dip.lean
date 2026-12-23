/-
The dip: the curve along which a strand that passes a thin cable is led down into the bottom
collar of a tangle.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.DipProfile

/-!
# The dip of a strand

A strand that passes a thin cable over `|x - x₀| ≤ r / 16`, in front of it or behind it, is
brought into a normal form in which it runs along the dip: a graph over the `x`-axis that
comes down into the bottom collar, passes the cable at a fixed depth on the side of the sign
`σ`, and goes up again.

* `TangleB.graphCurve Y Z`: the graph `x ↦ (x, Y x, Z x)` over the `x`-axis.
* `FramedTangleB.dipDepth x₀ r ρ σ`: the depth profile of the dip, `σ ρ / 4` over the cable and
  `0` from the distance `r / 8` on.
* `FramedTangleB.dipCurve x₀ r ρ c₀ σ`: the dip, with the height profile
  `TangleB.dipHeight c₀ r` around its lowest point, which lies over `x₀ - r / 4` at the height
  `c₀ / 4`.
-/

open scoped ContDiff

namespace TangleB

/-- The graph of the pair of functions `(Y, Z)` over the `x`-axis. -/
def graphCurve (Y Z : ℝ → ℝ) (x : ℝ) : ℝ × ℝ × ℝ := (x, Y x, Z x)

theorem contDiff_graphCurve {Y Z : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (graphCurve Y Z) :=
  contDiff_id.prodMk (hY.prodMk hZ)

theorem hasDerivAt_graphCurve {Y Z : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x : ℝ) :
    HasDerivAt (graphCurve Y Z) (1, deriv Y x, deriv Z x) x :=
  (hasDerivAt_id x).prodMk
    (((hY.differentiable (by simp)) x).hasDerivAt.prodMk
      ((hZ.differentiable (by simp)) x).hasDerivAt)

theorem deriv_graphCurve {Y Z : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x : ℝ) :
    deriv (graphCurve Y Z) x = (1, deriv Y x, deriv Z x) :=
  (hasDerivAt_graphCurve hY hZ x).deriv

end TangleB

namespace FramedTangleB

open TangleB

/-- The depth profile of the dip: the depth `σ ρ / 4` over the cable, and `0` away from it. -/
noncomputable def dipDepth (x₀ r ρ σ x : ℝ) : ℝ :=
  σ * (ρ / 4) * plateau (r / 16) (r / 8) (x - x₀)

/-- The dip: a graph over the `x`-axis whose lowest point lies over `x₀ - r / 4`, at the height
`c₀ / 4`, and which passes the cable at the depth `σ ρ / 4`. -/
noncomputable def dipCurve (x₀ r ρ c₀ σ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  graphCurve (dipDepth x₀ r ρ σ) fun x => dipHeight c₀ r (x - (x₀ - r / 4))

section Curves

variable {x₀ r ρ c₀ σ : ℝ}

theorem contDiff_dipDepth : ContDiff ℝ ∞ (dipDepth x₀ r ρ σ) :=
  contDiff_const.mul ((contDiff_plateau _ _).comp (contDiff_id.sub contDiff_const))

theorem contDiff_dipCurve (hr : 0 < r) : ContDiff ℝ ∞ (dipCurve x₀ r ρ c₀ σ) :=
  contDiff_graphCurve contDiff_dipDepth
    ((contDiff_dipHeight hr).comp (contDiff_id.sub contDiff_const))

/-- The depth of the dip is at most `ρ / 4` in absolute value. -/
theorem abs_dipDepth_le (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    |dipDepth x₀ r ρ σ x| ≤ ρ / 4 := by
  have h0 := plateau_nonneg (r / 16) (r / 8) (x - x₀)
  have h1 := plateau_le_one (r / 16) (r / 8) (x - x₀)
  unfold dipDepth
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> nlinarith

/-- Over the cable the dip has the depth `σ ρ / 4`. -/
theorem dipDepth_of_abs_le (hr : 0 < r) {x : ℝ} (hx : |x - x₀| ≤ r / 16) :
    dipDepth x₀ r ρ σ x = σ * (ρ / 4) := by
  unfold dipDepth
  rw [plateau_eq_one (by positivity) (by linarith) hx, mul_one]

/-- Away from the cable the dip runs in the plane `y = 0`. -/
theorem dipDepth_of_le (hr : 0 < r) {x : ℝ} (hx : r / 8 ≤ |x - x₀|) :
    dipDepth x₀ r ρ σ x = 0 := by
  unfold dipDepth
  rw [plateau_eq_zero (by positivity) (by linarith) hx, mul_zero]

end Curves

end FramedTangleB
