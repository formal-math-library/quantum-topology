/-
Vector fields along the explicit example tangles, for building framed examples: when a vector is
not a multiple of a vertical or of a horizontal one, the velocities of the example tangles, and
the field that turns around a vertical strand. Nothing here depends on the definition of a framed
tangle.
-/
import Canon.Lemmas.Tangle.StrandExamples

open Set
open scoped ContDiff

namespace TangleB

/-- A vector with a non-zero horizontal part is not a multiple of a vertical vector. -/
theorem ne_smul_vertical {ν : ℝ × ℝ × ℝ} (hν : ν.1 ≠ 0 ∨ ν.2.1 ≠ 0) (r z : ℝ) :
    ν ≠ r • ((0, 0, z) : ℝ × ℝ × ℝ) := by
  intro h
  rcases hν with h1 | h1
  · exact h1 (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
  · exact h1 (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)

/-- A vector with a non-zero vertical part is not a multiple of a horizontal vector. -/
theorem ne_smul_horizontal {ν : ℝ × ℝ × ℝ} (hν : ν.2.2 ≠ 0) (r x y : ℝ) :
    ν ≠ r • ((x, y, 0) : ℝ × ℝ × ℝ) := by
  intro h
  exact hν (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)

/-- The vector `(0, -1, 0)` is not a multiple of a vector that is not parallel to the
`y`-axis. -/
theorem depth_ne_smul {v : ℝ × ℝ × ℝ} (hv : v.1 ≠ 0 ∨ v.2.2 ≠ 0) (r : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ r • v := by
  intro h
  have hx : 0 = r * v.1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hy : -1 = r * v.2.1 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : 0 = r * v.2.2 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hr : r ≠ 0 := by
    rintro rfl
    norm_num at hy
  rcases hv with h1 | h1
  · exact h1 ((mul_eq_zero.1 hx.symm).resolve_left hr)
  · exact h1 ((mul_eq_zero.1 hz.symm).resolve_left hr)

/-- A non-zero vector in the plane `y = 0` has a non-zero first or third coordinate. -/
theorem fst_ne_zero_or_of_planar {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (hy : v.2.1 = 0) :
    v.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact hv (Prod.ext hcon.1 (Prod.ext hy hcon.2))

/-- A non-zero vector is a multiple of `(0, -1, 0)` as soon as its first and third coordinates
vanish; so a velocity parallel to the `y`-axis is proportional to `(0, -1, 0)`. -/
theorem depth_eq_smul {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (hx : v.1 = 0) (hz : v.2.2 = 0) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) = (-(v.2.1)⁻¹) • v := by
  have hy : v.2.1 ≠ 0 := fun hy => hv (Prod.ext hx (Prod.ext hy hz))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [hx]
  · simp [hy]
  · simp [hz]

/-- The velocity of the arc of `TangleB.risingStrand` is `(0, 0, h)`. -/
theorem deriv_risingStrand_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) (t : ℝ) :
    deriv ((risingStrand h hh).arc i) t = (0, 0, h) := by
  show deriv (Curve.strand (1 / 2) h false) t = _
  rw [Curve.deriv_strand]
  simp

/-- The velocity of the arc of `TangleB.strandAndCircle` is `(0, 0, -h)`. -/
theorem deriv_strandAndCircle_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) (t : ℝ) :
    deriv ((strandAndCircle h hh).arc i) t = (0, 0, -h) := by
  show deriv (helixStrand (1 / 4) 0 h 0) t = _
  rw [deriv_helixStrand]
  simp

/-- The velocity of the circle of `TangleB.strandAndCircle` is horizontal. -/
theorem deriv_strandAndCircle_circle (h : ℝ) (hh : 0 < h) (j : Fin 1) (t : ℝ) :
    deriv ((strandAndCircle h hh).circle j) t =
      (-(1 / 8 * (2 * Real.pi) * Real.sin (2 * Real.pi * t)),
        1 / 8 * (2 * Real.pi) * Real.cos (2 * Real.pi * t), 0) := by
  show deriv (ringCurve (3 / 4) (1 / 8) (h / 2)) t = _
  rw [deriv_ringCurve]

/-- The horizontal unit vector field that starts at `(0, -1, 0)` and turns through the total
angle `θ`, from the direction of negative `y` towards that of positive `x`, as the parameter runs
from `0` to `1`. -/
noncomputable def twistFrame (θ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (Real.sin (θ * t), -Real.cos (θ * t), 0)

/-- The turning field is smooth. -/
theorem twistFrame_contDiff (θ : ℝ) : ContDiff ℝ ∞ (twistFrame θ) := by
  unfold twistFrame
  fun_prop

/-- The turning field starts at `(0, -1, 0)`. -/
theorem twistFrame_zero (θ : ℝ) : twistFrame θ 0 = (0, -1, 0) := by
  simp [twistFrame]

/-- After a whole number of turns the turning field is back at `(0, -1, 0)`. -/
theorem twistFrame_one (k : ℤ) : twistFrame (2 * Real.pi * k) 1 = (0, -1, 0) := by
  have hs : Real.sin (2 * Real.pi * k) = 0 := by
    have h := Real.sin_int_mul_pi (k * 2)
    rw [show ((k * 2 : ℤ) : ℝ) * Real.pi = 2 * Real.pi * k by push_cast; ring] at h
    exact h
  have hc : Real.cos (2 * Real.pi * k) = 1 := by
    rw [mul_comm]
    exact Real.cos_int_mul_two_pi k
  simp [twistFrame, hs, hc]

/-- The turning field is horizontal and does not vanish. -/
theorem twistFrame_horizontal (θ t : ℝ) : (twistFrame θ t).1 ≠ 0 ∨ (twistFrame θ t).2.1 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h1 : Real.sin (θ * t) = 0 := hcon.1
  have h2 : Real.cos (θ * t) = 0 := by simpa [twistFrame] using hcon.2
  have := Real.sin_sq_add_cos_sq (θ * t)
  rw [h1, h2] at this
  norm_num at this

/-- The turning field is never a multiple of a vertical vector. -/
theorem twistFrame_ne_smul (θ t r z : ℝ) : twistFrame θ t ≠ r • ((0, 0, z) : ℝ × ℝ × ℝ) :=
  ne_smul_vertical (twistFrame_horizontal θ t) r z

end TangleB
