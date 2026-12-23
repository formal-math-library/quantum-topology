import Canon.Lemmas.RiemannSurface.AngleTorusLoops

/-!
# First crossings of the loops of the torus of two angles

In a chart of the torus of two angles around the base point `proj 0`, an end of the two
coordinate loops meets the circle of a small radius `r` for the first time at one parameter only,
and there at the point `r • loopDir h` from the base point. The loops are also written in the
two coordinates of the torus.
-/

open Set
open scoped Real

namespace HeegaardFloer.AngleTorus

/-- In a chart of the torus around the base point and for all small `r`: if an end of the two
loops stays at distance less than `r` from the base point before the parameter `T` and is at
distance `r` at `T`, then it is at the point `r • loopDir h` from the base point at `T`. -/
theorem loop_crossing_unique (p : AngleTorus) (hp : proj 0 ∈ (chart p).source) :
    ∃ δ > 0, δ ≤ π ∧ ∀ r ∈ Ioo 0 δ, ∀ (h : Bool × Bool) (T : ℝ), 0 < T →
      (∀ s ∈ Ico 0 T, ‖chart p (proj (2 * π * s * loopDir h)) - chart p (proj 0)‖ < r) →
      ‖chart p (proj (2 * π * T * loopDir h)) - chart p (proj 0)‖ = r →
      chart p (proj (2 * π * T * loopDir h)) - chart p (proj 0) = r * loopDir h := by
  obtain ⟨δ, hδ, hδπ, H⟩ := loop_crossing p hp
  refine ⟨δ, hδ, hδπ, fun r hr h T hT hlt heq => ?_⟩
  obtain ⟨-, h2, h3⟩ := H r hr h
  have hpos : 0 < r / (2 * π) := div_pos hr.1 (by positivity)
  have h3' : chart p (proj (2 * π * ((r / (2 * π) : ℝ) : ℂ) * loopDir h)) - chart p (proj 0) =
      r * loopDir h := by
    push_cast
    exact h3
  have hT : T = r / (2 * π) := by
    rcases lt_trichotomy T (r / (2 * π)) with hlt' | heq' | hgt'
    · exact absurd heq (h2 T ⟨hT.le, hlt'⟩).ne
    · exact heq'
    · have h4 := hlt (r / (2 * π)) ⟨hpos.le, hgt'⟩
      rw [h3', norm_mul, norm_loopDir, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le] at h4
      exact absurd h4 (lt_irrefl r)
  rw [hT]
  exact h3'

/-- The two loops in coordinates: the first runs once around the first circle, the second once
around the second circle. -/
theorem loop_eq_mk :
    loop = fun l t =>
      if l then mk 1 (Circle.exp (2 * π * t)) else mk (Circle.exp (2 * π * t)) 1 := by
  funext l t
  cases l <;> simp [loop, proj]

end HeegaardFloer.AngleTorus
