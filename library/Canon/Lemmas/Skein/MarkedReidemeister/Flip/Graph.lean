/-
Graphs of functions as plane curves.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Graphs of functions as plane curves

Elementary facts on the curve `w ↦ (a + (w - u) / ρ, g (a + (w - u) / ρ))` of the Euclidean plane,
the graph of a function `g` run through at the constant horizontal speed `1 / ρ`: it is smooth
when `g` is, its velocity at `u` is `(1 / ρ, g' a / ρ)`, and the determinant of the velocities of
two such graphs is `(g₂' - g₁') / ρ ^ 2`.

## Main results

* `Diagram.vec2_eq_iff`: equality of points of the plane in coordinates.
* `Diagram.contDiff_graph`, `Diagram.hasDerivAt_graph`: the graph as a smooth curve.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

/-- Two points of the plane are equal exactly if they have the same coordinates. -/
theorem vec2_eq_iff {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The graph of a smooth function, run through at constant horizontal speed, is a smooth plane
curve. -/
theorem contDiff_graph {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a u ρ : ℝ) :
    ContDiff ℝ ∞ fun w : ℝ =>
      (!₂[a + (w - u) / ρ, g (a + (w - u) / ρ)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    exact hg.comp (by fun_prop)

/-- The velocity of the graph of a function run through at constant horizontal speed. -/
theorem hasDerivAt_graph {g : ℝ → ℝ} {g' a : ℝ} (hg : HasDerivAt g g' a) (u ρ : ℝ) :
    HasDerivAt
      (fun w : ℝ => (!₂[a + (w - u) / ρ, g (a + (w - u) / ρ)] : EuclideanSpace ℝ (Fin 2)))
      !₂[1 / ρ, g' / ρ] u := by
  have h1 : HasDerivAt (fun w : ℝ => a + (w - u) / ρ) (1 / ρ) u :=
    (((hasDerivAt_id u).sub_const u).div_const ρ).const_add a
  have h2 : HasDerivAt (fun w : ℝ => g (a + (w - u) / ρ)) (g' * (1 / ρ)) u := by
    have h3 : HasDerivAt g g' (a + (u - u) / ρ) := by simpa using hg
    exact h3.comp u h1
  have h4 := (h1.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (h2.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  have h5 : (fun w : ℝ =>
      (!₂[a + (w - u) / ρ, g (a + (w - u) / ρ)] : EuclideanSpace ℝ (Fin 2))) =
      fun w => (a + (w - u) / ρ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        g (a + (w - u) / ρ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext w
    ext k
    fin_cases k <;> simp
  have h6 : (!₂[1 / ρ, g' / ρ] : EuclideanSpace ℝ (Fin 2)) =
      (1 / ρ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (g' * (1 / ρ)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext k
    fin_cases k <;> simp [div_eq_mul_inv]
  rw [h5, h6]
  exact h4

end Diagram
