import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs of the unit circle by their angles

The arcs `t ↦ ζ₀ e^{isℓt}` of the unit circle are the curves `t ↦ e^{i (φ + t ψ)}` of the complex
plane.
-/

namespace SharedLemmasB.CircleArc

/-- The arc of angle `ψ` from `e^{iφ}`, in the complex plane. -/
theorem coe_circleArc_exp (φ ψ t : ℝ) :
    (circleArc (Circle.exp φ) 1 ψ t : ℂ) = Complex.exp ((φ + t * ψ) * Complex.I) := by
  rw [circleArc, ← Circle.exp_add, Circle.coe_exp]
  push_cast
  ring_nf

/-- A curve in the complex plane is an arc of the unit circle exactly when it runs from an angle
`φ` to the angle `φ + ψ` at constant speed. -/
theorem exists_eq_circleArc_iff (γ : ℝ → ℂ) :
    (∃ ζ₀ s ℓ, ∀ t, γ t = circleArc ζ₀ s ℓ t) ↔
      ∃ φ ψ : ℝ, ∀ t : ℝ, γ t = Complex.exp ((φ + t * ψ) * Complex.I) := by
  constructor
  · rintro ⟨ζ₀, s, ℓ, h⟩
    refine ⟨Complex.arg ζ₀, s * ℓ, fun t => ?_⟩
    rw [h, ← coe_circleArc_exp, Circle.exp_arg, circleArc, circleArc, one_mul]
  · rintro ⟨φ, ψ, h⟩
    exact ⟨Circle.exp φ, 1, ψ, fun t => by rw [h, coe_circleArc_exp]⟩

end SharedLemmasB.CircleArc
