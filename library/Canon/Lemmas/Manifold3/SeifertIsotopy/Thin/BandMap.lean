/-
An annulus of which both edges wrap a knot.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Cabling annuli extended to the knot

A cabling annulus of a fibre of index `α`, extended by radii of a tube to the fibre, is a map of
the strip `[-1, 1] × ℝ` of period one along it which embeds the open strip off the knot and wraps
each edge `α` times round the knot, in the same direction. At the knot its half sheets have
distinct directions which do not lie in a half space.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsBandMap`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve in space. -/
def curveVelocity (γ : ℝ → M) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)

/-- The direction in which the band leaves an edge point `(e, θ)`, `e = ±1`, into the strip. -/
def inwardDirection (a : ℝ × ℝ → M) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z ((-z.1, 0) : ℝ × ℝ)

/-- A band of period one whose edges wrap the knot `γ` of period one `α` times. -/
structure IsBandMap (γ : ℝ → M) (α : ℕ) (a : ℝ × ℝ → M) : Prop where
  two_le : 2 ≤ α
  knot_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ
  knot_period : Periodic γ 1
  knot_injective : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k
  knot_immersed : ∀ s, curveVelocity γ s ≠ 0
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a
  period : Periodic a ((0, 1) : ℝ × ℝ)
  left_edge : ∀ θ : ℝ, a (-1, θ) = γ (α * θ)
  right_edge : ∃ c : ℝ, ∀ θ : ℝ, a (1, θ) = γ (α * θ + c)
  interior_injective : ∀ z w : ℝ × ℝ, |z.1| < 1 → |w.1| < 1 → a z = a w →
    ∃ k : ℤ, w = z + (0, (k : ℝ))
  interior_off : ∀ z : ℝ × ℝ, |z.1| < 1 → a z ∉ range γ
  immersed : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z)
  spread : ∀ (s : ℝ) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), φ ≠ 0 →
    φ (curveVelocity γ s) = 0 →
    ∃ z : ℝ × ℝ, (z.1 = 1 ∨ z.1 = -1) ∧ a z = γ s ∧ φ (inwardDirection a z) < 0
  distinct_sheets : ∀ z w : ℝ × ℝ, (z.1 = 1 ∨ z.1 = -1) → (w.1 = 1 ∨ w.1 = -1) → a z = a w →
    (∀ k : ℤ, w ≠ z + (0, (k : ℝ))) → ∀ s : ℝ, γ s = a z → ∀ c d : ℝ, 0 < c →
      inwardDirection a w ≠ c • inwardDirection a z + d • curveVelocity γ s

end Manifold3.SeifertIsotopy.Thin
