/-
Perturbations which are a cosine on a circle of flat connections.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.MonopoleFloer.Reducible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A circle of flat connections

If the harmonic one-forms of a closed three-manifold have dimension one, the flat connections of a
torsion class are a circle up to gauge.  With the gradient of the cosine of the coordinate on this
circle as perturbation, two of them are left, and in both directions one path leads from the first
to the second.

## Main definitions

* `MonopoleFloer.IsCosineAt he q h`: the perturbation is this gradient at the reducible pairs.
* `MonopoleFloer.coordinateForm e h`: the one-form along which the coordinate grows with speed one.
* `MonopoleFloer.halfTurn e h`: the coordinate along the paths.
-/

open scoped Manifold ContDiff Real
open Set Manifold Manifold.FrameHodge MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (q : Field Y → Field Y)
  (h : Y → Fin 3 → ℝ)

/-- The harmonic forms are the multiples of `h`, whose periods on the gauge transformations are the
integers.  At the reducible pairs the perturbation `q` is the gradient of the cosine of the
coordinate which belongs to `h`. -/
structure IsCosineAt : Prop where
  ne_zero : h ≠ 0
  span_eq : Submodule.span ℝ {h} = harmonicForms he
  exists_eq_period {g : Y → ℂ} : g ∈ gaugeGroup Y → ∃ m : ℤ,
    ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h y k ∂frameVolume e = m
  exists_gauge (m : ℤ) : ∃ g ∈ gaugeGroup Y,
    ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h y k ∂frameVolume e = m
  eq_coordinatePerturbation {a : Y → Fin 3 → ℝ} : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
    q (a, 0) = coordinatePerturbation e ![h] (fun x => Real.cos (2 * π * x 0)) (a, 0)

variable (e)

/-- The square integral of the one-form `h`. -/
def formLengthSq : ℝ := ∫ y, ∑ k, h y k ^ 2 ∂frameVolume e

/-- The multiple of `h` whose coordinate is one. -/
def coordinateForm : Y → Fin 3 → ℝ := (-2 / formLengthSq e h) • h

/-- The solution of `x' = 2 π |h|² sin (2 π x)` that goes from `0` to `1 / 2`. -/
def halfTurn (t : ℝ) : ℝ := Real.arctan (Real.exp (4 * π ^ 2 * formLengthSq e h * t)) / π

end MonopoleFloer
