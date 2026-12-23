/-
Approximate trajectories near which there are solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# Approximate trajectories

## Main definition

* `SeibergWitten.VortexSurface.IsApproximateLine`: a pair on the product with the line that solves
  the equations up to a small error, does not depend on the time at the ends, and at which the
  linearised equation is uniformly onto
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The pair `(A, φ)` nearly solves the equations with the perturbation `w`, and the linearised
equation is uniformly onto. After the time `ρ ^ τ` and before `-ρ ^ τ` the pair and the planes `m`
are constant. -/
structure IsApproximateLine (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (τ ρ : ℝ)
    (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  eq_end (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) (t : ℝ) (ht : ρ ^ τ ≤ t) (y : Y) :
    m (s * t) y = m (s * ρ ^ τ) y ∧ A (s * t) y = A (s * ρ ^ τ) y ∧ φ (s * t) y = φ (s * ρ ^ τ) y
  isUniformlyOnto : IsUniformlyOnto he u v m τ ρ (fun _ _ => 1) A φ
  norm_le (t : ℝ) (y : Y) : ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
    ‖pathError he u w A φ t y‖ ≤ ρ ^ (1 + τ)
  windowMean_le (s : ℝ) : windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)

end SeibergWitten.VortexSurface
