/-
The isotopy of the sides that carries the bottom circle to three floors.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThreeFloors
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Step
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.StraightClosure

/-!
# The twist at three floors

An isotopy of the sides may carry the bottom circle to the polygon of any heights whose integral
parts are three floors. A circle homotopic to such a polygon is then a carried bottom circle.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.HasThreeTwist`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {L A A' D F : Set M} {α β : Fin 3 → ℤ}

/-- For heights of period `β 0 + α 0 I` with three floors, an isotopy of the sides carries the
bottom circle, run once round, to a loop homotopic to their polygon in the level. -/
def LevelFrame.HasThreeTwist (Φ : LevelFrame L A A' D F α β) (q r : Fin 3) : Prop :=
  ∀ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + α 0 / β 0) → (∀ m, ∀ z : ℤ, h m ≠ z) →
    IsThreeFloors α (β 0) q r (fun m => ⌊h m⌋) →
    ∃ (g : M ≃ₜ M) (θ γ γ₁ : ℝ → L), IsSideIsotopy L A A' g ∧ Continuous θ ∧ Periodic θ 1 ∧
      (∀ s t, θ s = θ t → ∃ j : ℤ, t = s + j) ∧ (D ∩ L = range fun t => (θ t : M)) ∧
      (∀ t, (γ t : M) = Φ.chart (heightLine (β 0) h t)) ∧ (∀ t, (γ₁ t : M) = g (θ t)) ∧
      Surface.LoopHomotopic γ γ₁

end Manifold3.SeifertIsotopy

end
