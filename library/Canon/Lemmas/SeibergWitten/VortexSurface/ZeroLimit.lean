/-
Solutions of the Seiberg-Witten equations whose zeros have a limit.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Solutions whose zeros have a limit

Let the perturbations `W i` of the Seiberg-Witten equations on the product of a line with a
three-manifold grow like `r i`. We consider solutions whose energy is at most a multiple of `r i`,
and whose zeros tend to those of a fixed section. We also consider paths that solve the equations
only over a part of the three-manifold.

## Main definitions

* `SeibergWitten.VortexSurface.HasZeroLimit`: such solutions.
* `SeibergWitten.VortexSurface.HasZeroLimitOver`: such solutions over a part of the three-manifold.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The paths `z i` solve the equations with the perturbations `W i`, their energy is at most
`E * r i`, and their zeros tend to those of `σ`. -/
structure HasZeroLimit (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (E : ℝ) (r : ℕ → ℝ) (W : ℕ → ℝ → Y → Fin 3 → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop where
  eventually_flow : ∀ᶠ i in atTop, IsSmoothFamily (z i) ∧
    ∀ t, timeDeriv 1 (z i) t = -gradient he u (fun _ => (W i t, 0)) (z i t)
  eventually_integral_le : ∀ᶠ i in atTop, ∀ S : ℝ, ∫ t in (-S)..S, ∫ y,
    ‖extendedSection ((0, timeDeriv 1 (z i) t) : Extended Y) y‖ ^ 2 ∂frameVolume e ≤ E * r i
  eventually_isVacuumOff (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, IsVacuumOff (W i) σ (r i) δ fun t => (z i t).2

/-- Over `O` the paths `z i` solve the equations with the perturbations `W i`, and their zeros tend
to those of `σ`. Their energy is at most `E * r i`. -/
structure HasZeroLimitOver (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (O : Set Y) (E : ℝ) (r : ℕ → ℝ)
    (W : ℕ → ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (z : ℕ → ℝ → MonopoleFloer.Field Y) :
    Prop where
  eventually_flow : ∀ᶠ i in atTop, IsSmoothFamily (z i) ∧ ∀ t, ∀ y ∈ O,
    let x := gradient he u (fun _ => (W i t, 0)) (z i t)
    (timeDeriv 1 (z i) t).1 y = -x.1 y ∧ (timeDeriv 1 (z i) t).2 y = -x.2 y
  eventually_integral_le : ∀ᶠ i in atTop, ∀ S : ℝ, ∫ t in (-S)..S, ∫ y,
    ‖extendedSection ((0, timeDeriv 1 (z i) t) : Extended Y) y‖ ^ 2 ∂frameVolume e ≤ E * r i
  eventually_isVacuumOff (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, ∀ t, ∀ y ∈ O, δ ≤ ‖σ t y‖ →
    √(W i t y ⬝ᵥ W i t y) ≤ ‖(z i t).2 y‖ ^ 2 + δ * r i

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {E : ℝ} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {z : ℕ → ℝ → MonopoleFloer.Field Y}

/-- Solutions over a part of the three-manifold. -/
theorem HasZeroLimit.over (h : HasZeroLimit he u E r W σ z) (O : Set Y) :
    HasZeroLimitOver he u O E r W σ z where
  eventually_flow := h.eventually_flow.mono fun _ hi => ⟨hi.1, fun t y _ =>
    ⟨congrFun (congrArg Prod.fst (hi.2 t)) y, congrFun (congrArg Prod.snd (hi.2 t)) y⟩⟩
  eventually_integral_le := h.eventually_integral_le
  eventually_isVacuumOff δ hδ := (h.eventually_isVacuumOff δ hδ).mono fun _ hi t y _ => hi t y

theorem HasZeroLimitOver.mono {O O' : Set Y} (h : HasZeroLimitOver he u O E r W σ z)
    (hO : O' ⊆ O) : HasZeroLimitOver he u O' E r W σ z where
  eventually_flow := h.eventually_flow.mono fun _ hi => ⟨hi.1, fun t y hy => hi.2 t y (hO hy)⟩
  eventually_integral_le := h.eventually_integral_le
  eventually_isVacuumOff δ hδ :=
    (h.eventually_isVacuumOff δ hδ).mono fun _ hi t y hy => hi t y (hO hy)

end SeibergWitten.VortexSurface
