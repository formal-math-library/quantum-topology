/-
Systems of linearised monopole equations with unknowns and equations for functions, and their signs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Signed systems of linearised equations

The linearised monopole equations along a flow line near a holomorphic curve get further unknowns
and equations, which are given by functions. They are made complex linear at some times. Then they
are invertible, and their sign is the one of the curve.

## Main definitions

* `SeibergWitten.VortexSurface.HasSystemSign`: the sign of a set of systems.
* `SeibergWitten.VortexSurface.IsSignedSystem`: systems of linearised monopole equations which have
  a sign.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open FurtherProofs.InstantonKnot (sign)
open FurtherProofs.PropertyP (approximable)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The set `𝒮` of systems with unknowns and equations for functions has the sign `ς`. This is the
relative sign of two of them, which are complex linear at different times, for all operators that
are invertible with the systems in `𝒮`. -/
structure HasSystemSign (v : Y → Fin 3 → ℝ) (s₀ : ℝ) (χ : ℝ → Y → ℝ) (c F F' F₁ : FunctionBorder Y)
    (ς : ℤ) (𝒮 : (ℝ → ℝ) → (b : FunctionBorder Y) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop) :
    Prop where
  nonneg : 0 ≤ s₀
  before {s s' : ℝ} : s₀ ≤ s → s + s₀ ≤ s' →
    𝒮 (timeSwitch (-s') (-s)) ((translationBorder v χ).before F F' s s') 0
  after {s s' : ℝ} : s₀ ≤ s → s₀ ≤ s' → 𝒮 (timeSwitch (-s') s) (F₁.after (c.double (-v)) F' s s') 0
  sign_eq {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {D : ℝ → E →L[ℝ] H}
    {κ : (ℝ → Y → ℍ[ℝ]) → H} {π : (ℝ → Y → ℍ[ℝ]) → E →L[ℝ] ℝ} : ContinuousOn D (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, D t - D 0 ∈ approximable E H) →
    (∀ h h' (t : ℝ), IsTestField univ h → IsTestField univ h' →
      κ (h + t • h') = κ h + t • κ h' ∧ π (h + t • h') = π h + t • π h') →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ b X, 𝒮 (fun s => (1 - t) * timeSwitch (-2 * s₀) (-s₀) s +
      t * timeSwitch (-2 * s₀) s₀ s) b X → (b.lift (D t) κ π X).IsInvertible) →
    sign (((translationBorder v χ).before F F' s₀ (2 * s₀)).lift (D 0) κ π 0)
      ((F₁.after (c.double (-v)) F' s₀ (2 * s₀)).lift (D 1) κ π 0) = ς

/-- Systems `𝒮` of linearised equations at the path `z`, with unknowns and equations for functions,
which can be solved up to small errors. If some of them become complex linear at more times, their
sign is `ς`. -/
structure IsSignedSystem [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (r δ a s₀ K : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (χ : ℝ → Y → ℝ) (c F F' F₁ : FunctionBorder Y) (ς : ℤ)
    (𝒮 : (ℝ → ℝ) → (b : FunctionBorder Y) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop) : Prop
    extends HasSystemSign v s₀ χ c F F' F₁ ς 𝒮 where
  isSwitch {θ : ℝ → ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ} : 𝒮 θ b X →
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ ∀ t, θ t ∈ Icc 0 1
  isBounded {θ : ℝ → ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ} : 𝒮 θ b X →
    b.m ≤ K ∧ b.n = b.m + 1 ∧ b.IsBounded e univ K ∧ ∀ i j, |X i j| ≤ K
  isBorderedOnto {θ : ℝ → ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ} :
    𝒮 θ b X → IsBorderedOnto he u v r (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
      (fun t => (z t).2) θ δ b ((a ^ 2)⁻¹ • X) K
  integral_pos : 0 < ∫ p : ℝ × Y, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2,
    borderField r (fun t => (z t).2) (fun t y => χ t y • imQ (v y)) p.1 p.2⟫
      ∂(volume.prod (frameVolume e))

end SeibergWitten.VortexSurface
