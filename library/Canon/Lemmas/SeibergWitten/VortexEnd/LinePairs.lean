/-
Explicit approximate solutions of the Seiberg-Witten equations near exact solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.Columns
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam

/-!
# The explicit pairs near exact solutions

The solutions of the Seiberg-Witten equations with vortices along a surface are found near explicit
approximate solutions. We collect all choices in these approximate solutions, and what is known of
them and of the distance to the solutions.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.LineStart`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The explicit pairs `(A ρ, φ ρ)` from which the solutions `z (ρ ^ 2)` for the perturbations
`w (ρ ^ 2)` are found. They have vortices along the zeros of the section `σ`, which is a positive
multiple of `σ₀` up to terms of second order. After the time `ρ ^ τ` nothing moves, and there the
pairs are near the ends `x (ρ ^ 2)` and `y (ρ ^ 2)` of the solutions. -/
structure StillSet.LineStart {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} (N : StillSet he u J) (f : ℂ → ℝ)
    (ε : ℝ) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ) (T : ι → LinearTube e) (k m m' : ι → ℕ)
    (ν : ι → ℝ) (a : (i : ι) → Fin (m i) → ℂ → ℂ) (a' : (i : ι) → Fin (m' i) → ℂ → ℂ)
    (σ₀ : ℝ → Y → ℍ[ℝ]) (b : Fin n → ℝ → ℝ) (η : Fin n → Y → Fin 3 → ℝ)
    (w : ℝ → ℝ → Y → Fin 3 → ℝ) (x y : ℝ → MonopoleFloer.Field Y)
    (z : ℝ → ℝ → MonopoleFloer.Field Y) where
  /-- The length of the times in which the pieces of the pairs overlap. -/
  l : ℝ
  /-- The distance from the zeros at which `σ` is a multiple of `σ₀`. -/
  ε' : ℝ
  /-- The time after which the pairs in the tubes are those of the sheets at the ends. -/
  S : ℝ
  /-- The radius of the tubes about multiple zeros. -/
  r : ℝ
  /-- The constant in the estimates. -/
  K : ℝ
  /-- Nothing moves after the time `ρ ^ τ`. -/
  τ : ℝ
  /-- The exponent in the distance from the pairs to the solutions. -/
  τ' : ℝ
  /-- The distance from the pairs to the explicit vortices is at most `C / ρ`. -/
  C : ℝ
  /-- A section with the zeros of `σ₀`. -/
  σ : ℝ → Y → ℍ[ℝ]
  /-- The one-form in the explicit vortices. -/
  P : ℝ → Y → ℍ[ℝ]
  /-- The second part of the spinors in the explicit vortices. -/
  B : ℝ → Y → ℍ[ℝ]
  /-- The set where `σ` is smaller than `d` is a tube about the zeros. -/
  d : ℝ
  /-- The retraction of this tube onto the zeros. -/
  foot : ℝ × Y → ℝ × Y
  /-- The differential of the retraction. -/
  R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]
  /-- The direction of the perturbation. -/
  unit : ℝ → ℝ → Y → Fin 3 → ℝ
  /-- The tangent planes of the surface. -/
  plane : ℝ → ℝ → Y → Fin 3 → ℝ
  /-- The forms of the pairs. -/
  A : ℝ → ℝ → Y → ℍ[ℝ]
  /-- The spinors of the pairs. -/
  φ : ℝ → ℝ → Y → ℍ[ℝ]
  /-- The variations that lead from the pairs to the solutions. -/
  X : ℝ → ℝ → Y → SpinorPair
  /-- The variations at early times. -/
  X₁ : ℝ → Y → SpinorPair
  /-- The variations at late times. -/
  X₂ : ℝ → Y → SpinorPair
  l_pos : 0 < l
  ε'_pos : 0 < ε'
  r_pos : 0 < r
  τ_pos : 0 < τ
  τ_le : τ ≤ τ'
  τ'_le : τ' ≤ 1 / 16
  isCurveSetting : IsCurveSetting he u v
    (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B d foot R
  isTransverseSection : IsTransverseSection he u v σ
  isSteady (j : Fin 3) : IsSteady e (![σ, P, B] j)
  isPositiveMultiple : IsPositiveMultiple
    (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) ε' σ₀ σ
  isJoined : N.IsJoined (interior N.carrier) v μ σ P B
  eventually_isStart : ∀ᶠ ρ in atTop,
    IsMovingStart he u (w (ρ ^ 2)) (unit ρ) (plane ρ) K τ ρ (fun _ _ => 1)
      (fun i => clockField he (b i) (η i)) (A ρ) (φ ρ) ∧
    IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C / ρ) ε ε' K f σ P B a a' (A ρ) (φ ρ) ∧
    HasColumns he u n (A ρ) (φ ρ)
  eventually_isNearbyLine : ∀ᶠ ρ in atTop,
    HasMonopoleEnds he u (w (ρ ^ 2)) (x (ρ ^ 2)) (y (ρ ^ 2)) ∧
    IsMovingLine he u (w (ρ ^ 2)) (x (ρ ^ 2)) (y (ρ ^ 2)) (z (ρ ^ 2)) ∧
    IsNearbyLine he u (unit ρ) (plane ρ) τ' ρ (fun _ _ => 1) (w (ρ ^ 2)) (A ρ) (φ ρ) (X ρ)
      (z (ρ ^ 2))
  eventually_isNearbyEnd : ∀ᶠ ρ in atTop,
    ∀ p ∈ ({(-ρ ^ τ, X₁ ρ, x (ρ ^ 2)), (ρ ^ τ, X₂ ρ, y (ρ ^ 2))} :
        Set (ℝ × (Y → SpinorPair) × MonopoleFloer.Field Y)),
      FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (ρ ^ 2) p.1, 0)) p.2.2 ∧
      IsMovingStart he u (fun _ => w (ρ ^ 2) p.1) (fun _ => unit ρ p.1) (fun _ => plane ρ p.1) K τ ρ
        (fun _ _ => 1) ![] (fun _ => A ρ p.1) (fun _ => φ ρ p.1) ∧
      IsNearbyEnd e τ' ρ (A ρ p.1) (φ ρ p.1) p.2.1 p.2.2

end SeibergWitten.VortexEnd
