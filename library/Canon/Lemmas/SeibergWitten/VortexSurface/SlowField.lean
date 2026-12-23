/-
Connections and spinors that change slowly along a field of planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity

/-!
# Fields that change slowly along planes

A vortex of width `ρ⁻¹` along a surface changes quickly across the surface and slowly along it. Then
the slow and the fast parts of `VortexSurface.Parity` nearly decouple in the linearised
Seiberg-Witten equations. We write down which bounds are needed for this.

The unit quaternion `m` stands for the planes of the tangent vectors `h` with `v h = - h m`.

## Main definitions

* `SeibergWitten.VortexSurface.slowHalf`: the slow part of a variation or of a value.
* `SeibergWitten.VortexSurface.spinorDeriv`: the covariant derivative of a path of spinors.
* `SeibergWitten.VortexSurface.IsSlowAlong`: fields that change slowly along planes.
* `SeibergWitten.VortexSurface.HasMass`, `SeibergWitten.VortexSurface.IsMassiveWeight`: spinors that
  are large except on narrow sets.
* `SeibergWitten.VortexSurface.HasSlowEstimates`: the estimates for slow and fast parts.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)) (K ρ : ℝ)
  (A φ : ℝ → Y → ℍ[ℝ])

/-- The slow part of a variation for `s = 1`, and of a value of the linearised equations for
`s = -1`. -/
def slowHalf (s : ℝ) (v m n : Fin 3 → ℝ) (V : SpinorPair) : SpinorPair :=
  if 0 < s then slowPart v m n V else slowValue v m n V

/-- The derivative of the spinor `φ` along the tangent vector `h`, for the connection with the
one-form `A` and the trivial connection on the frame. -/
def spinorDeriv (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ℍ[ℝ] :=
  pathDeriv e φ t y h - (1 / 2 * ⟪A t y, h⟫) • (φ t y * imQ (direction he u y))

/-- On `Ω` the connection with the one-form `A` and the spinor `φ` are of size `ρ` and solve the
Seiberg-Witten equations up to terms of this size. Along the planes `m` they change slowly. -/
structure IsSlowAlong : Prop where
  dotProduct_plane (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) : m t y ⬝ᵥ m t y = 1
  norm_plane_le (t : ℝ) (y : Y) (i j : Fin 4) (hp : (t, y) ∈ Ω) :
    ‖pathDeriv e m t y (unit i)‖ ≤ K ∧ ‖pathDerivs e m [i, j] t y‖ ≤ K * ρ
  norm_le (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) : ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ
  along_le (t : ℝ) (y : Y) (h : ℍ[ℝ]) (hp : (t, y) ∈ Ω)
    (hh : imQ (v t y) * h = -(h * imQ (m t y))) : |⟪A t y, h⟫| ≤ K * ‖h‖ ∧
      ‖pathDeriv e A t y h‖ ≤ K * ρ * ‖h‖ ∧ ‖pathDeriv e φ t y h‖ ≤ K * ρ * ‖h‖ ∧
      ∀ i, |⟪pathDeriv e A t y (unit i), h⟫| ≤ K * ρ * ‖h‖
  norm_betaPart_le (t : ℝ) (y : Y) (i : Fin 4) (hp : (t, y) ∈ Ω) :
    ‖betaPart (v t y) (direction he u y) (φ t y)‖ ≤ K ∧
      ‖pathDeriv e (fun s z => betaPart (v s z) (direction he u z) (φ s z)) t y (unit i)‖ ≤ K * ρ
  norm_pathDirac_le (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) : ‖pathDirac he u A φ t y‖ ≤ K * ρ
  exists_pathCurvature_le (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) :
    ∃ q : ℝ, 0 ≤ q ∧ ‖pathCurvature he u A t y + q • imQ (v t y)‖ ≤ K * ρ

/-- On `Ω` the spinor `φ` is large and nearly parallel where the function `w` is large in comparison
with `ρ⁻¹`. -/
structure IsMassiveWeight (w : ℝ → Y → ℝ) : Prop where
  abs_le (t : ℝ) (y : Y) (i : Fin 4) (hp : (t, y) ∈ Ω) :
    |w t y| ≤ K ∧ |pathDeriv e w t y (unit i)| ≤ K
  le_norm (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) (hw : K ≤ ρ * |w t y|) : ρ ≤ K * ‖φ t y‖ ∧
    2 * ∑ i, ‖spinorDeriv he u A φ t y (unit i)‖ ≤ ‖φ t y‖ ^ 2

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Functions with support in `Ω` are not concentrated where the spinor `φ` is smaller than `ρ`. -/
def HasMass (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) : Prop :=
  ∀ f : ℝ → Y → ℝ, IsTestField Ω f → ρ ^ 2 * pathMean e f ^ 2 ≤
    K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
      pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2)

/-- The estimates for variations with support in `Ω` and their fast parts, with exponent four, and
for the fast parts of the values of the linearised equations. -/
structure HasSlowEstimates : Prop where
  pathFour_sq_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V) :
    pathFour e V ^ 2 ≤ K * (ρ * pathMean e V *
      (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) +
        pathMean e (pathHessian he u 1 A φ V) ^ 2)
  pathFour_fast_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V) :
    pathFour e (fun t y => V t y - slowPart (v t y) (m t y) (direction he u y) (V t y)) ≤
      K * (pathMean e V + pathMean e (pathHessian he u 1 A φ V))
  pathMean_fast_le (U : ℝ → Y → SpinorPair) (hU : IsTestField Ω U) :
    ρ * pathMean e (fun t y => U t y - slowValue (v t y) (m t y) (direction he u y) (U t y)) ≤
      K * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U))

end SeibergWitten.VortexSurface
