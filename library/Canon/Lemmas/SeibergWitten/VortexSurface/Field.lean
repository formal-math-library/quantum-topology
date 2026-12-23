/-
An explicit field near a holomorphic curve that nearly solves the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Vortices along holomorphic curves

Let `σ` be a section of the line bundle `v σ = σ n` over the product of the line with a
three-manifold, for a unit field `v` on the slices. Its zeros carry a field that looks like a vortex
across them and like the unit spinor `σ / |σ|` elsewhere. With the first correction it is given by a
formula without any cut-off, and so are its errors in the Seiberg-Witten equations.

One-forms on the product are quaternions, with the component along the line as real part.

## Main definitions

* `SeibergWitten.VortexSurface.pathDirac`, `SeibergWitten.VortexSurface.pathCurvature`: the Dirac
  operator and the self-dual part of the curvature on the product.
* `SeibergWitten.VortexSurface.vacuumForm`: the connection for which `σ / |σ|` is harmonic.
* `SeibergWitten.VortexSurface.vortexForm`, `SeibergWitten.VortexSurface.vortexSpinor`: the field.
* `SeibergWitten.VortexSurface.correctedSpinor`: a correction for the curvature far from the zeros.
-/

open Manifold MonopoleFloer
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The gradient of a path of functions. -/
def pathGradient (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :
    ℍ[ℝ] :=
  ∑ k, pathDeriv e f t y (unit k) • unit k

/-- The components of the imaginary part. -/
def imPart (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)

/-- The Dirac operator on the product, for the connection with the one-form `P`. -/
def pathDirac (P φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  deriv (fun s => φ s y) t - dirac he u y 0 (φ t y) (fun i => frameDeriv e i (φ t) y) -
    (1 / 2 : ℝ) • (star (P t y) * φ t y * imQ (direction he u y))

/-- The self-dual part of the curvature on the product, for the connection with the one-form `P`. -/
def pathCurvature (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  imQ fun k => deriv (fun s => imPart (P s y) k) t - frameDeriv e k (fun z => (P t z).re) y +
    starCurvature he u (fun z => imPart (P t z)) y k

/-- The one-form of the connection for which the spinor `σ / |σ|` solves the Dirac equation. -/
def vacuumForm (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (‖σ t y‖ ^ 2)⁻¹ • star (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y) -
    2 * (pathDirac he u 0 σ t y * imQ (direction he u y) * star (σ t y)))

/-- The quotient of the derivative of a radial function and the radius. -/
def slope (g : ℂ → ℝ) (r : ℝ) : ℝ := deriv (fun s : ℝ => g s) r / r

/-- The connection of the vortex along the zeros of `σ`, in lengths `ρ⁻¹`. Near the zeros it is
close to the connection with the one-form `P`. -/
def vortexForm (g : ℂ → ℝ) (ρ : ℝ) (P σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  P t y + 2 * (imQ (v t y) * pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y) -
    (2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖)) •
      (σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y))

/-- The spinor of the vortex along the zeros of `σ`, in lengths `ρ⁻¹`, with the correction `B`. -/
def vortexSpinor (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (σ B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • σ t y +
    (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • B t y

/-- The spinor `φ` with the correction that changes `φ n φ*` by `d` where it is `2 κ ρ² v`. -/
def correctedSpinor (κ ρ : ℝ) (v d : ℝ → Y → Fin 3 → ℝ) (φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  φ t y - (4 * κ * ρ ^ 2)⁻¹ • (imQ (d t y) * imQ (v t y) * φ t y)

end SeibergWitten.VortexSurface
