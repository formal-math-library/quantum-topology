/-
Holomorphic curves in the product of the line with a three-manifold as zeros of spinors.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Curves as zeros of spinors

Let `Y` be a three-manifold with an orthonormal frame `e` and a unit field `v`. We read the tangent
vectors of the product `ℝ × Y` as quaternions, with the component along the line as real part. Then
left multiplication by `v` is an almost complex structure.

The spinors `σ` with `v σ = σ n` are a complex line bundle. If at its zeros the derivative of a
section is complex linear, then the zeros are a holomorphic curve, oriented as such. The derivative
identifies the normal bundle of the curve with the line bundle, so normal fields are sections of the
latter.

Solutions of the Seiberg-Witten equations for a large perturbation along `v` look like vortices
along such curves, and like the unit spinor `σ / |σ|` elsewhere.

## Main definitions

* `SeibergWitten.VortexSurface.pathDeriv`: derivatives of functions on `ℝ × Y` along quaternions.
* `SeibergWitten.VortexSurface.IsCurveSection`: these sections.
* `SeibergWitten.VortexSurface.HasEnd`: sections that converge exponentially at one end.
* `SeibergWitten.VortexSurface.normalOperator`: the linearised equation of the curves.
* `SeibergWitten.VortexSurface.IsRetraction`: retractions of a tube onto the curve.
-/

open Manifold
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The derivative of a path of functions along the tangent vector of `ℝ × Y` with components
`h`. -/
def pathDeriv (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : ℝ → Y → W) (t : ℝ) (y : Y) (h : ℍ[ℝ]) : W :=
  h.re • deriv (fun s => f s y) t + h.imI • frameDeriv e 0 (f t) y +
    h.imJ • frameDeriv e 1 (f t) y + h.imK • frameDeriv e 2 (f t) y

/-- The units `1`, `i`, `j`, `k`. -/
def unit : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The tangent vector of `ℝ × Y` with components `h`. -/
def tangentVector (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (p : ℝ × Y) (h : ℍ[ℝ]) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  (h.re, h.imI • e 0 p.2 + h.imJ • e 1 p.2 + h.imK • e 2 p.2)

/-- Repeated derivatives of a path of functions along the frame of `ℝ × Y`. -/
def pathDerivs (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : ℝ → Y → W) : List (Fin 4) → ℝ → Y → W
  | [] => f
  | k :: l => fun t y => pathDeriv e (pathDerivs e f l) t y (unit k)

/-- The spinor of the section `z` of the line bundle in a linear tube. -/
def orbitSpinor (z : ℂ) : ℍ[ℝ] := ⟨0, 0, z.re, -z.im⟩

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The part of the derivative of `σ` that is not complex linear. -/
def defect (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ℍ[ℝ] :=
  pathDeriv e σ t y (imQ (v y) * h) + imQ (v y) * pathDeriv e σ t y h

/-- A smooth section of the line bundle `v σ = σ n` whose derivative at its zeros is complex linear
and of norm one. The zeros are a holomorphic curve. -/
structure IsCurveSection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2
  imQ_mul (t : ℝ) (y : Y) : imQ (v y) * σ t y = σ t y * imQ (direction he u y)
  defect_eq_zero (t : ℝ) (y : Y) (h : ℍ[ℝ]) : σ t y = 0 → defect e v σ t y h = 0
  sum_norm_sq (t : ℝ) (y : Y) : σ t y = 0 → ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 = 2

/-- The section `σ` tends to `x` exponentially for large times, with all derivatives. -/
def HasEnd (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (x : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ δ > 0, ∀ l : List (Fin 4), ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ y,
    ‖pathDerivs e (fun s z => σ s z - x z) l t y‖ ≤ C * Real.exp (-(δ * t))

/-- The normal vector along which the derivative of `σ` at a zero is `w`. -/
def normalVector (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y)
    (w : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ k, ⟪pathDeriv e σ t y (unit k), w⟫ • unit k

/-- The linearised equation of the holomorphic curves at the zeros of `σ`, for the normal field that
is given by the section `η`, on a tangent vector `h` of the curve. -/
def normalOperator (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ)
    (σ η : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ℍ[ℝ] :=
  defect e v η t y h -
    pathDeriv e (fun s z => defect e v σ s z h) t y (normalVector e σ t y (η t y))

/-- The map `foot` retracts the tube where `|σ| < d` onto the zeros of `σ`, along surfaces that are
normal to them and on which `σ` is a coordinate. In the frame its differential is `B`, with bounded
derivatives of all orders. -/
structure IsRetraction (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (B : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  pos : 0 < d
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ foot
    {p | ‖σ p.1 p.2‖ < d}
  eq_zero (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) : σ (foot p).1 (foot p).2 = 0
  eq_self (p : ℝ × Y) (hp : σ p.1 p.2 = 0) : foot p = p
  mfderiv_apply (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot p (tangentVector e p h) =
      tangentVector e (foot p) (B p.1 p.2 h)
  apply_normalVector (t : ℝ) (y : Y) (w : ℍ[ℝ]) (h0 : σ t y = 0) :
    B t y (normalVector e σ t y w) = 0
  exists_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖σ t y‖ < d → ‖pathDerivs e B l t y‖ ≤ C
  exists_norm_le : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖B t y h‖ + ‖pathDeriv e σ t y h‖)

end SeibergWitten.VortexSurface
