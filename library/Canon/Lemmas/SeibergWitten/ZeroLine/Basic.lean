/-
The Seiberg-Witten equations near a line on which the perturbation vanishes.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Solutions along a line of zeros

On the product of a line and the plane consider a large perturbation along the field with the
component `c` along the line and `2 i m z̄` across it. For `c = 0` it vanishes on the line. A
solution that does not change along the line consists of a connection and two parts `α`, `β` of the
spinor on the plane with `ᾱ β = m z̄`, so exactly one of them has a zero. We take `α = z exp g` and
`β = m exp (-g)`. The letters are those of `VortexLine.Basic`: for `c = 1` and `m = 0` the solution
is the radial vortex of degree one.

## Main definitions

* `SeibergWitten.ZeroLine.IsPotential`: the functions `g`.
* `SeibergWitten.ZeroLine.hessian`: the linearised equations on the plane.
-/

open Complex Filter InnerProductSpace SeibergWitten.PlaneVortex SeibergWitten.VortexLine Topology
open scoped ComplexConjugate ContDiff Laplacian

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The function `g` gives a solution on the plane, with the parts `α = z exp g` and
`β = m exp (-g)` of the spinor: the curvature of `realConnection g` is `κ (c - |α|² + |β|²)`, and
`|α|² - |β|²` tends to `c` at infinity. -/
structure IsPotential (κ c : ℝ) (m : ℂ) (g : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  laplacian_eq : ∀ z, Δ g z =
    κ * (‖z‖ ^ 2 * Real.exp (2 * g z) - ‖m‖ ^ 2 * Real.exp (-(2 * g z)) - c)
  tendsto : Tendsto (fun z => ‖z‖ ^ 2 * Real.exp (2 * g z) - ‖m‖ ^ 2 * Real.exp (-(2 * g z)))
    (cocompact ℂ) (𝓝 c)

/-- The part `β = m exp (-g)` of the spinor. -/
def betaSection (m : ℂ) (g : ℂ → ℝ) (z : ℂ) : ℂ := m * Real.exp (-g z)

/-- The linearised equations on the plane at a pair of `α` and `β`: the part which belongs to the
equations along the line. -/
def hessianFirst (κ : ℝ) (q α β : ℂ → ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  adjointLinearised κ q α y z + bracketFirst κ (x z) !₂[0, β z]

/-- The linearised equations on the plane at a pair of `α` and `β`: the part which belongs to the
equations in the plane. -/
def hessianSecond (κ : ℝ) (q α β : ℂ → ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  linearised κ q α x z - (√(2 * κ) : ℂ) • !₂[I * β z * conj (y z 1), I * β z * conj (y z 0)]

/-- The linearised equations on the plane at the solution with the potential `g`. -/
def hessian (κ : ℝ) (m : ℂ) (g : ℂ → ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2
    (hessianFirst κ (realConnection g) (profileSection g) (betaSection m g) x y z,
      hessianSecond κ (realConnection g) (profileSection g) (betaSection m g) x y z)

end SeibergWitten.ZeroLine
