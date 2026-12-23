/-
The Seiberg-Witten equations near a vortex along a closed orbit with linear flow.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Basic

/-!
# Vortices along a line

On the product of a line and the plane consider the orthonormal frame of `∂ₜ + A(t) z`, `1` and `i`,
where `A(t) z = i ν(t) z + μ(t) z̄`. A large perturbation `r` along the first field makes the
Seiberg-Witten equations concentrate on the line: in the plane a solution is near a vortex, in lengths
`ρ⁻¹` with `r = 2 κ ρ²`. A field is the vortex plus a pair `(x, y)`: `x` has the variations of the
connection along the plane and of the part `α` of the spinor, `y` has those of the connection along
the line, with a multiplier of gauge fixing as real part, and of the part `β`.

## Main definitions

* `SeibergWitten.VortexLine.flow`: the linear vector field `A z`.
* `SeibergWitten.VortexLine.transport`, `SeibergWitten.VortexLine.cotransport`: its covariant
  derivative on the pairs `x` and `y`.
* `SeibergWitten.VortexLine.lineFirst`, `SeibergWitten.VortexLine.lineSecond`: the equations.
* `SeibergWitten.VortexLine.IsDecaying`: fields which decay exponentially off the line.
* `SeibergWitten.VortexLine.IsProfile`: the radial vortices of degree one.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The linear vector field `i ν z + μ z̄` of the plane. It has no divergence. -/
def flow (ν : ℝ) (μ z : ℂ) : ℂ := I * ν * z + μ * conj z

/-- The covariant derivative of a section along a vector, for the connection `d - i a` with
`q = a 1 + i a i`. -/
def along (q η : ℂ → ℂ) (v z : ℂ) : ℂ := (v * del q η z + conj v * dbar q η z) / 2

/-- The derivative of a pair of a one-form and a section along the linear vector field. -/
def transport (q : ℂ → ℂ) (ν : ℝ) (μ : ℂ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[fderiv ℝ (fun w => x w 0) z (flow ν μ z) - I * ν * x z 0 + μ * conj (x z 0),
    along q (fun w => x w 1) (flow ν μ z) z]

/-- The derivative of a pair of a function and a section of the second type along the linear vector
field. -/
def cotransport (q : ℂ → ℂ) (ν : ℝ) (μ : ℂ) (y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[fderiv ℝ (fun w => y w 0) z (flow ν μ z),
    along q (fun w => y w 1) (flow ν μ z) z - I * ν * y z 1]

/-- The bilinear terms of the equations for the spinor and the connection along the line. -/
def bracketFirst (κ : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (√(2 * κ) : ℂ) • !₂[I * conj (x 1) * y 1, I * conj (x 0) * y 1 - I * y 0 * x 1]

/-- The bilinear terms of the vortex equations. -/
def bracketSecond (κ : ℝ) (x y x' y' : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (√(2 * κ) : ℂ) • !₂[I / 2 * (x 1 * conj (x' 1) - y 1 * conj (y' 1)),
    -(I * x 0 * x' 1) - I * conj (y 0) * y' 1]

/-- The equations for the derivatives along the line, at the vortex plus `(x, y)`. -/
def lineFirst (κ : ℝ) (q α : ℂ → ℂ) (ρ : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ)
    (x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (t : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  I • (deriv (fun s => x s z) t + transport q (ν t) (μ t) (x t) z +
      flow (ν t) (μ t) z • translationMode κ q α z) +
    (ρ : ℂ) • (adjointLinearised κ q α (y t) z + bracketFirst κ (x t z) (y t z))

/-- The vortex equations with gauge fixing, at the vortex plus `(x, y)`. -/
def lineSecond (κ : ℝ) (q α : ℂ → ℂ) (ρ : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ)
    (x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (t : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • (linearised κ q α (x t) z + bracketSecond κ (x t z) (y t z) (x t z) (y t z)) -
    I • (deriv (fun s => y s z) t + cotransport q (ν t) (μ t) (y t) z)

/-- The field is smooth and decays exponentially off the line with all its derivatives. -/
def IsDecaying (x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ p : ℝ × ℂ,
    ‖iteratedFDeriv ℝ n (fun p : ℝ × ℂ => x p.1 p.2) p‖ ≤ C * Real.exp (-c * ‖p.2‖)

/-- The section `z exp g` of a radial vortex of degree one. -/
def profileSection (g : ℂ → ℝ) (z : ℂ) : ℂ := z * Real.exp (g z)

/-- The function `g` gives a radial vortex of degree one with its zero at the origin. -/
structure IsProfile (κ : ℝ) (g : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  eq_of_norm_eq : ∀ z w, ‖z‖ = ‖w‖ → g z = g w
  isVortex : IsVortex κ (realConnection g) (profileSection g)

end SeibergWitten.VortexLine
