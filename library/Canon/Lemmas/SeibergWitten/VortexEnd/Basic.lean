/-
The linearised Seiberg-Witten equations near ends of curves with many sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential

/-!
# Ends with many sheets

Several sheets of a holomorphic curve may tend to one elliptic orbit. The product of the line with
a tube about the orbit is flat, and it is the quotient of `ℂ × ℂ` by the map
`(b, z) ↦ (b + i τ, exp (-i φ) z)`. In lengths `ρ⁻¹` the sheets are the zeros of a polynomial `P b`
in `z` that is holomorphic in `b`. If a real function `g` is close to the potential of `P b` in each
fibre, then the section `P exp g` is close to a vortex there.

The linearised equation with its gauge condition acts on pairs of fields as in `PlaneVortex.Basic`.
We write down its adjoint, and the fields that a change of the polynomial gives.

## Main definitions

* `SeibergWitten.VortexEnd.IsSheets`: the sheets.
* `SeibergWitten.VortexEnd.sheetPolynomial`: the polynomials.
* `SeibergWitten.VortexEnd.IsNearPotential`: functions close to their potentials.
* `SeibergWitten.VortexEnd.adjointFirst`, `SeibergWitten.VortexEnd.adjointSecond`: the adjoint of
  the linearised equation.
* `SeibergWitten.VortexEnd.IsEndField`: fields on the quotient with compact support.
* `SeibergWitten.VortexEnd.mode`: the variation of the section along a polynomial.
-/

open Complex Filter Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The functions `a i` are the sheets of a curve over the cylinder `{S < re b}` with period `i τ`.
They tend to zero, and their distances are comparable to their size. Several of them may be zero. -/
structure IsSheets (τ φ S : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ) : Prop where
  differentiableOn (i : Fin m) : DifferentiableOn ℂ (a i) {b | S < b.re}
  exists_apply_add : ∃ σ : Equiv.Perm (Fin m), ∀ i b, S < b.re →
    a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b
  tendsto (i : Fin m) : Tendsto (a i) (comap re atTop) (𝓝 0)
  exists_le : ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → ∀ b, S < b.re → c * ‖a i b‖ ≤ ‖a i b - a j b‖

/-- The monic polynomial with the zeros `ρ a i`. -/
def sheetPolynomial (ρ : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ) (b : ℂ) : ℂ[X] :=
  ∏ i, (X - C (ρ * a i b))

/-- On the cylinder `{S < re b}`, in lengths `ρ⁻¹`, the function `g` is within `ε` of the potentials
of the polynomials `P b`, with two derivatives. -/
structure IsNearPotential (κ ρ τ φ S ε : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2) {p | S < p.1.re}
  apply_add (b z : ℂ) : S < b.re → g (b + τ * I) (exp (-(φ * I)) * z) = g b z
  norm_le (n : ℕ) (b z : ℂ) : n ≤ 2 → S < b.re → ‖iteratedFDeriv ℝ n (fun p : ℂ × ℂ =>
    g (p.1 / ρ) p.2 - potential κ (P (p.1 / ρ)) p.2) (ρ * b, z)‖ ≤ ε

/-- The section `P exp g`. -/
def endSection (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) (b z : ℂ) : ℂ := (P b).eval z * Real.exp (g b z)

/-- The operator `∂₁ + i ∂₂` along the first factor, on pairs of a function and a section. -/
def baseBar (g : ℂ → ℂ → ℝ) (x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[2 * wirtingerBar (fun c => x c z 0) b,
    dbar (realConnection fun c => g c z) (fun c => x c z 1) b]

/-- The operator `∂₁ - i ∂₂` along the first factor, on pairs of a function and a section. -/
def baseDel (g : ℂ → ℂ → ℝ) (x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[2 * wirtinger (fun c => x c z 0) b,
    del (realConnection fun c => g c z) (fun c => x c z 1) b]

/-- The first part of the adjoint of the linearised equation. -/
def adjointFirst (κ ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ)
    (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • adjointLinearised κ (realConnection (g b)) (endSection P g b) (u b) z - baseDel g r b z

/-- The second part of the adjoint of the linearised equation. -/
def adjointSecond (κ ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ)
    (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • linearised κ (realConnection (g b)) (endSection P g b) (r b) z - baseBar g u b z

/-- The field is smooth, its support is compact in the quotient and lies over `{S < re b}`, and its
two components have the weights `k` and `l` under the rotation. -/
structure IsEndField (τ φ S : ℝ) (k l : ℤ) (x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2
  apply_add (b z : ℂ) : x (b + τ * I) (exp (-(φ * I)) * z) =
    !₂[exp (-(k * φ * I)) * x b z 0, exp (-(l * φ * I)) * x b z 1]
  eq_zero : ∃ S' R : ℝ, S < S' ∧ ∀ b z : ℂ, b.re ≤ S' ∨ R ≤ b.re ∨ R ≤ ‖z‖ → x b z = 0

/-- The integral over the quotient. -/
def endIntegral (τ : ℝ) (f : ℂ → ℂ → ℝ) : ℝ := ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, ∫ z, f ⟨s, t⟩ z

/-- A function of the section that vanishes near its zeros and is one where the section is large. -/
def cutoff (w : ℂ) : ℝ := Real.smoothTransition (4 * ‖w‖ ^ 2 - 1)

/-- The variation of the section `P exp g` along the polynomial `R`, up to a change of gauge: it
vanishes where the section is large. -/
def mode (κ : ℝ) (P : ℂ[X]) (g : ℂ → ℝ) (R : ℂ[X]) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  let χ : ℂ → ℂ := fun w => cutoff (P.eval w * Real.exp (g w))
  !₂[I / √(2 * κ) * (2 * wirtingerBar χ z * (R.eval z / P.eval z)),
    (1 - χ z) * (R.eval z * Real.exp (g z))]

end SeibergWitten.VortexEnd
