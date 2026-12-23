/-
The linearised equation near ends with many sheets, and the parts of a field along polynomials.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic

/-!
# The linearised equation near ends with many sheets

`VortexEnd.Basic` has the adjoint of the linearised Seiberg-Witten equation near an end with many
sheets. Here is the linearised equation itself. A field that solves it along the planes is given by
a polynomial. We find the coefficients of this polynomial as residues.

## Main definitions

* `SeibergWitten.VortexEnd.hessianFirst`, `SeibergWitten.VortexEnd.hessianSecond`: the linearised
  equation.
* `SeibergWitten.VortexEnd.coefficientPart`: the coefficients.
* `SeibergWitten.VortexEnd.HasRate`: ends where all sheets that are not zero decay at one rate.
* `SeibergWitten.VortexEnd.IsNonresonant`: this rate is no resonance.
-/

open Complex Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The first part of the linearised equation. -/
def hessianFirst (κ ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ)
    (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • adjointLinearised κ (realConnection (g b)) (endSection P g b) (y b) z + baseBar g x b z

/-- The second part of the linearised equation. -/
def hessianSecond (κ ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ)
    (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (ρ : ℂ) • linearised κ (realConnection (g b)) (endSection P g b) (x b) z + baseDel g y b z

/-- If `x` solves the linearised equation along a plane, then this is `-2 π` times the coefficient
of order `deg P - 1 - k` of its polynomial. The function `χ` is zero near those zeros of `P` that
count, and one far away. -/
def coefficientPart (κ : ℝ) (P : ℂ[X]) (g χ : ℂ → ℝ) (k : ℕ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) :
    ℂ :=
  let Q := P /ₘ X ^ (P.natDegree - k)
  ∫ z, ((1 - χ z) * Q.eval z * (I * √(2 * κ) * x z 0) -
    2 * wirtingerBar (fun w => (χ w : ℂ)) z * (Q.eval z / P.eval z) * (Real.exp (-g z) * x z 1))

/-- The functions `χ` for the coefficients: for the first `n` of them all zeros count, for the
others the zero at the origin alone. -/
def partCutoff (P : ℂ[X]) (g : ℂ → ℝ) (n k : ℕ) (z : ℂ) : ℝ :=
  if k < n then cutoff (P.eval z * Real.exp (g z)) else cutoff z

/-- There are `n` sheets that decay at the rate `μ`. The others are zero. -/
def HasRate (μ S : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ (Z : Finset (Fin m)) (C : ℝ), Z.card = n ∧ (∀ i ∉ Z, ∀ b : ℂ, S < b.re → a i b = 0) ∧
    ∀ i ∈ Z, ∀ b : ℂ, S < b.re → Real.exp (-(μ * b.re)) ≤ C * ‖a i b‖ ∧
      ‖a i b‖ ≤ C * Real.exp (-(μ * b.re))

/-- The sheets `a` that are not zero decay at one rate. Between zero and the weights with this rate
there is no resonance of the rotation `φ` in the period `τ`. -/
def IsNonresonant (τ φ S : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ) : Prop :=
  ∃ (μ : ℝ) (n : ℕ), 0 < μ ∧ HasRate μ S a n ∧ ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℤ,
    τ * (min k n * μ * x) ≠ (k + 1) * φ + 2 * Real.pi * N

end SeibergWitten.VortexEnd
