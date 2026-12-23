/-
The coefficients of the expansions of the monodromy and the eigenvalues of the Cartan currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.Currents

/-!
# Loop Cartan elements and spectral sets

`GTL.loopPsi ρ P K s i n` is the `n`-th coefficient of the expansion of the monodromy of `ξ_i`
at `exp (2πiu) = ∞` (for `s = true`) or `0` (for `s = false`).  `GTL.eigenSet ρ i` is the set of
zeros and poles of the eigenvalues of `ξ_i(u)`.
-/

noncomputable section

open Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*}

section

variable [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  (ρ : Yangian C ħ →ₐ[ℂ] A) (P : I → Finset ℂ) (K : ℕ)

/-- The coefficient `Ψ^s_{i, sn}` of the expansion of the monodromy: `exp (± πiħ ξ_{i,0})` for
`n = 0`, and `± 2πiħ` times the residue sum of degree `± n` otherwise. -/
def loopPsi (s : Bool) (i : I) (n : ℕ) : cartan ρ :=
  if n = 0 then NormedSpace.exp ((sgn s * (π * Complex.I)) • xiResidue ρ i)
  else (sgn s * (2 * π * Complex.I * ħ)) • residueSum ρ P K i (if s then (n : ℤ) else -(n : ℤ))

end

section

variable [Ring A] [Algebra ℂ A] (ρ : Yangian C ħ →ₐ[ℂ] A)

/-- The zeros and poles of the eigenvalues of `ξ_i(u)` acting on `A` by left multiplication. -/
def eigenSet (i : I) : Set ℂ :=
  {z | ∃ (γ : ℕ → ℂ) (a : A), a ≠ 0 ∧ (∀ r, xiSeq ρ i r * a = γ r • a) ∧
    (z ∈ RationalSeries.poles γ ∨ 1 + ħ * RationalSeries.value γ z = 0)}

end

end QuantumGroup.GTL
