import Canon.NumberTheory.GaloisRepresentation.Unramified
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Eisenstein
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Frobenius

open scoped MatrixGroups
open CongruenceSubgroup NumberField

noncomputable section

namespace TaylorWiles

variable (ℓ N : ℕ) (good : Prop) [Decidable good] (S : Finset ℕ)

/-- The level `N_Σ = ℓ^δ N(ρ̄) ∏_{p ∈ Σ−{ℓ}} p^{dim ρ̄^{I_p}} = ℓ^δ N(ρ̄) ∏_{p ∈ Σ−{ℓ}} p²`
(`dim ρ̄^{I_p} = 2` as `Σ ⊆ Σ_ρ̄`), for the residual characteristic `ℓ`, the prime-to-`ℓ`
conductor `N = N(ρ̄)`, `good` the assertion that `ρ̄|G_ℓ` is good, and `δ = 0` if `ρ̄` is good and
`ℓ ∉ Σ`, `δ = 1` otherwise.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formula (4.2.1), p. 112.
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
def level : ℕ :=
  ℓ ^ (if good ∧ ℓ ∉ S then 0 else 1) * N * ∏ p ∈ S.erase ℓ, p ^ 2

/-- The group `Γ = Γ₀(N_Σ)` attached to `Σ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formula (4.2.1), p. 112.
Catalogue: nt-con-the-level-n-and-group-0-n-attached-to-a-set-of-primes. -/
abbrev gamma0Level : Subgroup SL(2, ℤ) :=
  Gamma0 (level ℓ N good S)

/-- The set `Q = {q ∈ Σ : q ≡ 1 mod ℓ}` of auxiliary primes of an admissible `Σ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formulas (4.2.2)-(4.2.3), p. 114.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
def auxPrimes : Finset ℕ :=
  S.filter (· ≡ 1 [MOD ℓ])

/-- The modulus `M = ∏_{p ∈ Σ−Q} p² · ∏_{q ∈ Q} q`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formula (4.2.4), p. 114.
Catalogue: nt-con-the-group-0-n-1-m-for-the-twisted-variant. -/
def auxModulus : ℕ :=
  (∏ p ∈ S \ auxPrimes ℓ S, p ^ 2) * ∏ q ∈ auxPrimes ℓ S, q

/-- `Γ = Γ₀(N_∅) ∩ Γ₁(M)` (`= Γ₁(M) ∩ Γ₀(N_∅)`, `CongruenceSubgroup.Gamma1Gamma0`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formula (4.2.4), p. 114.
Catalogue: nt-con-the-group-0-n-1-m-for-the-twisted-variant. -/
def gammaTwisted : Subgroup SL(2, ℤ) :=
  Gamma1Gamma0 (auxModulus ℓ S) (level ℓ N good ∅)

/-- `Γ' = Γ₀(N_∅) ∩ Γ_H(M)`, `H` the `ℓ`-Sylow subgroup of `(ℤ/Mℤ)ˣ` (`ZMod.sylowUnits`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formula (4.2.5), p. 118.
Catalogue: nt-con-the-group-0-n-h-m-auxiliary-primes. -/
def gammaAux : Subgroup SL(2, ℤ) :=
  Gamma0 (level ℓ N good ∅) ⊓ GammaH (auxModulus ℓ S) (ZMod.sylowUnits (auxModulus ℓ S) ℓ)

/-- The modular curve `X = Γ \ ℍ*` of `Γ = Γ₀(N_∅) ∩ Γ₁(M)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 120, prose (Differentials).
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
abbrev curve : Type :=
  ModularCurve.XOf (gammaTwisted ℓ N good S)

/-- The modular curve `X' = Γ' \ ℍ*` of `Γ' = Γ₀(N_∅) ∩ Γ_H(M)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 120, prose (Differentials).
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
abbrev auxCurve : Type :=
  ModularCurve.XOf (gammaAux ℓ N good S)

/-- See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 120, prose (Differentials).
Catalogue: nt-con-the-modular-curves-x-and-x-associated-to-and. -/
def curve.toAuxCurve (h : gammaTwisted ℓ N good S ≤ gammaAux ℓ N good S) :
    curve ℓ N good S → auxCurve ℓ N good S :=
  Quotient.map' id fun _ _ ⟨⟨γ, hγ⟩, e⟩ => ⟨⟨γ, h hγ⟩, e⟩

variable {k : Type*} [Field k]

/-- Condition (4.2.2) at `p` on `g = ρ̄(Frob_p)`: its eigenvalues `α, β` satisfy
`α/β ≠ p^{±1}`, i.e. `(pα − β)(α − pβ) ≠ 0`, i.e. `p·tr(g)² ≠ (p + 1)²·det(g)`; for
`det g = p` invertible this is (4.2.3), `tr(g)² ≠ (p + 1)²`. The source's requirement that
`α, β` lie in `k` is the separate splitting clause of `IsAdmissible`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formulas (4.2.2)-(4.2.3), p. 114.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
def IsAdmissibleFrobenius (p : ℕ) (g : GL (Fin 2) k) : Prop :=
  (p : k) * (g : Matrix (Fin 2) (Fin 2) k).trace ^ 2 ≠
    ((p : k) + 1) ^ 2 * (g : Matrix (Fin 2) (Fin 2) k).det

/-- `Σ` is admissible for the twisted variant: a finite set of primes in `Σ_ρ̄ − {ℓ}` (primes
`p ≠ ℓ` at which `ρ̄` is unramified; `GaloisRepresentation.IsUnramifiedAt` includes `p` prime)
such that at every `p ∈ Σ` the eigenvalues of `ρ̄(Frob_p)` lie in `k` (its characteristic
polynomial splits over `k`) and satisfy (4.2.2), for every arithmetic Frobenius `σ` (Mathlib's
`IsArithFrobAt`: `σ x ≡ x^p` mod `P` on `𝓞 ℚ̄`) at every prime `P` of `𝓞 ℚ̄` over `p`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.2, formulas (4.2.2)-(4.2.3), p. 114.
Catalogue: nt-def-admissible-set-of-primes-for-the-twisted-variant-distinct-ei. -/
def IsAdmissible [TopologicalSpace k] (ρ : GaloisRepresentation k 2) : Prop :=
  ∀ p ∈ S, p ≠ ℓ ∧ ρ.IsUnramifiedAt p ∧
    ∀ (P : Ideal (𝓞 (AlgebraicClosure ℚ))) (σ : Gal(AlgebraicClosure ℚ/ℚ)), P.IsPrime →
      P.under ℤ = Ideal.span {(p : ℤ)} → IsArithFrobAt ℤ σ P →
        (ρ σ : Matrix (Fin 2) (Fin 2) k).charpoly.Splits ∧ IsAdmissibleFrobenius p (ρ σ)

end TaylorWiles
