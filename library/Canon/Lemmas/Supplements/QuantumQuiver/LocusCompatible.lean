/-
Quantum Frobenius on the functions of the open locus of a quiver and the two reductions.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusSemiInvariants
import Canon.Lemmas.ShortProofs.QuiverSheaf.QuantumAlgebra

/-!
# Quantum Frobenius and the two reductions

Quantum Frobenius on the functions of `M_fr(Q, d)°` has all that the sheaf of the reduced quantum
algebra asks of a map from a commutative algebra.

## Main results

* `Supplements.reductionCompatible_locusFrobenius`: it is central, takes the fibre of the moment
  map over `ξ ^ ℓ` into the quantum moment ideal at `ξ`, and semi-invariants to semi-invariants.
-/

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverSheaf

namespace Supplements

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

/-- **Quantum Frobenius on `O(M_fr(Q, d)°)` is compatible with the two reductions.** -/
theorem reductionCompatible_locusFrobenius (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ) :
    ReductionCompatible hℓ hℓ1 hq ξ θ (FramedLocusRing.action Q d)
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ)
      (locusFrobenius Q d hℓ hℓ1 hq) where
  central z := Subalgebra.mem_center_iff.2 fun b => (locusFrobenius_comm hℓ hℓ1 hq z b).symm
  fibre _ hz := locusFrobenius_mem_momentIdeal hℓ hℓ1 hq ξ hz
  semi := locusFrobenius_mem_semiInvariants hℓ hℓ1 hq

end Supplements
