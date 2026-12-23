/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.RootSystem.WeylDenominatorNeZero

/-!
# The trace of `K_ν` as a value of the formal character

For an element `ν` of the root lattice, `e^μ ↦ ζ ^ (μ | ν)` is a ring homomorphism from the
group ring of the weight lattice (`QuantumGroup.expEval` at the additive form
`QuantumGroup.CartanDatum.weightPairing`).  The trace of `K_ν` on a finite-dimensional
representation of type 1 of the restricted quantum group is the value of its formal character
under this homomorphism (`QuantumGroup.RestrictedUq.trace_K_eq_expEval_character`).
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {V : Type*}
  [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- The trace of `K_ν`, `ν` in the root lattice, on a finite-dimensional representation of
type 1 is the value of its formal character at `e^μ ↦ ζ ^ (μ | ν)`. -/
theorem trace_K_eq_expEval_character [Module.Finite k V] (hρ : IsTypeOne ρ) (ν : I →₀ ℤ) :
    LinearMap.trace k V (ρ (K (RootDatum.rootLattice C) k ζ ν)) =
      expEval ζ (C.weightPairing ν) (character ρ) := by
  rw [trace_K_eq_finsum ρ hρ ν, expEval_apply]
  rfl

end QuantumGroup.RestrictedUq
