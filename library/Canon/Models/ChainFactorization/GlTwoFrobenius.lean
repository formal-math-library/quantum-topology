/-
The quantum Frobenius homomorphism of GL_2 has its laws.
-/
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.QuantumGroup.GlDatum

/-!
# The quantum Frobenius homomorphism of `GL_2`

A model for the tests of equivariance through quantum Frobenius.

* `ChainFactorization.isQuantumFrobenius_gl_two`: at a primitive root of odd order `ℓ > 1` the
  quantum Frobenius homomorphism of `GL_2` has its two laws.
-/

namespace ChainFactorization

open QuantumGroup

/-- At a primitive root of unity of odd order `ℓ > 1` the quantum Frobenius homomorphism of
`GL_2` has its two laws. -/
theorem isQuantumFrobenius_gl_two {l : ℕ} (hl : Odd l) (hl1 : 1 < l) {q : ℂˣ}
    (hq : IsPrimitiveRoot (q : ℂ) l) :
    (ReductiveDatum.gl 2).IsQuantumFrobenius q ((ReductiveDatum.gl 2).quantumFrobenius q) :=
  have ho : orderOf q = l := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
    ⟨ho ▸ hl1, ho ▸ hl, fun _ => Nat.coprime_one_right _⟩

end ChainFactorization
