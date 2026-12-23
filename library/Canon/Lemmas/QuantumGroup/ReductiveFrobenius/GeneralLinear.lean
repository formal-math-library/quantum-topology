/-
Roots of unity for the quantum Frobenius homomorphism of the general linear group.
-/
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.GlDatum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of unity for the quantum Frobenius homomorphism of `GL_N`

* `QuantumGroup.ReductiveDatum.isFrobeniusOrder_gl`: every root of unity of odd order above one is
  allowed.
-/

namespace QuantumGroup.ReductiveDatum

/-- At a root of unity of odd order above one the quantum Frobenius homomorphism of `GL_N` has
its two laws. -/
theorem isFrobeniusOrder_gl {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) : (gl N).IsFrobeniusOrder q := by
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  exact ⟨hord ▸ hℓ1, hord ▸ hℓ, fun i => Nat.coprime_one_right _⟩

end QuantumGroup.ReductiveDatum
