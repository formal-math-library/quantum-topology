import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.QuantumTorus.Ore

/-!
# Quantum tori are Ore domains

For a commutative domain `R`, a unit `q` and a biadditive integer form `ω` on an additive
commutative group `Λ` with unique sums (every lattice `E → ℤ`, `E →₀ ℤ`, `ℤ × ℤ` is one), the
quantum torus `Skein.QuantumTorus R q ω` is a domain whose non-zero elements form an Ore set.
The instances below make Mathlib's `OreLocalization` at the non-zero-divisors available, which is
the skew field of fractions `Skein.QuantumTorus.FractionField`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The basis of generators of a quantum torus is a twisted basis with structure constants
`q ^ ω u v`. -/
theorem basis_mul_basis (u v : Λ) :
    basis q ω u * basis q ω v = ((q ^ ω u v : Rˣ) : R) • basis q ω (u + v) := by
  rw [basis_apply, basis_apply, basis_apply, e_mul_e]

/-- A quantum torus over a nontrivial ring is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (QuantumTorus R q ω) :=
  ⟨⟨e q ω 0, 0, e_ne_zero 0⟩⟩

/-- A quantum torus over a domain, on a group with unique sums, has no zero divisors. -/
instance instNoZeroDivisors [IsDomain R] [UniqueSums Λ] : NoZeroDivisors (QuantumTorus R q ω) :=
  TwistedBasis.noZeroDivisors (basis q ω) (fun u v => ((q ^ ω u v : Rˣ) : R)) basis_mul_basis
    fun _ _ => Units.ne_zero _

/-- A quantum torus over a domain, on a group with unique sums, is a domain. -/
instance instIsDomain [IsDomain R] [UniqueSums Λ] : IsDomain (QuantumTorus R q ω) :=
  NoZeroDivisors.to_isDomain _

/-- The non-zero-divisors of a quantum torus over a domain form an Ore set: any two non-zero
elements have a non-zero common left multiple. -/
noncomputable instance instOreSet [IsDomain R] [UniqueSums Λ] :
    OreLocalization.OreSet (nonZeroDivisors (QuantumTorus R q ω)) :=
  TwistedBasis.oreSet (basis q ω) (fun u v => ((q ^ ω u v : Rˣ) : R)) basis_mul_basis
    fun _ _ => Units.ne_zero _

end QuantumTorus

end Skein
