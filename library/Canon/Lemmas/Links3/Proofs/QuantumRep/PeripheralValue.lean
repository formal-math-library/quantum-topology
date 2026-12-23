import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Colour
import Canon.QuantumRep.Colour
import Mathlib.Tactic.Ring

/-!
# The scalar of a small loop around a coloured point

Some proofs write the scalar by which a small loop around a point of colour `c` acts as
`Canon.QuantumRep.meridianEigenvalue A c`, for a unit `A` of a commutative ring.  Over a field it is
the official `QuantumRep.peripheralValue A c`.
-/

namespace Published3.Links.PeripheralValue

/-- **The scalar of a small loop around a coloured point.**  For a unit `A` of a field the value of
the proofs is the official one. -/
theorem meridianEigenvalue_eq {K : Type*} [Field K] (A : Kˣ) (c : ℕ) :
    Canon.QuantumRep.meridianEigenvalue A c = QuantumRep.peripheralValue (A : K) c := by
  rw [Canon.QuantumRep.meridianEigenvalue, QuantumRep.peripheralValue, ← inv_pow]
  push_cast
  ring

end Published3.Links.PeripheralValue
