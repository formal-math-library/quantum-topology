/-
The coordinate weight lattice under the former name of lattice data.
-/
import Canon.QuantumGroup.RootDatum
import Canon.Lemmas.QuantumGroup.CartanDatum

/-!
# The coordinate weight lattice under the former name of lattice data

`RootDatum.weightLattice C` abbreviates `LatticeDatum.weightLattice C`, the lattice data of the
weight lattice in the coordinates `λ ↦ (⟨λ, α_i^∨⟩)_i`, for the tests that state their results
under the former name `QuantumGroup.RootDatum` of lattice data.
-/

namespace QuantumGroup

namespace RootDatum

variable {I : Type*} (C : CartanDatum I)

/-- The lattice data `LatticeDatum.weightLattice C` of the weight lattice in coordinates. -/
abbrev weightLattice : RootDatum C (I → ℤ) :=
  LatticeDatum.weightLattice C

end RootDatum

end QuantumGroup
