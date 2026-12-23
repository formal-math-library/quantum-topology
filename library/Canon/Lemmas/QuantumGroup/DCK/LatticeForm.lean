/-
The lattice datum of the weights of a reductive group.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization.Lattice
import Canon.QuantumGroup.ReductiveDatum

/-!
# The lattice datum of the weights of a reductive group

A reductive group `G` has the lattice datum `ReductiveDatum.weightDatum`.  The torus elements `K_x`
of its specialised form `Uq.latticeSpecialization` are indexed by the weights `x` of `G`.
-/

noncomputable section

namespace QuantumGroup

/-- The lattice datum of the weights of `G`: the element `K_i` belongs to the simple root `α_i`,
and `K_x E_i = q ^ B(x, α_i) • E_i K_x`. -/
def ReductiveDatum.weightDatum {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) : LatticeDatum G.cartan Λ :=
  LatticeDatum.mk G.root G.rootPairing fun i j => by
    rw [G.rootPairing_root, G.cartan.symm]

end QuantumGroup

end
