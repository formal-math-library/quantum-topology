import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.Links3.Proofs.SpinSystem.TemperleyLieb
import Canon.Published3.SpinSystem.TensorLattice

/-!
# The tensor λ-lattice

The proofs build the λ-lattice of the infinite tensor power of the `n × n` matrices on the algebra
`TensorTower n`.  It is isomorphic to the official one: the isomorphism of the two versions of the
infinite tensor power carries the algebras of the intervals, the Jones projections and the trace to
one another.

## Main results

* `Published3.Links.SpinSystem.tensorLattice_isomorphic`
-/

namespace Published3.Links.SpinSystem

/-- **The tensor λ-lattices** of the proofs and of the official version are isomorphic. -/
theorem tensorLattice_isomorphic (n : ℕ) [NeZero n] :
    (LambdaLattice.tensorLattice n).Isomorphic (Published3.tensorLattice n) := by
  refine ⟨towerEquiv n, fun i j x => (towerEquiv_mem_supportedOn_iff x).symm, fun j => ?_,
    normalizedTrace_towerEquiv⟩
  refine (towerEquiv_jones j).trans ?_
  cases j <;> rfl

end Published3.Links.SpinSystem
