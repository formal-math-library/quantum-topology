import Canon.Lemmas.Links3.Proofs.QuantumGroup.BraidAutomorphism
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Hexagon

/-!
# The legs of the tensor powers of a quantum group

The proof of the hexagon identities of the quasi-R-matrix writes `Canon.QuantumGroup.Leg` for one
factor of a tensor power of the quantum group of the root lattice.  It is the official quantum group
of the root lattice.

## Main results

* `Published3.Links.TensorLeg.exists_algEquiv`
-/

namespace Published3.Links.TensorLeg

open _root_.QuantumGroup

/-- **A leg of a tensor power** is isomorphic to the official quantum group of the root lattice, by
an isomorphism that keeps the generators. -/
theorem exists_algEquiv {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ) :
    ∃ e : Canon.QuantumGroup.Leg D q ≃ₐ[k]
        Uq k q (_root_.QuantumGroup.RootDatum.rootLattice (RootDatum.cartanDatum D)),
      (∀ i, e (Canon.QuantumGroup.E i) = Uq.E k q _ i) ∧
      (∀ i, e (Canon.QuantumGroup.F i) = Uq.F k q _ i) ∧
      ∀ γ, e (Canon.QuantumGroup.K γ) = Uq.K k q _ γ :=
  ⟨BraidAutomorphism.rootLatticeEquiv D q, BraidAutomorphism.rootLatticeEquiv_E q,
    BraidAutomorphism.rootLatticeEquiv_F q, BraidAutomorphism.rootLatticeEquiv_K q⟩

end Published3.Links.TensorLeg
