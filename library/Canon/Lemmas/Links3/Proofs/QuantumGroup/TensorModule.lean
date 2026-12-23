/-
Tensor products of modules over the quantum group.
-/
import Canon.Hopf.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorCharacter

/-!
# Tensor products of modules over the quantum group

The quantum group acts on a tensor product of two of its modules through the comultiplication. This
is the tensor product of the two representations.

## Main results

* `Published3.Links.TensorModule.tensorAction_eq`: the action on the tensor product.
* `Published3.Links.TensorModule.smul_eq`: the tensor product as a module.
-/

namespace Published3.Links.TensorModule

universe v

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ) (V W : Type v)
  [AddCommGroup V] [Module k V] [Module (Canon.QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) V]
  [AddCommGroup W] [Module k W] [Module (Canon.QuantumGroup D.rootLattice q) W]
  [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) W]

/-- The action on the tensor product of two modules is the tensor product of the representations. -/
theorem tensorAction_eq : Canon.QuantumGroup.tensorAction D q V W =
    Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :=
  rfl

/-- The module `V ⊗ W` is the tensor product with the action of the tensor product of the
representations. -/
theorem smul_eq (a : Canon.QuantumGroup D.rootLattice q)
    (x : Canon.QuantumGroup.TensorModule D q V W) :
    a • x = Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) a x :=
  rfl

end Published3.Links.TensorModule
