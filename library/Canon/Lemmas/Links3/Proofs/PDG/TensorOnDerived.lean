/-
Tensoring with a p-DG module on homotopy and derived categories, in the proofs and officially.
-/
import Canon.Published3.PDG.DerivedTensor

/-!
# Tensoring with a p-DG module on homotopy and derived categories

The proofs on p-DG algebras tensor with a fixed p-DG module on the homotopy categories and on the
derived categories.  Both functors are the official ones.

## Main results

* `Published3.Links.TensorOnDerived.homotopyTensor_eq`, `derivedTensor_eq`
-/

noncomputable section

namespace Published3.Links.TensorOnDerived

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ}
  (B : _root_.PDG.Alg k p δ) [Fact p.Prime] [CharP k p] (M : _root_.PDG.Mod A)

/-- Tensoring on the homotopy categories in the proofs is the official functor. -/
theorem homotopyTensor_eq :
    _root_.PDG.Mod.homotopyTensor (B := B) M =
      Published3.PDG.homotopyTensor.obj ((_root_.PDG.toHomotopy A).obj M) := rfl

/-- Tensoring on the derived categories in the proofs is the official functor. -/
theorem derivedTensor_eq :
    _root_.PDG.Mod.derivedTensor (B := B) M = Published3.PDG.derivedTensor M := rfl

end Published3.Links.TensorOnDerived
