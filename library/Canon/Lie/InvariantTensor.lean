import Mathlib.Algebra.Lie.TensorProduct

/-!
# Symmetric invariant two-tensors of a Lie algebra

A quasitriangular Lie quasi-bialgebra in the sense of the cited passage is a Lie algebra `g`
with an element `t` of `(S² g)^g`: a tensor in `g ⊗ g` that is symmetric and invariant under the
adjoint action of `g`.

## Main definitions

* `LieAlgebra.IsSymmInvariantTensor`: the predicate that `t` is symmetric and `g`-invariant.
-/

open scoped TensorProduct

namespace LieAlgebra

/-- A tensor `t` in `g ⊗ g` is symmetric and invariant: it is fixed by the exchange of the two
factors and it is killed by every `x` in `g` acting by `x · (a ⊗ b) = ⁅x, a⁆ ⊗ b + a ⊗ ⁅x, b⁆`.
Such a `t` makes `(g, t)` a quasitriangular Lie quasi-bialgebra.

See more: egno-tensor-categories p.285 -/
def IsSymmInvariantTensor (k : Type*) [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (t : g ⊗[k] g) : Prop :=
  TensorProduct.comm k g g t = t ∧ ∀ x : g, ⁅x, t⁆ = 0

end LieAlgebra
