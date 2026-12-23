import Canon.Other.Proofs.FiniteType.CasimirTensor
import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra
import Mathlib.Analysis.Complex.Basic

/-!
# The Casimir tensor of a simple Lie algebra

The complex Lie algebra of a Cartan datum has an invariant symmetric form fixed by the symmetrisers;
its Casimir tensor is the tensor used in the Knizhnik–Zamolodchikov equations and in the R-matrix
of the quantum group with the same symmetrisers.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

variable {I : Type*} [DecidableEq I]

/-- `t` is the Casimir tensor of the Lie algebra of `D`: the tensor of the invariant symmetric
form `B` with `d_i B(e_i, f_i) = 1` for every `i`, for which the simple coroots satisfy
`B(h_i, h_j) = a i j / d j`.


-/
def IsStandardCasimir (D : CartanDatum I)
    (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) : Prop :=
  ∃ B : D.lieAlgebra ℂ →ₗ[ℂ] D.lieAlgebra ℂ →ₗ[ℂ] ℂ,
    (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
      (∀ i, (D.d i : ℂ) * B (D.lieE ℂ i) (D.lieF ℂ i) = 1) ∧ IsCasimirTensor B t

end Canon.FiniteType

end
