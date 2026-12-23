import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixAction
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The operator of the R-matrix on two modules of type one

`Canon.LusztigSpecialisation.rMatrixOperator` is the action of the quasi-R-matrix on a tensor
product of two modules of Lusztig's specialisation at `ζ`, followed by the scalar `r ^ (L (x, y))`
on the product of the weight spaces of weights `x` and `y`, where `L` is the denominator of the form
on the weight lattice. It is the action of the official R-matrix
`QuantumGroup.RestrictedUq.rMatrix`, whose parameter `s` has `s ^ D = ζ` for the determinant `D` of
the Cartan matrix, when `r = s ^ (D / L)`. Over an algebraically closed field every `r` has this
form.

## Main results

* `rMatrixOperator_eq`: the two operators agree.
* `exists_zpow_index_div_eq`: over an algebraically closed field every parameter `r` is covered.
-/

noncomputable section

namespace Published3.Links.RMatrixOperator

open QuantumGroup RestrictedUq TensorProduct
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (IsTypeOne rMatrixOperator isRMatrixAction_rMatrixOperator)

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [Algebra ℚ k] {w : List I}

/-- **The R-matrix of two modules.** For a reduced word `w` of the longest element, the operator
`rMatrixOperator` on the tensor product of two finite-dimensional modules of type one is the action
of the official R-matrix. -/
theorem rMatrixOperator_eq {s : kˣ} (hw : C.IsLongestWord w)
    (X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hX : IsTypeOne C.toOther (s ^ C.index) X) (hY : IsTypeOne C.toOther (s ^ C.index) Y) :
    rMatrixOperator w (s ^ (C.index / C.toOther.weightDenominator)) hX hY =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := X) (N := Y)
        (rMatrix C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w) :=
  (RMatrixAction.isRMatrixAction_iff X Y hw hX hY _).1
    (isRMatrixAction_rMatrixOperator (C.isFiniteType_toOther hw.isFiniteType)
      (C.isLongestWord_toOther hw) hX hY
      (Published2.Links.QuantumGroup.zpow_index_div_pow hw.isFiniteType))

omit [CharZero k] [Algebra ℚ k] in
/-- Over an algebraically closed field every parameter `r` of `rMatrixOperator` has the form
`s ^ (D / L)` needed in `rMatrixOperator_eq`. -/
theorem exists_zpow_index_div_eq [IsAlgClosed k] (hC : C.IsFiniteType) (r : kˣ) :
    ∃ s : kˣ, s ^ (C.index / C.toOther.weightDenominator) = r ∧
      s ^ C.index = r ^ C.toOther.weightDenominator := by
  obtain ⟨s, rfl⟩ := Published2.Links.QuantumGroup.exists_zpow_index_div_eq hC r
  exact ⟨s, rfl, (Published2.Links.QuantumGroup.zpow_index_div_pow hC).symm⟩

end Published3.Links.RMatrixOperator
