import Canon.Lemmas.Links2.Proofs.QuantumGroup.RMatrixCommutor

/-!
# The R-matrix and the ribbon element on modules at a root of unity

Let `C` be a Cartan datum of finite type and `w` a reduced word of the longest element.
`Canon.LusztigSpecialisation.IsRMatrixAction` and
`Canon.LusztigSpecialisation.IsInverseRibbonAction` are predicates on endomorphisms of modules of
Lusztig's specialisation at `ζ`, with a root `r` of order `L` of `ζ`.  On finite-dimensional
modules of type one, at `ζ = s ^ D` and `r = s ^ (D / L)` with `D` the determinant of the Cartan
matrix, the first holds for the action of the official R-matrix `QuantumGroup.RestrictedUq.rMatrix`
and for no other endomorphism.  If a symmetrizer is `1`, as for all simple data, the second holds
for the official twist `QuantumGroup.RestrictedUq.twist` and for no other endomorphism.

## Main results

* `isRMatrixAction_iff`, `isInverseRibbonAction_iff`
-/

noncomputable section

namespace Published3.Links.RMatrixAction

open QuantumGroup RestrictedUq TensorProduct
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (IsRMatrixAction IsRMatrixCommutor IsInverseRibbonAction)

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [Algebra ℚ k] {s : kˣ} {w : List I}
  (X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))

/-- **The R-matrix.**  An endomorphism of `X ⊗ Y` is the action of the universal R-matrix in the
sense of `IsRMatrixAction` exactly when it is the action of the official one. -/
theorem isRMatrixAction_iff (hw : C.IsLongestWord w)
    (hX : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    (hY : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Y)
    (R : X ⊗[k] Y →ₗ[k] X ⊗[k] Y) :
    IsRMatrixAction C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X Y R ↔
      R = Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := X) (N := Y)
        (rMatrix C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w) := by
  obtain rfl := Subsingleton.elim ‹Algebra ℚ k› DivisionRing.toRatAlgebra
  have hcomm : ∀ {f g : X ⊗[k] Y →ₗ[k] X ⊗[k] Y},
      (TensorProduct.comm k X Y).toLinearMap ∘ₗ f = (TensorProduct.comm k X Y).toLinearMap ∘ₗ g →
        f = g := fun h => LinearMap.ext fun t =>
    (TensorProduct.comm k X Y).injective (LinearMap.congr_fun h t)
  have h := Published2.Links.QuantumGroup.isRMatrixCommutor_iff (s := s) hw
    (c := (TensorProduct.comm k X Y).toLinearMap ∘ₗ R)
  refine ⟨fun hR => hcomm (h.1 ⟨R, hR, rfl⟩).2.2, fun hR => ?_⟩
  obtain ⟨R', hR', e⟩ := h.2
    ⟨(isTypeOne_otherRep C _ X).2 hX, (isTypeOne_otherRep C _ Y).2 hY, congrArg _ hR⟩
  rwa [hcomm e]

/-- **The inverse of the ribbon element.**  An endomorphism of `X` is the action of the inverse of
the ribbon element in the sense of `IsInverseRibbonAction` exactly when it is the official twist. -/
theorem isInverseRibbonAction_iff (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (hX : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X) (θ : X →ₗ[k] X) :
    IsInverseRibbonAction C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X θ ↔
      θ = twist C s (otherRep C (s ^ C.index) X) w :=
  isInverseRibbonAction_iff_eq_twist hd hw X hX

end Published3.Links.RMatrixAction
