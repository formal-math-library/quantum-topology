/-
Operators on the product of the dual of an object and the object, as maps of endomorphisms.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily

/-!
# Operators on `V* ⊗ V` as maps of the endomorphisms of `V`

Let `η` be the coevaluation of an object `V` of finite rank of `Rep_q(G)`.  Each vector of `V ⊗ V*`
is `(y ⊗ 1) R η` for exactly one endomorphism `y` of `V`.  So an operator on `V* ⊗ V` acts on the
endomorphisms of `V`, after the exchange of the factors.

* `StatementNotions.SmallHopf.drag`: the action.
* `StatementNotions.SmallHopf.drag_mul`: it is multiplicative.
-/

open TensorProduct QuantumGroup ChainFactorization FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

-- the dual object carries the dual space up to unfolding
set_option backward.isDefEq.respectTransparency false

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)
  (V : FreeLusztigRep G ℂ q)

/-- An operator `β` on `V* ⊗ V` as a map of the endomorphisms of `V`: it is applied to the vector
`(y ⊗ 1) R η` of `V ⊗ V*`, with the factors exchanged, where `η` is the coevaluation. -/
def drag : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V →ₗ[ℂ]
    Module.End ℂ V.obj.V →ₗ[ℂ] Module.End ℂ V.obj.V :=
  LinearMap.mk₂ ℂ (fun β y => QuantumDModule.coevContract ℂ V.obj.V
    ((TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ β *
      y.rTensor (dualObj V).obj.V * rMatrix D V (dualObj V)) *
        Ring.inverse (QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V))))
    (fun β β' y => by simp [add_mul]) (fun c β y => by simp)
    (fun β y y' => by simp [LinearMap.rTensor_add, add_mul, mul_add])
    (fun c β y => by simp [LinearMap.rTensor_smul])

/-- The contraction of `R` with the coevaluation is invertible. -/
theorem isUnit_coevContract_rMatrix : haveI : Module.Finite ℂ V.obj.V := V.property.1
    IsUnit (QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V))) :=
  ShortProofs.CharacterVariety.Model.isUnit_coevContract (isRMatrixFamily_rFamily D) V

theorem coevContract_rTensor_mul (y : Module.End ℂ V.obj.V)
    (Z : Module.End ℂ (V.obj.V ⊗[ℂ] (dualObj V).obj.V)) :
    haveI : Module.Finite ℂ V.obj.V := V.property.1
    QuantumDModule.coevContract ℂ V.obj.V (y.rTensor (dualObj V).obj.V * Z) =
      y * QuantumDModule.coevContract ℂ V.obj.V Z := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h := QuantumDModule.coevContract_map_mul y LinearMap.id Z
  rwa [show QuantumDModule.untranspose ℂ V.obj.V LinearMap.id = 1 from
    QuantumDModule.untranspose_transpose LinearMap.id, mul_one] at h

theorem drag_mul_coevContract (β : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V)
    (y : Module.End ℂ V.obj.V) : haveI : Module.Finite ℂ V.obj.V := V.property.1
    drag D V β y * QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V)) =
      QuantumDModule.coevContract ℂ V.obj.V ((TensorProduct.comm ℂ (dualObj V).obj.V
        V.obj.V).conjAlgEquiv ℂ β * y.rTensor (dualObj V).obj.V * rMatrix D V (dualObj V)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine (mul_assoc _ _ _).trans ?_
  rw [Ring.inverse_mul_cancel _ (isUnit_coevContract_rMatrix D V), mul_one]

/-- The defining property: `drag β y` belongs to the vector of `y`, moved by `β`. -/
theorem rTensor_drag (β : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V)
    (y : Module.End ℂ V.obj.V) : haveI : Module.Finite ℂ V.obj.V := V.property.1
    (drag D V β y).rTensor (dualObj V).obj.V
        (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1)) =
      (TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ β
        (y.rTensor (dualObj V).obj.V (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1))) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine LinearMap.tensorDualToEnd_injective (k := ℂ) (V := V.obj.V) ?_
  exact (coevContract_rTensor_mul V (drag D V β y) (rMatrix D V (dualObj V))).trans
    (drag_mul_coevContract D V β y)

/-- `drag β y` is the only endomorphism with this property. -/
theorem drag_eq_of_rTensor_eq {β : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V}
    {y z : Module.End ℂ V.obj.V} (h : haveI : Module.Finite ℂ V.obj.V := V.property.1
    z.rTensor (dualObj V).obj.V (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1)) =
      (TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ β
        (y.rTensor (dualObj V).obj.V (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1)))) :
    drag D V β y = z := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine (isUnit_coevContract_rMatrix D V).mul_left_injective ?_
  change drag D V β y * _ = z * _
  rw [drag_mul_coevContract, ← coevContract_rTensor_mul]
  exact congrArg (LinearMap.tensorDualToEnd ℂ V.obj.V) h.symm

theorem drag_mul (β β' : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V)
    (y : Module.End ℂ V.obj.V) : drag D V (β * β') y = drag D V β (drag D V β' y) := by
  refine drag_eq_of_rTensor_eq D V ?_
  rw [map_mul, Module.End.mul_apply, ← rTensor_drag, ← rTensor_drag]

theorem drag_one (y : Module.End ℂ V.obj.V) : drag D V 1 y = y :=
  drag_eq_of_rTensor_eq D V (LinearMap.congr_fun
    (map_one ((TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ)) _).symm

end StatementNotions.SmallHopf

end
