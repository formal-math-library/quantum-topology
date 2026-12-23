/-
Ribbon structures in a completion coming from a ribbon element in `U ⊗ U`.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators

/-!
# The ribbon completion of a ribbon element

`Hopf.RibbonCompletion.ofRibbonElement`: for a universal R-matrix `R` in `U ⊗ U` with a ribbon
element `v`, every finite-dimensional module is in the class, `R` acts on `V ⊗ W` by its two legs,
and the ribbon element acts as `ρ v`.  If the finite-dimensional modules separate the elements of
`U`, the L-operators are `(ρ ⊗ id) R` and `(ρ ⊗ id) R₂₁` (`ofRibbonElement.lOperators`).
-/

noncomputable section

universe u v

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U} {v : U}

namespace OfRibbonElement

/-- `(ρ ⊗ id)` of a two-tensor. -/
def leg (W : FDRep k U) : U ⊗[k] U →ₐ[k] Module.End k W.V ⊗[k] U :=
  Algebra.TensorProduct.map W.ρ (AlgHom.id k U)

/-- Acting on a leg by a second module gives the action on the tensor product. -/
theorem actOn_leg (V W : FDRep k U) (r : U ⊗[k] U) :
    actOn k V.V U W.ρ (leg V r) = FDRep.tensorAction V W r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- Conjugating by the exchange turns the flipped action on `W ⊗ V` into that on `V ⊗ W`. -/
theorem conj_tensorAction (V W : FDRep k U) (r : U ⊗[k] U) :
    (TensorProduct.comm k W.V V.V).conj (FDRep.tensorAction W V r) =
      FDRep.tensorAction V W (TensorProduct.comm k U U r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => exact TensorProduct.ext' fun x y => rfl

/-- The action of a two-tensor is natural in both modules. -/
theorem map_comp_tensorAction {V W V' W' : FDRep k U} {f : V.V →ₗ[k] V'.V} {g : W.V →ₗ[k] W'.V}
    (hf : IsRepHom V.ρ V'.ρ f) (hg : IsRepHom W.ρ W'.ρ g) (r : U ⊗[k] U) :
    TensorProduct.map f g ∘ₗ FDRep.tensorAction V W r =
      FDRep.tensorAction V' W' r ∘ₗ TensorProduct.map f g := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    refine TensorProduct.ext' fun x y => ?_
    change f (V.ρ a x) ⊗ₜ[k] g (W.ρ b y) = V'.ρ a (f x) ⊗ₜ[k] W'.ρ b (g y)
    rw [hf.apply, hg.apply]

/-- The action of `U ⊗ U ⊗ U` on `(V ⊗ V') ⊗ W`. -/
def leftTriple (V V' W : FDRep k U) :
    (U ⊗[k] U) ⊗[k] U →ₐ[k] Module.End k ((V.V ⊗[k] V'.V) ⊗[k] W.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (FDRep.tensorAction V V') W.ρ)

/-- The action of `U ⊗ U ⊗ U` on `V ⊗ (W ⊗ W')`. -/
def rightTriple (V W W' : FDRep k U) :
    U ⊗[k] (U ⊗[k] U) →ₐ[k] Module.End k (V.V ⊗[k] (W.V ⊗[k] W'.V)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map V.ρ (FDRep.tensorAction W W'))

/-- On `(V ⊗ V') ⊗ W` a two-tensor acts as its coproduct in the first leg. -/
theorem tensorAction_eq_leftTriple (V V' W : FDRep k U) (r : U ⊗[k] U) :
    FDRep.tensorAction (V.tensor V') W r =
      leftTriple V V' W ((Coalgebra.comul (R := k) (A := U)).rTensor U r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- On `V ⊗ (W ⊗ W')` a two-tensor acts as its coproduct in the second leg. -/
theorem tensorAction_eq_rightTriple (V W W' : FDRep k U) (r : U ⊗[k] U) :
    FDRep.tensorAction V (W.tensor W') r =
      rightTriple V W W' ((Coalgebra.comul (R := k) (A := U)).lTensor U r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The product `R₁₃ R₂₃` on `(V ⊗ V') ⊗ W`. -/
theorem leftTriple_mul (V V' W : FDRep k U) (r s : U ⊗[k] U) :
    leftTriple V V' W (leg13 k r * leg23 k s) =
      (TensorProduct.rightComm k V.V W.V V'.V).conj
          ((FDRep.tensorAction V W r).rTensor V'.V) *
        (TensorProduct.assoc k V.V V'.V W.V).symm.conj
          ((FDRep.tensorAction V' W s).lTensor V.V) := by
  rw [map_mul]
  congr 1
  · induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.rTensor_add, hx, hy]
    | tmul a b =>
      exact TensorProduct.ext_threefold fun x y z => by
        simp [leftTriple, leg13, FDRep.tensorAction, LinearEquiv.conj_apply,
          Module.endTensorEndAlgHom_apply]
  · induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.lTensor_add, hx, hy]
    | tmul a b =>
      exact TensorProduct.ext_threefold fun x y z => by
        simp [leftTriple, leg23, FDRep.tensorAction, LinearEquiv.conj_apply,
          Module.endTensorEndAlgHom_apply]

/-- The product `R₁₃ R₁₂` on `V ⊗ (W ⊗ W')`. -/
theorem rightTriple_mul (V W W' : FDRep k U) (r s : U ⊗[k] U) :
    rightTriple V W W' (TensorProduct.assoc k U U U (leg13 k r * leg12 k s)) =
      (TensorProduct.leftComm k W.V V.V W'.V).conj
          ((FDRep.tensorAction V W' r).lTensor W.V) *
        (TensorProduct.assoc k V.V W.V W'.V).conj
          ((FDRep.tensorAction V W s).rTensor W'.V) := by
  rw [show TensorProduct.assoc k U U U (leg13 k r * leg12 k s) =
      TensorProduct.assoc k U U U (leg13 k r) * TensorProduct.assoc k U U U (leg12 k s) from
    map_mul (Algebra.TensorProduct.assoc k k k U U U) _ _, map_mul]
  congr 1
  · induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.lTensor_add, hx, hy]
    | tmul a b =>
      exact TensorProduct.ext_threefold' fun x y z => by
        simp [rightTriple, leg13, FDRep.tensorAction, LinearEquiv.conj_apply,
          Module.endTensorEndAlgHom_apply]
  · induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.rTensor_add, hx, hy]
    | tmul a b =>
      exact TensorProduct.ext_threefold' fun x y z => by
        simp [rightTriple, leg12, FDRep.tensorAction, LinearEquiv.conj_apply,
          Module.endTensorEndAlgHom_apply]

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` on three modules. -/
theorem tensorAction_tensor_left (hR : IsUniversalRMatrix k R) (V V' W : FDRep k U) :
    FDRep.tensorAction (V.tensor V') W R =
      (TensorProduct.rightComm k V.V W.V V'.V).conj
          ((FDRep.tensorAction V W R).rTensor V'.V) *
        (TensorProduct.assoc k V.V V'.V W.V).symm.conj
          ((FDRep.tensorAction V' W R).lTensor V.V) := by
  rw [tensorAction_eq_leftTriple, hR.comul_fst, leftTriple_mul]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` on three modules. -/
theorem tensorAction_tensor_right (hR : IsUniversalRMatrix k R) (V W W' : FDRep k U) :
    FDRep.tensorAction V (W.tensor W') R =
      (TensorProduct.leftComm k W.V V.V W'.V).conj
          ((FDRep.tensorAction V W' R).lTensor W.V) *
        (TensorProduct.assoc k V.V W.V W'.V).conj
          ((FDRep.tensorAction V W R).rTensor W'.V) := by
  rw [tensorAction_eq_rightTriple, ← rightTriple_mul, ← hR.comul_snd, LinearEquiv.apply_symm_apply]

end OfRibbonElement

open OfRibbonElement

/-- The ribbon completion of a universal R-matrix with a ribbon element, on all finite-dimensional
modules. -/
def ofRibbonElement (hv : IsRibbonElement k R v) : RibbonCompletion k U where
  category _ := True
  trivial_mem := trivial
  tensor_mem _ _ _ _ := trivial
  dual_mem _ _ := trivial
  prod_mem _ _ _ _ := trivial
  sub_mem _ _ _ _ _ _ := trivial
  rMatrix V W _ _ := Units.map (FDRep.tensorAction V W).toMonoidHom hv.isUnit.unit
  ribbon W _ := Units.map W.ρ.toMonoidHom hv.isUnit_ribbon.unit
  rMatrix_natural _ _ _ _ _ _ _ _ _ _ hf hg := map_comp_tensorAction hf hg R
  rMatrix_comul V W _ _ x := by
    change FDRep.tensorAction V W R * FDRep.tensorAction V W (Coalgebra.comul x) =
      actOn k V.V U W.ρ (leg V (TensorProduct.comm k U U (Coalgebra.comul x))) *
        FDRep.tensorAction V W R
    rw [actOn_leg, ← map_mul, ← map_mul, hv.mul_comul x]
  rMatrix_tensor_left V V' W _ _ _ := tensorAction_tensor_left hv.toIsUniversalRMatrix V V' W
  rMatrix_tensor_right V W W' _ _ _ := tensorAction_tensor_right hv.toIsUniversalRMatrix V W W'
  ribbon_isRepHom V _ x := by
    change V.ρ v ∘ₗ V.ρ x = V.ρ x ∘ₗ V.ρ v
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hv.central]
  ribbon_natural V W _ _ f hf := hf v
  ribbon_tensor V W _ _ := by
    change FDRep.tensorAction V W (Coalgebra.comul v) *
      ((TensorProduct.comm k W.V V.V).conj (FDRep.tensorAction W V R) *
        FDRep.tensorAction V W R) = TensorProduct.map (V.ρ v) (W.ρ v)
    rw [conj_tensorAction, ← map_mul, ← map_mul, hv.comul_mul]
    rfl
  ribbon_dual V _ := by
    change Module.Dual.transpose (V.ρ (HopfAlgebra.antipode k v)) = (V.ρ v).dualMap
    rw [hv.antipode_eq]
    rfl

/-- `R` and `R₂₁` on a tensor product, in a completion from `U ⊗ U`. -/
theorem rMatrix_ofRibbonElement_eq (hv : IsRibbonElement k R v) (V W : FDRep k U) :
    ((ofRibbonElement hv).rMatrix V W trivial trivial : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W R ∧
      ((ofRibbonElement hv).rMatrixSwap V W trivial trivial : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W (TensorProduct.comm k U U R) :=
  ⟨rfl, conj_tensorAction V W R⟩

/-- The modules of a finite-dimensional Hopf algebra separate its elements. -/
theorem ofRibbonElement.hasEnoughModules {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v) :
    (ofRibbonElement hv).HasEnoughModules := fun x hx =>
  (mul_one x).symm.trans (LinearMap.congr_fun (hx ⟨U, Algebra.lmul k U⟩ trivial) (1 : U))

/-- The L-operators of a universal R-matrix in `U ⊗ U`, if the finite-dimensional modules separate
the elements of `U`. -/
@[instance_reducible]
def ofRibbonElement.lOperators (hv : IsRibbonElement k R v)
    (hsep : (ofRibbonElement hv).HasEnoughModules) : (ofRibbonElement hv).LOperators :=
  Supplements.lOperatorsOfActing hsep (fun V _ => Units.map (leg V).toMonoidHom hv.isUnit.unit)
    (fun V _ => Units.map ((leg V).comp (Algebra.TensorProduct.comm k U U).toAlgHom).toMonoidHom
      hv.isUnit.unit)
    (fun V W _ _ => actOn_leg V W R)
    fun V W _ _ => (actOn_leg V W _).trans (conj_tensorAction V W R).symm

end Hopf.RibbonCompletion

end
