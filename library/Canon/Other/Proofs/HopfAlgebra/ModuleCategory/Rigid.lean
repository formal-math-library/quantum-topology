import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Dual
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of finite-dimensional modules over a Hopf algebra

Evaluation and coevaluation of spaces are morphisms of modules, so the dual module is a right dual.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct Coalgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

open HopfAlgebra

lemma sum_action_antipode (X : FinDimModule k H) (h : H)
    (x : X) :
    ∑ i ∈ (ℛ k h).index, X.action (antipode k ((ℛ k h).left i)) (X.action ((ℛ k h).right i) x) =
      Coalgebra.counit (R := k) h • x := by
  have e := congrArg (fun a => X.action a x) (sum_antipode_mul_eq_smul (ℛ k h))
  simpa [map_sum, LinearMap.sum_apply, Module.End.mul_apply] using e

lemma sum_action_mul_antipode (X : FinDimModule k H) (h : H)
    (x : X) :
    ∑ i ∈ (ℛ k h).index, X.action ((ℛ k h).left i) (X.action (antipode k ((ℛ k h).right i)) x) =
      Coalgebra.counit (R := k) h • x := by
  have e := congrArg (fun a => X.action a x) (sum_mul_antipode_eq_smul (ℛ k h))
  simpa [map_sum, LinearMap.sum_apply, Module.End.mul_apply] using e

lemma sum_contractLeft_dualAction (X : FinDimModule k H) (h : H)
    (φ : Module.Dual k X) (x : X) :
    ∑ i ∈ (ℛ k h).index, dualAction X ((ℛ k h).left i) φ (X.action ((ℛ k h).right i) x) =
      Coalgebra.counit (R := k) h * φ x := by
  simp only [dualAction_apply]
  rw [← map_sum, sum_action_antipode, map_smul, smul_eq_mul]

lemma dualTensorHom_comm_map (X : FinDimModule k H) (A B : Module.End k X)
    (t : X ⊗[k] Module.Dual k X) :
    dualTensorHom k X X
        (TensorProduct.comm k X _ (TensorProduct.map A (Module.Dual.transpose B) t)) =
      A ∘ₗ dualTensorHom k X X (TensorProduct.comm k X _ t) ∘ₗ B := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x φ => ext v; simp [dualTensorHom_apply, Module.Dual.transpose_apply]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, LinearMap.comp_add, LinearMap.add_comp]

lemma sum_map_coevaluation (X : FinDimModule k H) (h : H)
    :
    ∑ i ∈ (ℛ k h).index, TensorProduct.map (X.action ((ℛ k h).left i))
        (dualAction X ((ℛ k h).right i))
        (coevaluation k X 1) =
      Coalgebra.counit (R := k) h • coevaluation k X 1 := by
  have hid : dualTensorHom k X X (TensorProduct.comm k X _ (coevaluation k X 1)) =
      LinearMap.id := by
    ext v
    simpa [coevaluation_apply_one, dualTensorHom_apply] using
      (Module.Basis.ofVectorSpace k X).sum_repr v
  apply ((dualTensorHomEquiv k X X).injective.comp (TensorProduct.comm k X _).injective)
  show dualTensorHom k X X (TensorProduct.comm k X _ _) =
    dualTensorHom k X X (TensorProduct.comm k X _ _)
  simp only [map_sum, map_smul]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hid, LinearMap.id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_action_mul_antipode X h v)
  show dualTensorHom k X X (TensorProduct.comm k X _
    (TensorProduct.map (X.action ((ℛ k h).left i))
      (Module.Dual.transpose (X.action (antipode k ((ℛ k h).right i)))) _)) v = _
  rw [dualTensorHom_comm_map, hid]
  rfl

lemma tensorAction_apply (X Y : FinDimModule k H) (h : H)
    (t : X ⊗[k] Y) :
    tensorAction X Y h t =
      ∑ i ∈ (ℛ k h).index, TensorProduct.map (X.action ((ℛ k h).left i))
        (Y.action ((ℛ k h).right i))
        t := by
  simp [tensorAction, ← (ℛ k h).eq, Module.endTensorEndAlgHom_apply]
  rfl

/-- A module and its dual, with the evaluation and coevaluation of the spaces. -/
instance exactPairing (X : FinDimModule k H) : ExactPairing X (dualModule X) where
  coevaluation' := ⟨η_ X.toFGModuleCat X.toFGModuleCatᘁ, fun h => LinearMap.ext_ring
    (((congrArg (coevaluation k X)
      (show algebraMap k (Module.End k k) (Coalgebra.counit h) (1 : k) =
        Coalgebra.counit (R := k) h • (1 : k) from rfl)).trans (map_smul (coevaluation k X)
      (Coalgebra.counit (R := k) h) (1 : k))).trans
      ((sum_map_coevaluation X h).symm.trans
        (tensorAction_apply X (dualModule X) h _).symm))⟩
  evaluation' := ⟨ε_ X.toFGModuleCat X.toFGModuleCatᘁ, fun h => TensorProduct.ext' fun φ x =>
    (congrArg (contractLeft k X)
      (tensorAction_tmul (dualModule X) X h φ x)).trans
      ((map_sum (contractLeft k X) _ _).trans
        ((sum_contractLeft_dualAction X h φ x).trans (by rfl)))⟩
  coevaluation_evaluation' :=
    hom_ext (ExactPairing.coevaluation_evaluation X.toFGModuleCat X.toFGModuleCatᘁ)
  evaluation_coevaluation' :=
    hom_ext (ExactPairing.evaluation_coevaluation X.toFGModuleCat X.toFGModuleCatᘁ)

/-- Every finite-dimensional module over a Hopf algebra has a right dual, its dual module.


-/
instance rightRigidCategory : RightRigidCategory (FinDimModule k H) where
  rightDual X := ⟨dualModule X⟩

end

end Canon.FinDimModule
