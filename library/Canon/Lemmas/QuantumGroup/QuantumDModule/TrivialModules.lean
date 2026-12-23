/-
The ribbon structure in a completion carried by the trivial modules alone.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics

/-!
# The completion on the trivial modules

`Hopf.RibbonCompletion.trivialModules`: for every Hopf algebra, the modules on which it acts
through the counit, with `R = 1` and `ν = 1`, form a ribbon structure in a completion.
-/

noncomputable section

universe u v

open TensorProduct

namespace Hopf.RibbonCompletion

variable (k : Type u) [Field k] (U : Type v) [Ring U] [HopfAlgebra k U]

/-- A module on which every element acts through the counit. -/
def IsTrivialModule (W : FDRep k U) : Prop :=
  ∀ x, W.ρ x = (Coalgebra.counit (R := k) x) • 1

variable {k U}

/-- On a tensor product of trivial modules both coproducts of an element act through the counit. -/
theorem map_of_isTrivialModule {V W : FDRep k U} (hV : IsTrivialModule k U V)
    (hW : IsTrivialModule k U W) (x : U) :
    tensorRep V.ρ W.ρ x = (Coalgebra.counit (R := k) x) • 1 ∧
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (Coalgebra.comul x))) =
        (Coalgebra.counit (R := k) x) • (1 : Module.End k (V.V ⊗[k] W.V)) := by
  have key : ∀ t : U ⊗[k] U,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map V.ρ W.ρ t) =
          Coalgebra.counit (R := k)
            (TensorProduct.lid k U ((Coalgebra.counit (R := k) (A := U)).rTensor U t)) •
            (1 : Module.End k (V.V ⊗[k] W.V)) ∧
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U t)) =
          Coalgebra.counit (R := k)
            (TensorProduct.lid k U ((Coalgebra.counit (R := k) (A := U)).rTensor U t)) •
            (1 : Module.End k (V.V ⊗[k] W.V)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2, add_smul, and_self]
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, hV _, hW _,
        TensorProduct.smul_tmul_smul, map_smul, ← Algebra.TensorProduct.one_def, map_one,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul, true_and]
      rw [mul_comm]
  have h := key (Coalgebra.comul x)
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h
  exact h

variable (k U) in
/-- The ribbon structure on the trivial modules alone, with `R = 1` and `ν = 1`. -/
def trivialModules : RibbonCompletion k U where
  category := IsTrivialModule k U
  trivial_mem x := by
    refine LinearMap.ext fun r => ?_
    change Coalgebra.counit (R := k) x * r = Coalgebra.counit (R := k) x • r
    rfl
  tensor_mem _ _ hV hW x := (map_of_isTrivialModule hV hW x).1
  dual_mem V hV x := by
    change Module.Dual.transpose (V.ρ (HopfAlgebra.antipode k x)) = _
    rw [hV, map_smul, HopfAlgebra.counit_antipode]
    rfl
  prod_mem V W hV hW x := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · change V.ρ x p.1 = _
      rw [hV x]
      rfl
    · change W.ρ x p.2 = _
      rw [hW x]
      rfl
  sub_mem V W f hf hinj hW x := by
    refine LinearMap.ext fun v => hinj ?_
    have := LinearMap.congr_fun (hf x) v
    simp only [LinearMap.comp_apply] at this
    rw [this, hW x]
    simp
  rMatrix _ _ _ _ := 1
  ribbon _ _ := 1
  rMatrix_natural _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  rMatrix_comul V W hV hW x := by
    rw [actOn_map, (map_of_isTrivialModule hV hW x).1, (map_of_isTrivialModule hV hW x).2]
    rfl
  rMatrix_tensor_left _ _ _ _ _ _ := by
    simp [Module.End.one_eq_id]
    rfl
  rMatrix_tensor_right _ _ _ _ _ _ := by
    simp [Module.End.one_eq_id]
    rfl
  ribbon_isRepHom V _ x := rfl
  ribbon_natural V W _ _ f _ := rfl
  ribbon_tensor V W _ _ := by
    simp [Module.End.one_eq_id]
    rfl
  ribbon_dual V _ := rfl

end Hopf.RibbonCompletion

end
