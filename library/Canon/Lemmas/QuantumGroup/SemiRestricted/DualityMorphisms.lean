/-
The duality morphisms of the weight modules of the semi-restricted quantum group.
-/
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.QuantumGroup.SemiRestricted

/-!
# The duality morphisms of the weight modules

In the category of weight modules the left evaluation of a module is the application of functionals.
The pivotal structure makes an evaluation on the other side from it, which first applies the element
`K ^ (1 - r)`, and a coevaluation, which applies its inverse.

## Main results

* `QuantumGroup.SemiRestricted.WeightRep.evaluation_tmul`: the two evaluations.
* `QuantumGroup.SemiRestricted.WeightRep.coevaluation_one`: the two coevaluations.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.SemiRestricted.WeightRep

variable {r : ℕ} [NeZero r] {q : ℂˣ} [Fact (IsPrimitiveRoot ((q : ℂ) ^ 2) r)]

/-- **The two evaluations**: that on `V* ⊗ V` is `φ ⊗ v ↦ φ v`, and the pivotal structure gives the
one on `V ⊗ V*` as `v ⊗ φ ↦ φ (K ^ (1 - r) v)`. -/
theorem evaluation_tmul (V : WeightRep r q) (φ : Module.Dual ℂ V.obj.V) (v : V.obj.V) :
    (ε_ V (Vᘁ : WeightRep r q)).hom.1 ((φ : (Vᘁ : WeightRep r q).obj.V) ⊗ₜ[ℂ] v) = φ v ∧
      ((instPivotalCategory.pivotalIso V).hom ▷ (Vᘁ : WeightRep r q) ≫
          ε_ (Vᘁ : WeightRep r q) ((Vᘁ : WeightRep r q)ᘁ : WeightRep r q)).hom.1
            (v ⊗ₜ[ℂ] (φ : (Vᘁ : WeightRep r q).obj.V)) =
        φ (V.obj.ρ (QuantumSlTwo.Kinv q ^ (r - 1)) v) :=
  ⟨rfl, rfl⟩

/-- The inverse of the pivotal isomorphism takes the evaluation at `v` to `K ^ (r - 1) v`. -/
theorem pivotalIso_inv_apply (V : WeightRep r q) (v : V.obj.V) :
    (instPivotalCategory.pivotalIso V).inv.hom.1 (Module.Dual.eval ℂ V.obj.V v) =
      V.obj.ρ (QuantumSlTwo.K q ^ (r - 1)) v := by
  have h : (instPivotalCategory.pivotalIso V).hom.hom.1
      (V.obj.ρ (QuantumSlTwo.K q ^ (r - 1)) v) = Module.Dual.eval ℂ V.obj.V v := by
    have hK : QuantumSlTwo.Kinv q ^ (r - 1) * QuantumSlTwo.K q ^ (r - 1) = 1 := by
      rw [← Commute.mul_pow ((QuantumSlTwo.Kinv_mul_K q).trans (QuantumSlTwo.K_mul_Kinv q).symm),
        QuantumSlTwo.Kinv_mul_K, one_pow]
    have hv : V.obj.ρ (QuantumSlTwo.Kinv q ^ (r - 1))
        (V.obj.ρ (QuantumSlTwo.K q ^ (r - 1)) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, hK, map_one, Module.End.one_apply]
    exact LinearMap.ext fun φ : Module.Dual ℂ V.obj.V => congrArg φ hv
  rw [← h]
  exact LinearMap.congr_fun (congrArg (fun f : V ⟶ V => f.hom.1)
    (instPivotalCategory.pivotalIso V).hom_inv_id) _

/-- **The two coevaluations**, for a basis `b` of `V` and its dual basis: the value at `1` is
`∑ v_j ⊗ v_j*` in `V ⊗ V*`, and the pivotal structure gives `∑ v_j* ⊗ K ^ (r - 1) v_j` in
`V* ⊗ V`. -/
theorem coevaluation_one (V : WeightRep r q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    (η_ V (Vᘁ : WeightRep r q)).hom.1 (1 : ℂ) =
        ∑ j, b j ⊗ₜ[ℂ] (b.coord j : (Vᘁ : WeightRep r q).obj.V) ∧
      (η_ (Vᘁ : WeightRep r q) ((Vᘁ : WeightRep r q)ᘁ : WeightRep r q) ≫
          (Vᘁ : WeightRep r q) ◁ (instPivotalCategory.pivotalIso V).inv).hom.1 (1 : ℂ) =
        ∑ j, (b.coord j : (Vᘁ : WeightRep r q).obj.V) ⊗ₜ[ℂ]
          V.obj.ρ (QuantumSlTwo.K q ^ (r - 1)) (b j) := by
  refine ⟨coevaluation_apply_one_eq_sum b, ?_⟩
  have h : coevaluation ℂ (Module.Dual ℂ V.obj.V) 1 =
      ∑ j, b.coord j ⊗ₜ[ℂ] Module.Dual.eval ℂ V.obj.V (b j) := by
    rw [coevaluation_apply_one_eq_sum b.dualBasis]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [b.coe_dualBasis]
    exact congrArg _ (LinearMap.ext fun φ => b.dualBasis_repr φ j)
  refine (congrArg
    (((Vᘁ : WeightRep r q) ◁ (instPivotalCategory.pivotalIso V).inv).hom.1) h).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ ⊗ₜ[ℂ] ·) (pivotalIso_inv_apply V (b j))

end QuantumGroup.SemiRestricted.WeightRep
