/-
Duals of the finite-dimensional representations of a connected reductive group.
-/
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.QuantumGroup.ClassicalRepMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals in `Rep(G)`

The dual space of a finite-dimensional object of `Rep(G)`, on which the Lie algebra acts by
`(x φ) v = -φ (x v)`, is an object of `Rep(G)`, and with the evaluation and the coevaluation it is
a dual of the object on both sides.

* `dual V`: the dual object.
* `exactPairing V`, `exactPairing' V`: the dualities.
* `finite_of_hasRightDual`: an object with a dual is of finite dimension.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup.ClassicalRep

open ReductiveDatum ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]
  (V : ClassicalRep G k)

/-- An element of the Lie algebra acts on the dual space by the negative of the transpose. -/
theorem dualRep_ι (x : G.lieAlgebra k) (φ : Module.Dual k V.V) (v : V.V) :
    Hopf.dualRep V.ρ (ι G k x) φ v = -φ (V.ρ (ι G k x) v) := by
  rw [Hopf.dualRep_of_skewPrimitive V.ρ (IsGroupLikeElem.one (R := k)) (comul_ι G k x),
    HopfAlgebra.antipode_one, mul_one]
  rfl

/-- An object with a right dual is of finite dimension. -/
theorem finite_of_hasRightDual [HasRightDual V] : Module.Finite k V.V :=
  have : HasRightDual (forget.obj V) :=
    { rightDual := forget.obj Vᘁ
      exact :=
        { coevaluation' := forget.map (η_ V Vᘁ)
          evaluation' := forget.map (ε_ V Vᘁ)
          coevaluation_evaluation' :=
            congrArg forget.map (ExactPairing.coevaluation_evaluation V Vᘁ)
          evaluation_coevaluation' :=
            congrArg forget.map (ExactPairing.evaluation_coevaluation V Vᘁ) } }
  PrTensorLemmas.finite_of_hasRightDual k (forget.obj V)

variable [Module.Finite k V.V]

/-- The weight spaces of the dual of a finite-dimensional object span it. -/
theorem iSup_weightSpace_dual : ⨆ x, weightSpace G k (Hopf.dualRep V.ρ) x = ⊤ := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace V.ρ) V.iSup_weightSpace
  let b := h.collectedBasis fun x => Module.finBasis k (V.weight x)
  have hb (i) : b i ∈ V.weight i.1 := h.collectedBasis_mem _ i
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ x, Fin (Module.finrank k (V.weight x)))
  refine eq_top_iff.2 fun φ _ => ?_
  rw [← b.sum_dual_apply_smul_coord φ]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (-i.1) (mem_weightSpace.2 fun μ => b.ext fun j => ?_))
  rw [dualRep_ι, mem_weightSpace.1 (hb j), map_smul, LinearMap.smul_apply, map_neg, Int.cast_neg,
    neg_smul]
  by_cases hij : j = i
  · rw [hij]
  · rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero, smul_zero]

/-- The dual of a finite-dimensional object. -/
def dual : ClassicalRep G k where
  V := Module.Dual k V.V
  ρ := Hopf.dualRep V.ρ
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := iSup_weightSpace_dual V

/-- The dual of a finite-dimensional object is a right dual, by the evaluation `φ ⊗ v ↦ φ v` and
the coevaluation `1 ↦ ∑ bᵢ ⊗ bᵢ*`. -/
@[instance_reducible]
def exactPairing : ExactPairing V V.dual where
  coevaluation' := ⟨coevaluation k V.V, Hopf.isRepHom_coevaluation V.ρ⟩
  evaluation' := ⟨contractLeft k V.V, Hopf.isRepHom_contractLeft V.ρ⟩
  coevaluation_evaluation' := hom_ext (contractLeft_assoc_coevaluation k V.V)
  evaluation_coevaluation' := hom_ext (contractLeft_assoc_coevaluation' k V.V)

/-- The dual space, as a right dual of a finite-dimensional object. -/
@[instance_reducible]
def standardDual : HasRightDual V where
  rightDual := V.dual
  exact := V.exactPairing

/-- The dual of a finite-dimensional object is also a left dual, by the symmetry. -/
@[instance_reducible]
def exactPairing' : ExactPairing V.dual V :=
  letI := V.exactPairing
  BraidedCategory.exactPairing_swap V V.dual

end QuantumGroup.ClassicalRep

end
