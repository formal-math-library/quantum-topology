/-
The pivotal structure of the weight modules of the unrolled quantum group and their twist.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.RibbonTraces
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.QuantumGroup.UnrolledPivotal
import Canon.QuantumGroup.UnrolledTwist

/-!
# The pivotal structure of `K ^ (1 - r)` is the one of the twist

The weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` are pivotal through
the element `K ^ (1 - r)` and also through their braiding and twist. The two pivotal structures are
equal, so that their partial traces are.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.instPivotalCategory_eq_twistPivotal`: the pivotal
  structures are equal.
* `QuantumGroup.UnrolledSl2.WeightModuleB.partialTracePlus_eq`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.partialTraceMinus_eq`: the partial traces are equal.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The twist of the weight modules is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist r) :=
  isRibbon_of_ribbonSum _ fun V v => (ribbonOperatorEquiv V).apply_symm_apply v

/-- The pivotal structure of the element `K ^ (1 - r)` is the pivotal structure of the twist. -/
theorem instPivotalCategory_eq_twistPivotal :
    (instPivotalCategory : PivotalCategoryB (WeightModuleB r)) =
      TensorCat.twistPivotal (twist r) isRibbon_twist.1 := by
  have key : ∀ V : WeightModuleB r, (instPivotalCategory (r := r)).pivotalIso V =
      (TensorCat.twistPivotal (twist r) isRibbon_twist.1).pivotalIso V := by
    intro V
    refine Iso.ext (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ?_))
    refine LinearMap.ext fun v => LinearMap.ext fun φ => ?_
    have h := twistedEvaluation_apply_of_ribbonSum V (twist r)
      (fun V v => (ribbonOperatorEquiv V).apply_symm_apply v) v φ
    rw [← TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation] at h
    rw [← map_pow] at h
    exact h.symm
  cases h₁ : (instPivotalCategory : PivotalCategoryB (WeightModuleB r))
  cases h₂ : TensorCat.twistPivotal (twist r) isRibbon_twist.1
  congr 1
  funext V
  have := key V
  rw [h₁, h₂] at this
  exact this

/-- The right partial trace of the pivotal structure of `K ^ (1 - r)` is that of the twist. -/
theorem partialTracePlus_eq {V W : WeightModuleB r} (f : V ⊗ W ⟶ V ⊗ W) :
    TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f =
      ModifiedTrace.rightPartialTrace (twist r) W f := by
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, instPivotalCategory_eq_twistPivotal,
    ModifiedTrace.ptrRight_twistPivotal isRibbon_twist]

/-- The left partial trace of the pivotal structure of `K ^ (1 - r)` is that of the twist. -/
theorem partialTraceMinus_eq {V W : WeightModuleB r} (f : V ⊗ W ⟶ V ⊗ W) :
    TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f =
      ModifiedTrace.leftPartialTrace (twist r) V f := by
  rw [PivotalCategoryB.partialTraceMinus_eq_ptrLeft, instPivotalCategory_eq_twistPivotal,
    ModifiedTrace.ptrLeft_twistPivotal isRibbon_twist]

end WeightModuleB

end UnrolledSl2

end QuantumGroup
