import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Comparison
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectFibration

/-!
# The objects of presentable infinity-categories as a Cartesian fibration

## Main results

* `Supplements.PrLModel.isCoCartesianFibration_op_objectsProj`
-/

open CategoryTheory SSet InfinityCat

namespace Supplements

/-- **The objects of presentable infinity-categories form a Cartesian fibration**, because
cocontinuous functors have right adjoints. -/
theorem PrLModel.isCoCartesianFibration_op_objectsProj (S : PrLModel) :
    IsCoCartesianFibration (opFunctor.map S.objectsProj) := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  obtain ⟨E, e, -, he⟩ := S.exists_isClassifyingEquivalence
  obtain ⟨h₁, h₂⟩ := he.range_le_iff.1 (range_comp_inclusion_le (χ := E))
  exact isCoCartesianFibration_op_of_adjunctions he.1
    (hasRightAdjointTransport_of_presentable he.1 h₁ h₂)

end Supplements
