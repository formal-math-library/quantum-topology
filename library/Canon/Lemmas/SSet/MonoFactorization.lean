import Canon.Lemmas.ComplementaryLemmas.ExactCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Monomorphisms and trivial fibrations of simplicial sets

Every map of simplicial sets is a monomorphism followed by a trivial fibration, functorially in the
map, by the small object argument for the inclusions of the boundaries of the simplices.
-/

universe u

open CategoryTheory MorphismProperty SSet.modelCategoryQuillen

namespace SSet

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- Every map of simplicial sets is a monomorphism followed by a trivial fibration, functorially. -/
instance hasFunctorialFactorization_monomorphisms :
    HasFunctorialFactorization (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp := by
  have : MorphismProperty.IsSmall.{u} I.{u} := isSmall_ofHoms ..
  have : IsCardinalForSmallObjectArgument I.{u} Cardinal.aleph0.{u} :=
    { preservesColimit := fun {A B X Y} i hi f hf => by
        have : IsFinitelyPresentable.{u} A := by
          obtain ⟨n⟩ := hi
          infer_instance
        infer_instance }
  have : HasSmallObjectArgument.{u} I.{u} := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩
  exact ⟨⟨(functorialFactorizationData I.{u}.rlp.llp I.rlp).ofLE
    (ComplementaryLemmas.llp_rlp_le_monomorphisms I_le_monomorphisms) rlp_monomorphisms.ge⟩⟩

end SSet
