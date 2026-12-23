import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.ScalarEnd

/-!
# Ambidextrous objects of ribbon categories

A simple object `J` of a ribbon category is ambidextrous when the two partial traces of every
endomorphism of `J ⊗ J` agree.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- Closing up either factor of any endomorphism of `J ⊗ J` gives the same endomorphism of `J`,
in a pivotal category. -/
def PartialTracesAgree {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategory C] (J : C) : Prop :=
  ∀ f : J ⊗ J ⟶ J ⊗ J, leftPartialTrace J f = rightPartialTrace J f

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]

/-- An object `J` of a ribbon category is ambidextrous if it is simple, every endomorphism being
a unique scalar, and closing up either factor of an endomorphism of `J ⊗ J` gives one result.
Partial traces are those of the pivotal structure that the ribbon structure gives.


-/
structure IsAmbidextrous (J : C) : Prop where
  /-- The object is simple: its endomorphisms are the scalars. -/
  hasScalarEnd : HasScalarEnd_o k J
  /-- The two partial traces agree. -/
  partialTrace_eq : PartialTracesAgree J

end Canon
