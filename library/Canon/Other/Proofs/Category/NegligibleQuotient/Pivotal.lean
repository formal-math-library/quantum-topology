import Canon.Other.Proofs.Category.NegligibleQuotient

/-!
# The pivotal structure of the quotient by negligible morphisms

The classes of the pivotal isomorphisms of `C` make `NegligibleQuotient C` pivotal.
-/

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

open PivotalCategory (pivotalIso)

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [IsSpherical C]

/-- The pivotal isomorphism of `C/J` is the class of that of `C`.

-/
instance instPivotalCategory : PivotalCategory (NegligibleQuotient C) where
  pivotalIso X := (functor C).mapIso (pivotalIso X.as)
  pivotalIso_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (functor C).map (PivotalCategory.pivotalIso_naturality f)
  pivotalIso_tensor X Y :=
    (congrArg (functor C).map (PivotalCategory.pivotalIso_tensor X.as Y.as)).trans
      (congrArg (functor C).map (tensorHom_def _ _))

end Canon.NegligibleQuotient
