import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve

/-!
# The image of a section under a functor of relative nerves

Seen as a map into a relative nerve, a section composes with a functor over the base.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- The image of a section under a functor of relative nerves over the base. -/
noncomputable def NerveSection.mapFunctor (s : NerveSection p F)
    (Φ : (RelativeNerve.functorSpace F G) _⦋0⦌) : NerveSection p G :=
  RelativeNerve.sectionEquiv.symm
    ⟨(RelativeNerve.sectionEquiv s).1 ≫
      lift (𝟙 (relativeNerve F)) (SSet.const (SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const _ _ 0))) ≫ Φ.hom,
      fun m x ↦ (Φ.base_eq m _).trans ((RelativeNerve.sectionEquiv s).2 m x)⟩

end Canon
