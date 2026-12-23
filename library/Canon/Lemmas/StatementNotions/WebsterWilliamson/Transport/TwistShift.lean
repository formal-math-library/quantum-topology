import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Twist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistComplex

/-!
# Twists of complexes, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.nonempty_unitTwist_toSystem_iso`
-/

open CategoryTheory

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

/-- The twists of complexes, for sheaves on charts and for projective systems with a Frobenius
isomorphism. -/
theorem nonempty_unitTwist_toSystem_iso :
    Nonempty ((unitTwist S F u).mapDerivedPlus ⋙ (toSystem S F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ (Weil.unitTwist S F u).mapDerivedPlus) := by
  obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso (toSystem S F R) (toSystemTwistIso u)
  exact ⟨Functor.isoWhiskerRight (rightDerivedExactIso _).symm _ ≪≫ e ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedExactIso _)⟩

end WebsterWilliamson
