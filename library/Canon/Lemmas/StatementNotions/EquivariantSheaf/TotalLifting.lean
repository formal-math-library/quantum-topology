/-
Bifunctors on derived categories that total complexes induce.
-/
import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Bifunctors on derived categories that total complexes induce

If the total complexes of an additive bifunctor carry quasi-isomorphisms in both variables to
quasi-isomorphisms, then the induced functor on derived categories lifts them.  All functors are
variables with equations, so an application unfolds their definitions once and compares no values.

## Main definitions

* `StatementNotions.liftingOfTotal`
-/

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace StatementNotions

variable {A₁ A₂ B : Type*} [Category* A₁] [Category* A₂] [Category* B] [Abelian A₁] [Abelian A₂]
  [Abelian B] [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {F : A₁ ⥤ A₂ ⥤ B} [F.Additive]
  [∀ M, (F.obj M).Additive]

/-- The bifunctor induced on derived categories by the total complexes of `F` lifts `F`. -/
@[instance_reducible]
def liftingOfTotal {T : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex B ℤ}
    (hT : T = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)))
    (h : MorphismProperty.IsInvertedBy₂ (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
      (T ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q))
    {L : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory B}
    (hL : L = Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q) :
    Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q (quasiIso A₁ (up ℤ))
      (quasiIso A₂ (up ℤ))
      (F.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) L :=
  ⟨eqToIso (by rw [hL]) ≪≫
    Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q (quasiIso A₁ (up ℤ))
      (quasiIso A₂ (up ℤ)) _ (Localization.lift₂ _ h DerivedCategory.Q DerivedCategory.Q) ≪≫
    Functor.isoWhiskerRight (eqToIso hT ≪≫ Functor.map₂CochainComplexIsoTotal F) _⟩

end StatementNotions

end
