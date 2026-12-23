import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction

/-!
# Exact functors and right derived functors

An exact functor that keeps injective objects commutes with right derived functors. It is enough
that the images of the injective objects are acyclic.

## Main results

* `StatementNotions.WebsterWilliamson.nonempty_rightDerived_mapDerivedPlus_iso`,
  `StatementNotions.WebsterWilliamson.nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass`
-/

open CategoryTheory Functor Limits DerivedCategory

namespace StatementNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B']

/-- The injective objects are adapted to every functor. -/
theorem isAcyclicClass_injective (G : A ⥤ B) [G.Additive] : IsAcyclicClass G Injective where
  of_isZero h := ⟨fun _ _ _ ↦ ⟨0, h.eq_of_tgt _ _⟩⟩
  of_injective _ h := h
  of_iso e h := .of_iso e h
  biprod _ _ := inferInstance
  epi_map hS h :=
    have := h
    (hS.splittingOfInjective.map G).isSplitEpi_g.epi
  of_shortExact hS h h' :=
    have := h
    (Retract.mk _ _ hS.splittingOfInjective.s_g).injective (i := h')

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B'] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives A']
  {T : A ⥤ B} {T' : A' ⥤ B'} [T.Additive] [T'.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [PreservesFiniteLimits T'] [PreservesFiniteColimits T'] {G : A ⥤ A'}
  {G' : B ⥤ B'} [G.Additive] [G'.Additive] [PreservesFiniteLimits G']

/-- Exact functors commute with right derived functors, if injective objects go to a class of
objects that is adapted to the second functor. -/
theorem nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass (e : G ⋙ T' ≅ T ⋙ G')
    {P : ObjectProperty B} (hP : IsAcyclicClass G' P) (hT : ∀ (X : A) [Injective X], P (T.obj X)) :
    Nonempty (G.rightDerivedFunctorPlus ⋙ T'.mapDerivedPlus ≅
      T.mapDerivedPlus ⋙ G'.rightDerivedFunctorPlus) := by
  let i := Iso.refl (G ⋙ T')
  have h₁ := isIso_rightDerivedPlusCompHom i (isAcyclicClass_top T') fun _ _ ↦ trivial
  have h₂ := isIso_rightDerivedPlusCompHom e.symm hP hT
  exact ⟨isoWhiskerLeft _ (_root_.WebsterWilliamson.rightDerivedExactIso T').symm ≪≫
    (asIso (rightDerivedPlusCompHom i)).symm ≪≫ asIso (rightDerivedPlusCompHom e.symm) ≪≫
      isoWhiskerRight (_root_.WebsterWilliamson.rightDerivedExactIso T) _⟩

/-- Exact functors commute with right derived functors, if injective objects go to injective
objects. -/
theorem nonempty_rightDerived_mapDerivedPlus_iso (e : G ⋙ T' ≅ T ⋙ G')
    (hT : ∀ (X : A) [Injective X], Injective (T.obj X)) :
    Nonempty (G.rightDerivedFunctorPlus ⋙ T'.mapDerivedPlus ≅
      T.mapDerivedPlus ⋙ G'.rightDerivedFunctorPlus) :=
  nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass e (isAcyclicClass_injective G') hT

end StatementNotions.WebsterWilliamson
