import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived

/-!
# Right derived functors and equivalences

Corresponding functors on equivalent abelian categories have corresponding right derived functors.
-/

open CategoryTheory Functor Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B] (T : A ⥤ B) [T.Additive] [T.IsEquivalence] {G : A ⥤ C}
  {G' : B ⥤ C} [G.Additive] [G'.Additive] [PreservesFiniteLimits G']

/-- Corresponding functors on equivalent abelian categories have corresponding right derived
functors. -/
theorem nonempty_rightDerivedFunctorPlus_iso (e : T ⋙ G' ≅ G) :
    Nonempty (G.rightDerivedFunctorPlus ≅ T.mapDerivedPlus ⋙ G'.rightDerivedFunctorPlus) :=
  have := isIso_rightDerivedPlusCompHom e (isAcyclicClass_injective G') fun X _ ↦
    (T.asEquivalence.map_injective_iff X).2 ‹_›
  ⟨asIso (rightDerivedPlusCompHom e) ≪≫
    isoWhiskerRight (rightDerivedExactIso T) _⟩

end WebsterWilliamson
