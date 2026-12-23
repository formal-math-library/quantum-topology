import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Projective systems with a Frobenius isomorphism form an abelian category

They are equivalent to the sheaves on a site, so they also have enough injective objects.
-/

open CategoryTheory Limits

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasFiniteProducts C] [Abelian D]
  (F : C ⥤ D) [F.IsEquivalence]

include F

theorem WebsterWilliamson.isNormalMonoCategory : IsNormalMonoCategory C :=
  (abelianOfEquivalence F).toIsNormalMonoCategory

theorem WebsterWilliamson.isNormalEpiCategory : IsNormalEpiCategory C :=
  (abelianOfEquivalence F).toIsNormalEpiCategory

end

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

instance : (toSystem S F R).Additive where
  map_add := rfl

instance : HasFiniteLimits (WeilSystem S F R) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence (toSystem S F R).inv

instance : HasFiniteColimits (WeilSystem S F R) where
  out _ := Adjunction.hasColimitsOfShape_of_equivalence (toSystem S F R).inv

instance : HasFiniteProducts (WeilSystem S F R) where
  out _ := inferInstance

instance : IsNormalMonoCategory (WeilSystem S F R) :=
  isNormalMonoCategory (toSystem S F R).inv

instance : IsNormalEpiCategory (WeilSystem S F R) :=
  isNormalEpiCategory (toSystem S F R).inv

instance : EnoughInjectives (WeilSystem S F R) :=
  .of_equivalence (toSystem S F R).inv

end WebsterWilliamson
