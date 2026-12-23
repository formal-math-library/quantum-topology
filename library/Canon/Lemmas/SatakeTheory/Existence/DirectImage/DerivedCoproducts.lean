import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived functors of exact functors keep coproducts

## Main results

* `SatakeTheory.preservesColimitsOfShape_mapDerivedCategory`: between Grothendieck abelian categories,
  the derived functor of an exact functor that keeps coproducts keeps them too.
-/

universe w t t' v v' u u'

open CategoryTheory Limits DerivedCategory

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{t} C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [IsGrothendieckAbelian.{w} D] [HasDerivedCategory.{t'} D]

/-- An exact functor that keeps coproducts does so on derived categories. -/
theorem preservesColimitsOfShape_mapDerivedCategory (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (J : Type w)
    [PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfShape (Discrete J) F.mapDerivedCategory where
  preservesColimit {K} := by
    let G := Discrete.functor fun i => Q.objPreimage (K.obj ⟨i⟩)
    have e : G ⋙ Q ≅ K := Discrete.natIso fun i => Q.objObjPreimageIso _
    suffices PreservesColimit (G ⋙ Q) F.mapDerivedCategory from
      preservesColimit_of_iso_diagram _ e
    have : PreservesColimitsOfShape (Discrete J) (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
      HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
        inferInstanceAs (PreservesColimitsOfShape (Discrete J)
          (HomologicalComplex.eval C (ComplexShape.up ℤ) n ⋙ F))
    refine preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit G)) ?_
    exact IsColimit.mapCoconeEquiv F.mapDerivedCategoryFactors.symm
      (isColimitOfPreserves (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
        (colimit.isColimit G))

end SatakeTheory
