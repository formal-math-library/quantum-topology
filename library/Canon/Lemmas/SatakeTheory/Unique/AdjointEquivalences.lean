import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Right adjoints along equivalences

Let two left adjoints correspond to each other along equivalences.  Then the right adjoints do, and
one preserves colimits when the other does.

## Main definitions and results

* `SatakeTheory.rightAdjointIso`: the right adjoints correspond.
* `SatakeTheory.preservesColimitsOfShape_of_rightAdjointIso`: colimits.
-/

open CategoryTheory Limits

namespace SatakeTheory

variable {C C' E E' : Type*} [Category* C] [Category* C'] [Category* E] [Category* E'] {F : C ⥤ E}
  {G : E ⥤ C} (adj : F ⊣ G) {F' : C' ⥤ E'} {G' : E' ⥤ C'} (adj' : F' ⊣ G') {A : C ⥤ C'}
  {B : E ⥤ E'} [A.IsEquivalence] [B.IsEquivalence] (e : A ⋙ F' ≅ F ⋙ B)

/-- Right adjoints correspond to each other along equivalences. -/
noncomputable def rightAdjointIso : G ⋙ A ≅ B ⋙ G' :=
  (A.asEquivalence.symm.toAdjunction.comp adj).rightAdjointUniq
    ((adj'.comp B.asEquivalence.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight ((Functor.leftUnitor F').symm ≪≫
        Functor.isoWhiskerRight A.asEquivalence.counitIso.symm F' ≪≫
          Functor.isoWhiskerLeft A.inv e) B.inv ≪≫
        Functor.isoWhiskerLeft (A.inv ⋙ F) B.asEquivalence.unitIso.symm ≪≫
          Functor.rightUnitor _))

include adj adj' e

/-- A right adjoint preserves colimits if it corresponds to one that does. -/
theorem preservesColimitsOfShape_of_rightAdjointIso {J : Type*} [Category* J]
    [PreservesColimitsOfShape J G] : PreservesColimitsOfShape J G' :=
  have := preservesColimitsOfShape_of_natIso (J := J) (rightAdjointIso adj adj' e)
  preservesColimitsOfShape_of_natIso (F := B.inv ⋙ B ⋙ G')
    (Functor.isoWhiskerRight B.asEquivalence.counitIso G' ≪≫ Functor.leftUnitor G')

end SatakeTheory
