import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Coequalizers of transformations of cocontinuous functors

The coequalizer of two transformations of functors which preserve colimits preserves colimits, and
is additive and linear when the second functor is.
-/

open CategoryTheory Limits

namespace Canon

universe w v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasCoequalizers D]
  {F F' : C ⥤ D} (α β : F ⟶ F')

/-- The coequalizer of functors is computed at each object. -/
noncomputable def coequalizerAppIsColimit (X : C) :
    IsColimit (Cofork.ofπ ((coequalizer.π α β).app X)
      (NatTrans.congr_app (coequalizer.condition α β) X) : Cofork (α.app X) (β.app X)) :=
  isColimitCoforkMapOfIsColimit ((evaluation C D).obj X) (coequalizer.condition α β)
    (coequalizerIsCoequalizer α β)

instance epi_coequalizer_π_app (X : C) : Epi ((coequalizer.π α β).app X) :=
  Cofork.IsColimit.epi (coequalizerAppIsColimit α β X)

/-- The coequalizer of transformations of functors which preserve colimits of a shape preserves
them. -/
theorem preservesColimitsOfShape_coequalizer {J : Type*} [Category J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J F'] :
    PreservesColimitsOfShape J (coequalizer α β) := by
  have : PreservesColimitsOfShape J (parallelPair α β).flip :=
    preservesColimitsOfShape_of_evaluation _ J fun j ↦ by
      cases j
      · exact inferInstanceAs (PreservesColimitsOfShape J F)
      · exact inferInstanceAs (PreservesColimitsOfShape J F')
  have : PreservesColimitsOfShape J (colim : (WalkingParallelPair ⥤ D) ⥤ D) :=
    colimConstAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact preservesColimitsOfShape_of_natIso (F := (parallelPair α β).flip ⋙ colim)
    (NatIso.ofComponents
      (fun X ↦ (colimit.isColimit ((parallelPair α β).flip.obj X)).coconePointUniqueUpToIso
        (isColimitOfPreserves ((evaluation C D).obj X) (colimit.isColimit (parallelPair α β))))
      (fun {X Y} f ↦ colimit.hom_ext fun j ↦ by simp))

variable (k : Type w) [CommRing k] [Preadditive C] [Preadditive D]

/-- It is additive when the second functor is. -/
theorem additive_coequalizer [F'.Additive] : (coequalizer α β).Additive where
  map_add {X Y f g} := by
    rw [← cancel_epi ((coequalizer.π α β).app X), Preadditive.comp_add,
      ← NatTrans.naturality, ← NatTrans.naturality, ← NatTrans.naturality,
      F'.map_add, Preadditive.add_comp]

/-- It is linear when the second functor is. -/
theorem linear_coequalizer [Linear k C] [Linear k D] [F'.Linear k] :
    (coequalizer α β).Linear k where
  map_smul {X Y} f r := by
    rw [← cancel_epi ((coequalizer.π α β).app X), Linear.comp_smul,
      ← NatTrans.naturality, ← NatTrans.naturality, F'.map_smul, Linear.smul_comp]

end Canon
