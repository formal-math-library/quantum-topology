import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.VectorSpaces.Derived
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The homotopy category of complexes of vector spaces is the derived category

Semifree modules localise at the quasi-isomorphisms to the modules over the ground algebra and are
cochain complexes of vector spaces, so the homotopy category of these modules is the derived
category of vector spaces.

## Main definitions and results

* `DerivedGeometry.moduleHo R`, with `isLocalization_moduleHo`;
* `DerivedGeometry.exists_equivalence_ho_vect_derivedCategory`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k]

/-- Semifree modules, in the homotopy category of the modules. -/
def moduleHo (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    SemifreeModuleCat R.1.obj ⥤ hoFunctor.obj (moduleCategory R) :=
  nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map
    (nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
      toModuleCategory R))

/-- The homotopy category of the modules is the localisation of the semifree modules. -/
theorem isLocalization_moduleHo [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (moduleHo R).IsLocalization (SemifreeModuleCat.quasiIsomorphisms R.1.obj) := by
  have := quasicategory_moduleCategory R
  have h := isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeModules R)
    (isEquivalence_of_isIso (toModuleCategory R))
  rw [Category.assoc] at h
  exact CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt _ _ h _ fun _ => rfl

/-- The homotopy category of complexes of vector spaces is their derived category. -/
theorem exists_equivalence_ho_vect_derivedCategory [CharZero k]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    ∃ E : hoFunctor.obj (moduleCategory (groundSemifree k)) ≌ DerivedCategory (ModuleCat.{u} k),
      Nonempty (moduleHo (groundSemifree k) ⋙ E.functor ≅
        SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q) := by
  let W := SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj
  have := isLocalization_moduleHo (groundSemifree k)
  let T := (SemifreeModuleCat.toCochainVect k).asEquivalence
  have : (SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q).IsLocalization W :=
    Functor.IsLocalization.of_equivalence_source DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)) _ _ T.symm
      (fun X Y f hf => MorphismProperty.le_isoClosure _ _
        ((SemifreeModuleCat.quasiIso_toCochainVect_iff _).1
          (((HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)).arrow_mk_iso_iff
            (((Functor.mapArrowFunctor _ _).mapIso T.counitIso).app (Arrow.mk f))).2 hf)))
      (fun X Y f hf => Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)) _
          ((SemifreeModuleCat.quasiIso_toCochainVect_iff f).2 hf))
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight T.counitIso _ ≪≫
        Functor.leftUnitor _)
  exact ⟨Localization.uniq (moduleHo (groundSemifree k))
      (SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q) W,
    ⟨Localization.compUniqFunctor _ _ _⟩⟩

end SatakeTheory.RankOne.DerivedGeometry
