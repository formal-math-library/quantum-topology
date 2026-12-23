import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Derived
import Canon.Lemmas.FurtherTheory.DeRhamLine.PlainComplexes
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization
import Canon.Models.FurtherTheory.QCAffine.SemifreeModules

/-!
# Complexes of vector spaces up to homotopy are the derived category

Over a field of characteristic zero the homotopy category of the modules over the ground algebra is
the derived category of vector spaces, a semifree module going to the complex that it is.  The
infinity-category of the modules over an algebra in degree zero is the derived one.

## Main results

* `DerivedGeometry.DGExamples.isLocalization_semifreeToHo`: the homotopy category of the modules
  over an algebra is the localisation of the semifree modules at the quasi-isomorphisms.
* `DerivedGeometry.DGExamples.exists_equivalence_derivedCategory`
* `DerivedGeometry.DGExamples.exists_isEquivalence_derivedInfinityCategory`
-/

universe w u

open CategoryTheory Opposite Simplicial SSet InfinityCat FurtherTheory.DeRhamLine

noncomputable section

namespace DerivedGeometry.DGExamples

variable {k : Type u} [Field k] [CharZero k]

/-- The modules over an algebra are the localisation of the semifree modules at the
quasi-isomorphisms. -/
theorem isLocalizationAt_toModuleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.1.obj))
      (nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
        toModuleCategory R) := by
  have := quasicategory_moduleCategory R
  have h := isLocalizationAt_comp_of_isEquivalence
    (FurtherTheory.QCAffine.isLocalizationAt_semifreeModules (R := R))
    (isEquivalence_of_isIso (toModuleCategory R))
  rwa [Category.assoc] at h

/-- Semifree modules, in the homotopy category of the modules. -/
abbrev semifreeToHo (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    SemifreeModuleCat R.1.obj ⥤ hoFunctor.obj (moduleCategory R) :=
  nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map
    (nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
      toModuleCategory R))

/-- The homotopy category of the modules is the localisation of the semifree modules at the
quasi-isomorphisms. -/
theorem isLocalization_semifreeToHo (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (semifreeToHo R).IsLocalization (SemifreeModuleCat.quasiIsomorphisms R.1.obj) :=
  have := quasicategory_moduleCategory R
  CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt _ _
    (isLocalizationAt_toModuleCategory R) _ fun _ => rfl

/-- The homotopy category of complexes of vector spaces is the derived category of vector
spaces. -/
theorem exists_equivalence_derivedCategory [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    ∃ E : hoFunctor.obj (moduleCategory (groundSemifree k)) ≌ DerivedCategory (ModuleCat.{u} k),
      Nonempty (semifreeToHo (groundSemifree k) ⋙ E.functor ≅
        SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q) := by
  let W := SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj
  have := isLocalization_semifreeToHo (groundSemifree k)
  let Q := HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)
  let T := (SemifreeModuleCat.toCochainVect k).asEquivalence
  have : (SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q).IsLocalization W :=
    Functor.IsLocalization.of_equivalence_source DerivedCategory.Q Q _ _ T.symm
      (fun X Y f hf => MorphismProperty.le_isoClosure _ _
        ((SemifreeModuleCat.quasiIso_toCochainVect_iff _).1
          ((Q.arrow_mk_iso_iff
            (((Functor.mapArrowFunctor _ _).mapIso T.counitIso).app (Arrow.mk f))).2 hf)))
      (fun X Y f hf => Localization.inverts DerivedCategory.Q Q _
        ((SemifreeModuleCat.quasiIso_toCochainVect_iff f).2 hf))
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight T.counitIso _ ≪≫
        Functor.leftUnitor _)
  exact ⟨Localization.uniq (semifreeToHo (groundSemifree k))
      (SemifreeModuleCat.toCochainVect k ⋙ DerivedCategory.Q) W,
    ⟨Localization.compUniqFunctor _ _ _⟩⟩

/-- The modules over an algebra in degree zero are the derived infinity-category of its modules. -/
theorem exists_isEquivalence_derivedInfinityCategory {A : Type u} [CommRing A] [Algebra k A]
    (hA : IsSemifree (CommDGAlgCat.ofAlgebra k A)) :
    ∃ E : moduleCategory ⟨CommDGAlgCat.ofAlgebra k A, hA⟩ ⟶
      derivedInfinityCategory (ModuleCat.{u} A), IsEquivalence E := by
  have := quasicategory_moduleCategory ⟨CommDGAlgCat.ofAlgebra k A, hA⟩
  have := quasicategory_derivedInfinityCategory (ModuleCat.{u} A)
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u} (ModuleCat.{u} A)
  obtain ⟨E, hE, -⟩ := exists_isEquivalence_zeroBaseChange (deg_ofAlgebra_eq_bot k A)
    (homologyVanishes_ofAlgebra k A) (isLocalizationAt_toModuleCategory ⟨_, hA⟩)
    (isLocalizationAt_zeroHomologyToPlain k A hq)
  exact ⟨E, hE⟩

end DerivedGeometry.DGExamples
