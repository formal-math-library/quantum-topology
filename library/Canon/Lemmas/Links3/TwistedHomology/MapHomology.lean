import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The class of a cycle under a functor that preserves homology

The homology of a complex of modules is compatible with restriction of scalars: a map from a complex
over `k` to the restriction of a complex over `k'` sends the class of a cycle to the class of its
image.
-/

universe u

open CategoryTheory

namespace CategoryTheory.ShortComplex

open Limits

/-- A functor that preserves homology sends the class of a cycle to the class of its image. -/
theorem homologyπ_comp_mapHomologyIso_hom {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  have h1 : F.map h.π ≫ F.map h.homologyIso.inv = F.map h.cyclesIso.inv ≫ F.map S.homologyπ := by
    rw [← F.map_comp, ← F.map_comp, h.π_comp_homologyIso_inv]
  have h2 : (S.mapHomologyIso F).hom = (h.map F).homologyIso.hom ≫ F.map h.homologyIso.inv :=
    congrArg Iso.hom (h.mapHomologyIso_eq F)
  have h3 : (S.mapCyclesIso F).hom = (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv :=
    congrArg Iso.hom (h.mapCyclesIso_eq F)
  have h4 := (h.map F).homologyπ_comp_homologyIso_hom
  calc (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
      = ((S.map F).homologyπ ≫ (h.map F).homologyIso.hom) ≫ F.map h.homologyIso.inv := by
        rw [h2]
        exact (Category.assoc _ _ _).symm
    _ = (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv := by
        rw [h4]
        exact Category.assoc _ _ _
    _ = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
        refine (congrArg ((h.map F).cyclesIso.hom ≫ ·) h1).trans ?_
        rw [h3]
        exact (Category.assoc _ _ _).symm

end CategoryTheory.ShortComplex

/-- A map `f` from a complex over `k` to the restriction along `σ : k → k'` of a complex over `k'`
sends the class of a cycle `z` to the class of the cycle `f z`. -/
theorem HomologicalComplex.homologyMap_restrictScalars_homologyπ {k k' : Type u} [CommRing k]
    [CommRing k'] (σ : k →+* k') {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} k) c} {K' : HomologicalComplex (ModuleCat.{u} k') c}
    (f : K ⟶ ((ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex c).obj K') (n : ι)
    (z : K.cycles n) (w : K'.cycles n) (h : K'.iCycles n w = f.f n (K.iCycles n z)) :
    (homologyMap f n ≫ ((K'.sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} σ)).hom)
      (K.homologyπ n z) = K'.homologyπ n w := by
  let F := ModuleCat.restrictScalars.{u} σ
  let S := K'.sc n
  have h1 : K.homologyπ n ≫ homologyMap f n ≫ (S.mapHomologyIso F).hom =
      (cyclesMap f n ≫ (S.mapCyclesIso F).hom) ≫ F.map S.homologyπ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (S.mapHomologyIso F).hom) (homologyπ_naturality f n)).trans
        ((Category.assoc _ _ _).trans ((congrArg (cyclesMap f n ≫ ·)
          (S.homologyπ_comp_mapHomologyIso_hom F)).trans (Category.assoc _ _ _).symm)))
  have h2 : (cyclesMap f n ≫ (S.mapCyclesIso F).hom) ≫ F.map S.iCycles = K.iCycles n ≫ f.f n :=
    (Category.assoc _ _ _).trans ((congrArg (cyclesMap f n ≫ ·)
      (S.mapCyclesIso_hom_iCycles F)).trans (cyclesMap_i f n))
  have h3 : (cyclesMap f n ≫ (S.mapCyclesIso F).hom) z = w :=
    (ModuleCat.mono_iff_injective (S.iCycles)).1 inferInstance
      ((ConcreteCategory.congr_hom h2 z).trans h.symm)
  exact (ConcreteCategory.congr_hom h1 z).trans (congrArg S.homologyπ h3)
