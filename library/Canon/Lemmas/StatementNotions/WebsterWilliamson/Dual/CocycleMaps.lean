import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Maps in the derived category as cocycles

Let `F` be an exact functor between abelian categories, and let `K` and `I` be complexes that are
bounded below. Let the maps from `F K` to `I⟦j⟧` in the derived category be the maps of complexes up
to homotopy, for example if the objects of `I` are injective. Then they are the cohomology classes
of degree `j` of the complex of the maps from `F K` to `I`.

## Main definitions and results

* `WebsterWilliamson.cocycleMap`: the map in the derived category that a cocycle defines.
* `WebsterWilliamson.surjective_cocycleMap`, `WebsterWilliamson.cocycleMap_eq_zero_iff`: every map
  comes from a cocycle, which is unique up to coboundaries.
-/

open CategoryTheory Limits CochainComplex.HomComplex DerivedCategory
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {K : CochainComplex.Plus A} {I : CochainComplex.Plus B} {j : ℤ} {R : Type*} [CommRing R]
  [Linear R B]

variable (R) in
/-- The maps between bounded below complexes are those in the derived category of all complexes. -/
def plusMapsEquiv {X Y : Plus B} : (X ⟶ Y) ≃ₗ[R] (Plus.ι.obj X ⟶ Plus.ι.obj Y) :=
  .ofBijective (Plus.ι.mapLinearMap R)
    (by exact (Functor.FullyFaithful.ofFullyFaithful Plus.ι).map_bijective _ _)

variable (I j) in
/-- The shifts of a bounded below complex in the derived category. -/
def shiftPlusIso : Qh.obj ((HomotopyCategory.quotient B _).obj (I.obj⟦j⟧)) ≅
    Plus.ι.obj ((Plus.Q.obj I)⟦j⟧) :=
  Qh.mapIso (((HomotopyCategory.quotient B _).commShiftIso j).app I.obj) ≪≫
    (Qh.commShiftIso j).app _ ≪≫ ((Plus.ι.commShiftIso j).app (Plus.Q.obj I)).symm

variable (F K I j R) in
/-- The maps from the value of an exact functor to a shift in the derived category. -/
def exactMapsEquiv :
    (Qh.obj ((HomotopyCategory.quotient B _).obj ((F.mapHomologicalComplex _).obj K.obj)) ⟶
      Qh.obj ((HomotopyCategory.quotient B (.up ℤ)).obj (I.obj⟦j⟧))) ≃ₗ[R]
        (F.mapDerivedPlus.obj (Plus.Q.obj K) ⟶ (Plus.Q.obj I)⟦j⟧) :=
  (Linear.homCongr R (F.mapDerivedCategoryFactorsh.app
    ((HomotopyCategory.quotient A _).obj K.obj)).symm (shiftPlusIso I j)).trans
      (plusMapsEquiv R (X := F.mapDerivedPlus.obj (Plus.Q.obj K))).symm

theorem ι_map_exactMapsEquiv (f) : Plus.ι.map (exactMapsEquiv F K I j R f) =
    (F.mapDerivedCategoryFactorsh.hom.app _ ≫ f) ≫ (shiftPlusIso I j).hom :=
  (plusMapsEquiv R).apply_symm_apply _

theorem mapDerivedPlus_app_comp_exactMapsEquiv (α : F ⟶ G) (f) :
    (NatTrans.mapDerivedPlus α).app (Plus.Q.obj K) ≫ exactMapsEquiv G K I j R f =
      exactMapsEquiv F K I j R (Qh.map ((HomotopyCategory.quotient B _).map
        ((NatTrans.mapHomologicalComplex α _).app K.obj)) ≫ f) := by
  refine Plus.ι.map_injective ((Plus.ι.map_comp _ _).trans ?_)
  refine (congrArg₂ (· ≫ ·) (NatTrans.ι_map_mapDerivedPlus_app α _)
    (ι_map_exactMapsEquiv (R := R) f)).trans (Eq.trans ?_ (ι_map_exactMapsEquiv _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ f) (mapDerived_app_Qh α _)

variable (R) in
/-- The map in the derived category that a cocycle of maps defines. -/
def cocycleMap : Cocycle ((F.mapHomologicalComplex _).obj K.obj) I.obj j →ₗ[R]
    (F.mapDerivedPlus.obj (Plus.Q.obj K) ⟶ (Plus.Q.obj I)⟦j⟧) where
  toFun z := exactMapsEquiv F K I j R
    (Qh.map ((HomotopyCategory.quotient B _).map (Cocycle.equivHomShift.symm z)))
  map_add' _ _ := by simp
  map_smul' r z := by
    have h : Cocycle.equivHomShift.symm (r • z) = r • Cocycle.equivHomShift.symm z := by
      ext
      simp [Cocycle.equivHomShift_symm_apply]
    rw [h, Functor.map_smul, Functor.map_smul, map_smul]
    rfl

theorem mapDerivedPlus_app_comp_cocycleMap (α : F ⟶ G)
    (z : Cocycle ((G.mapHomologicalComplex _).obj K.obj) I.obj j) :
    (NatTrans.mapDerivedPlus α).app (Plus.Q.obj K) ≫ cocycleMap R z =
      cocycleMap R (z.precomp ((NatTrans.mapHomologicalComplex α _).app K.obj)) := by
  refine (mapDerivedPlus_app_comp_exactMapsEquiv α _).trans (congrArg (exactMapsEquiv F K I j R) ?_)
  rw [Cocycle.equivHomShift_symm_precomp, Functor.map_comp, Functor.map_comp]

theorem bijective_map_injective (hI : ∀ n, Injective (I.obj.X n)) (L : CochainComplex B ℤ) :
    Function.Bijective (Qh.map : ((HomotopyCategory.quotient B _).obj L ⟶
      (HomotopyCategory.quotient B (.up ℤ)).obj (I.obj⟦j⟧)) → _) := by
  obtain ⟨I, n, hn⟩ := I
  have := I.isKInjective_of_injective n
  exact CochainComplex.IsKInjective.Qh_map_bijective _ _

section

variable (h : Function.Bijective (Qh.map :
  ((HomotopyCategory.quotient B _).obj ((F.mapHomologicalComplex _).obj K.obj) ⟶
    (HomotopyCategory.quotient B (.up ℤ)).obj (I.obj⟦j⟧)) → _))

include h

/-- If the maps in the derived category are the maps of complexes up to homotopy, every map comes
from a cocycle. -/
theorem surjective_cocycleMap :
    Function.Surjective (cocycleMap R (F := F) (K := K) (I := I) (j := j)) :=
  (exactMapsEquiv F K I j R).surjective.comp (h.2.comp
    ((Functor.map_surjective _).comp Cocycle.equivHomShift.symm.surjective))

/-- If the maps in the derived category are the maps of complexes up to homotopy, a cocycle defines
the zero map exactly if it is a coboundary. -/
theorem cocycleMap_eq_zero_iff {z : Cocycle ((F.mapHomologicalComplex _).obj K.obj) I.obj j} :
    cocycleMap R z = 0 ↔ z ∈ coboundaries _ _ _ :=
  (exactMapsEquiv F K I j R).map_eq_zero_iff.trans
    (((injective_iff_map_eq_zero' Qh.mapAddHom).1 h.1 _).trans
      (CohomologyClass.toHom_mk_eq_zero_iff z))

end

end WebsterWilliamson
