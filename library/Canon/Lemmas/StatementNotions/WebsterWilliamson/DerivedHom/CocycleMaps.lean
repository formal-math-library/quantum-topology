import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.CocycleMaps

/-!
# Compositions of the maps that cocycles define

Let `F` be an exact functor between abelian categories. The map `F K ⟶ L⟦j⟧` in the derived category
that a cocycle of maps defines is natural in the complexes `K` and `L`.

## Main results

* `WebsterWilliamson.map_comp_cocycleMap`, `WebsterWilliamson.cocycleMap_comp_map`
-/

open CategoryTheory Limits CochainComplex.HomComplex DerivedCategory

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {K K' : CochainComplex.Plus A} {L L' : CochainComplex.Plus B} {j : ℤ}
  {R : Type*} [CommRing R] [Linear R B]

theorem map_comp_exactMapsEquiv (a : K ⟶ K') (f) :
    F.mapDerivedPlus.map (Plus.Q.map a) ≫ exactMapsEquiv F K' L j R f =
      exactMapsEquiv F K L j R (Qh.map ((HomotopyCategory.quotient B _).map
        ((F.mapHomologicalComplex _).map a.hom)) ≫ f) := by
  refine Plus.ι.map_injective ((Plus.ι.map_comp _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (ι_map_exactMapsEquiv (R := R) f)).trans
    (Eq.trans ?_ (ι_map_exactMapsEquiv _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ f) (F.mapDerivedCategoryFactorsh.hom.naturality
    ((HomotopyCategory.quotient A _).map a.hom))

/-- The map that a cocycle defines is natural in the first complex. -/
theorem map_comp_cocycleMap (a : K ⟶ K')
    (z : Cocycle ((F.mapHomologicalComplex _).obj K'.obj) L.obj j) :
    F.mapDerivedPlus.map (Plus.Q.map a) ≫ cocycleMap R z =
      cocycleMap R (z.precomp ((F.mapHomologicalComplex _).map a.hom)) := by
  refine (map_comp_exactMapsEquiv a _).trans (congrArg (exactMapsEquiv F K L j R) ?_)
  rw [Cocycle.equivHomShift_symm_precomp, Functor.map_comp, Functor.map_comp]

theorem shiftPlusIso_naturality (b : L ⟶ L') :
    Qh.map ((HomotopyCategory.quotient B _).map ((shiftFunctor _ j).map b.hom)) ≫
        (shiftPlusIso L' j).hom =
      (shiftPlusIso L j).hom ≫ Plus.ι.map ((shiftFunctor _ j).map (Plus.Q.map b)) := by
  let q := (HomotopyCategory.quotient B (.up ℤ)).map b.hom
  have h₁ := congrArg Qh.map (((HomotopyCategory.quotient B _).commShiftIso j).hom.naturality b.hom)
  have h₂ := (Qh.commShiftIso j).hom.naturality q
  have h₃ := (Plus.ι.commShiftIso j).inv.naturality (Plus.Q.map b)
  rw [Functor.map_comp, Functor.map_comp] at h₁
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) h₃) (Category.assoc _ _ _).symm)

/-- The map that a cocycle defines is natural in the second complex. -/
theorem cocycleMap_comp_map (z : Cocycle ((F.mapHomologicalComplex _).obj K.obj) L.obj j)
    (b : L ⟶ L') : cocycleMap R z ≫ (Plus.Q.map b)⟦j⟧' = cocycleMap R (z.postcomp b.hom) := by
  refine Plus.ι.map_injective ((Plus.ι.map_comp _ _).trans ?_)
  refine (congrArg (· ≫ _) (ι_map_exactMapsEquiv (R := R) _)).trans
    (Eq.trans ?_ (ι_map_exactMapsEquiv _).symm)
  rw [Cocycle.equivHomShift_symm_postcomp, Functor.map_comp, Functor.map_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (shiftPlusIso_naturality b).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact Category.assoc _ _ _

end WebsterWilliamson
