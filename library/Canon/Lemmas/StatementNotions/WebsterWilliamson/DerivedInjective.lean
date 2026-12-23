import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLocalisation

/-!
# Right derived functors of injective objects

## Main results

* `CategoryTheory.Functor.isZero_homology_of_injective`: the right derived functors vanish on
  injective objects outside degree zero.
-/

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

/-- The right derived functors vanish on injective objects outside degree zero. -/
theorem isZero_homology_of_injective (X : A) [Injective X] {j : ℤ} (hj : j ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor B j).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X))) := by
  let L := (HomologicalComplex.single A (.up ℤ) 0).obj X
  let K : HomotopyCategory.Plus A := ⟨(HomotopyCategory.quotient _ _).obj L,
    (HomotopyCategory.plus_quotient_obj_iff _).2 ⟨0, inferInstance⟩⟩
  have hL (n : ℤ) (hn : n ≠ 0) : IsZero (L.X n) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
  have hK (n : ℤ) : Injective (K.obj.as.X n) := by
    obtain rfl | hn := eq_or_ne n 0
    · exact Injective.of_iso (HomologicalComplex.singleObjXSelf _ 0 X).symm ‹_›
    · exact (hL n hn).injective
  have := F.isIso_rightDerivedUnit_of_injective hK
  let e : (DerivedCategory.Plus.singleFunctor A 0).obj X ≅ DerivedCategory.Plus.Qh.obj K :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app X ≪≫
      (DerivedCategory.quotientCompQhIso _).symm.app L)
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero (hL j hj))).of_iso
    ((DerivedCategory.Plus.homologyFunctor _ j).mapIso (F.rightDerivedFunctorPlus.mapIso e ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm) ≪≫
        (DerivedCategory.homologyFunctorFactorsh _ j).app _ ≪≫
          (HomotopyCategory.homologyFunctorFactors _ _ j).app _)

end CategoryTheory.Functor
