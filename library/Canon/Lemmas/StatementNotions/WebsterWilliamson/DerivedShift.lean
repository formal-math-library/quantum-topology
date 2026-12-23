import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Transformations of exact functors and shifts

The transformations of functors on derived categories that come from transformations of exact
functors, or from the composite of two exact functors, commute with shifts.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

section

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

instance (α : F ⟶ G) : NatTrans.CommShift (NatTrans.mapDerived α) ℤ := by
  have : NatTrans.CommShift (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)) ℤ :=
    ⟨fun _ ↦ NatTrans.ext (funext fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
      (Category.id_comp _).trans (Category.comp_id _).symm)⟩
  apply CochainComplex.commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft Q (NatTrans.mapDerived α) = F.mapDerivedCategoryFactors.hom ≫
      Functor.whiskerRight (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)) Q ≫
        G.mapDerivedCategoryFactors.inv from
    NatTrans.ext (funext fun K ↦ NatTrans.mapDerived_app α K)]
  infer_instance

instance (α : F ⟶ G) : NatTrans.CommShift (NatTrans.mapDerivedPlus α) ℤ := by
  apply commShift_of_whiskerRight_faithful _ Plus.ι
  rw [show Functor.whiskerRight (NatTrans.mapDerivedPlus α) Plus.ι = (mapDerivedPlusι F).hom ≫
      Functor.whiskerLeft Plus.ι (NatTrans.mapDerived α) ≫ (mapDerivedPlusι G).inv from
    NatTrans.ext (funext fun X ↦ (NatTrans.ι_map_mapDerivedPlus_app α X).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)]
  infer_instance

variable (F) in
/-- The identity of an exact functor induces the identity on bounded below derived categories. -/
theorem mapDerivedPlus_refl : NatIso.mapDerivedPlus (Iso.refl F) = Iso.refl F.mapDerivedPlus := by
  have h : (NatIso.mapDerived (Iso.refl F)).hom = 𝟙 F.mapDerivedCategory :=
    Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K ↦
      (NatTrans.mapDerived_app (𝟙 F) K).trans (by
        rw [NatTrans.mapHomologicalComplex_id]
        simp)
  ext X
  have h' : Plus.ι.map ((NatIso.mapDerivedPlus (Iso.refl F)).hom.app X) =
      (NatIso.mapDerived (Iso.refl F)).hom.app X.obj :=
    (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _
  exact h'.trans (congr_app h X.obj)

end

instance (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)] :
    NatTrans.CommShift (F.mapDerivedPlusComp G).inv ℤ := by
  rw [show (F.mapDerivedPlusComp G).inv = (derivedPlusCompIso (Iso.refl (F ⋙ G))).hom from
    (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (congrArg Iso.hom (mapDerivedPlus_refl _)).symm)]
  infer_instance

end StatementNotions.WebsterWilliamson
