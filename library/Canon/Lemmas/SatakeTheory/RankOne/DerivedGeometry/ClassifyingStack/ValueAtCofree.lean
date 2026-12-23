import Canon.Lemmas.DerivedGeometry.ClassifyingStack.CofreeCriterion

/-!
# Values at cofree objects, read on complexes

Let a functor to a category `S` be given on a category equivalent to cochain complexes of
comodules, and a functor `U` from `S` to the derived category of vector spaces that forgets on
complexes.  If maps into the values at cofree complexes are maps of the underlying complexes,
then for every functor out of the derived category with these values on complexes, maps into the
images of cofree objects are maps of values.

## Main results

* `Comod.exists_bijective_valueAtCofree`.
-/

open CategoryTheory Limits

universe w v' u' v'' u'' u

noncomputable section

namespace SatakeTheory.RankOne.Comod

open _root_.Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k A)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
  {S : Type u'} [Category.{v'} S] {P : Type u''} [Category.{v''} P]

/-- The counit of the derived adjunction at the class of a complex. -/
theorem derivedAdjunction_counit_app (V : CochainComplex (ModuleCat.{u} k) ℤ) :
    (derivedAdjunction k A).counit.app (DerivedCategory.Q.obj V) =
      (forgetDerived k A).map ((cofree k A).mapDerivedCategoryFactors.hom.app V) ≫
        (Comod.forget k A).mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map ((forgetCofreeAdj k A).mapComplexes.counit.app V) := by
  let : CatCommSq ((Comod.forget k A).mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q (Comod.forget k A).mapDerivedCategory :=
    ⟨(Comod.forget k A).mapDerivedCategoryFactors.symm⟩
  let : CatCommSq ((cofree k A).mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q (cofree k A).mapDerivedCategory :=
    ⟨(cofree k A).mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_counit_app _ _ _ _ _ _ _ V

/-- **Maps into images of cofree objects are maps of values**, if they are so on complexes. -/
theorem exists_bijective_valueAtCofree (T : P ⥤ CochainComplex (Comod.{u, u, u} k A) ℤ)
    [T.IsEquivalence] (Ψ : P ⥤ S) (U : S ⥤ DerivedCategory (ModuleCat.{u} k))
    (β : Ψ ⋙ U ≅ T ⋙ (Comod.forget k A).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    (hβ : ∀ V : CochainComplex (ModuleCat.{u} k) ℤ, ∃ (C : P)
      (θ : T.obj C ≅ ((cofree k A).mapHomologicalComplex _).obj V),
      ∀ X : S, Function.Bijective fun f : X ⟶ Ψ.obj C =>
        U.map f ≫ β.hom.app C ≫ DerivedCategory.Q.map
          (((Comod.forget k A).mapHomologicalComplex _).map θ.hom ≫
            (forgetCofreeAdj k A).mapComplexes.counit.app V))
    (Φ : DerivedCategory (Comod.{u, u, u} k A) ⥤ S)
    (i : T ⋙ DerivedCategory.Q ⋙ Φ ≅ Ψ) :
    ∃ α : Φ ⋙ U ≅ forgetDerived k A,
      ∀ X W, Function.Bijective
        (valueAtCofree Φ α : (X ⟶ Φ.obj ((cofreeDerived k A).obj W)) → _) := by
  let Wq := HomologicalComplex.quasiIso (Comod.{u, u, u} k A) (ComplexShape.up ℤ)
  let E := T.asEquivalence
  have : (T ⋙ DerivedCategory.Q).IsLocalization (Wq.inverseImage T) :=
    Functor.IsLocalization.of_equivalence_source DerivedCategory.Q Wq _ _ E.symm
      (fun X Y f hf => MorphismProperty.le_isoClosure _ _
        ((Wq.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso E.counitIso).app
          (Arrow.mk f))).2 hf))
      (fun X Y f hf => Localization.inverts DerivedCategory.Q Wq _ hf)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _)
  let : Localization.Lifting (T ⋙ DerivedCategory.Q) (Wq.inverseImage T)
      (Ψ ⋙ U) (Φ ⋙ U) := ⟨Functor.isoWhiskerRight i U⟩
  let : Localization.Lifting (T ⋙ DerivedCategory.Q) (Wq.inverseImage T)
      (T ⋙ (Comod.forget k A).mapHomologicalComplex _ ⋙ DerivedCategory.Q) (forgetDerived k A) :=
    ⟨Functor.isoWhiskerLeft T (Comod.forget k A).mapDerivedCategoryFactors⟩
  let α : Φ ⋙ U ≅ forgetDerived k A := Localization.liftNatIso (T ⋙ DerivedCategory.Q)
    (Wq.inverseImage T) (Ψ ⋙ U)
    (T ⋙ (Comod.forget k A).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    _ _ β
  refine ⟨α, fun X W => ?_⟩
  -- it is enough to treat classes of complexes
  suffices h : ∀ V : CochainComplex (ModuleCat.{u} k) ℤ, Function.Bijective
      (valueAtCofree Φ α :
        (X ⟶ Φ.obj ((cofreeDerived k A).obj (DerivedCategory.Q.obj V))) → _) by
    let e := DerivedCategory.Q.objObjPreimageIso W
    have hnat : ∀ f : X ⟶ Φ.obj ((cofreeDerived k A).obj (DerivedCategory.Q.obj
          (DerivedCategory.Q.objPreimage W))),
        valueAtCofree Φ α (f ≫ Φ.map ((cofreeDerived k A).map e.hom)) =
          valueAtCofree Φ α f ≫ e.hom := fun f => by
      have h₁ : U.map (Φ.map ((cofreeDerived k A).map e.hom)) ≫ α.hom.app _ =
          α.hom.app _ ≫ (forgetDerived k A).map ((cofreeDerived k A).map e.hom) :=
        α.hom.naturality _
      simp only [valueAtCofree, Functor.map_comp, Category.assoc]
      rw [reassoc_of% h₁]
      exact congrArg (fun t => U.map f ≫ α.hom.app _ ≫ t)
        ((derivedAdjunction k A).counit.naturality e.hom)
    exact (Function.Bijective.of_comp_iff _ (Iso.homToEquiv
        (Φ.mapIso ((cofreeDerived k A).mapIso e))).bijective).1
      ((congrArg Function.Bijective (funext hnat)).mpr
        ((Iso.homToEquiv e).bijective.comp (h _)))
  intro V
  obtain ⟨C, θ, hC⟩ := hβ V
  let j : Φ.obj ((cofreeDerived k A).obj (DerivedCategory.Q.obj V)) ≅ Ψ.obj C :=
    Φ.mapIso ((cofree k A).mapDerivedCategoryFactors.app V ≪≫
      DerivedCategory.Q.mapIso θ.symm) ≪≫ i.app C
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((hC X).comp (Iso.homToEquiv j).bijective)
  have hα : α.hom.app (DerivedCategory.Q.obj (T.obj C)) = U.map (i.hom.app C) ≫ β.hom.app C ≫
      (Comod.forget k A).mapDerivedCategoryFactors.inv.app (T.obj C) :=
    Localization.liftNatTrans_app (L := T ⋙ DerivedCategory.Q) (Wq.inverseImage T) (Ψ ⋙ U)
      (T ⋙ (Comod.forget k A).mapHomologicalComplex _ ⋙ DerivedCategory.Q) (Φ ⋙ U)
      (forgetDerived k A)
      β.hom C
  have h₁ : ∀ {Y Y'} (g : Y ⟶ Y'), U.map (Φ.map g) ≫ α.hom.app Y' =
      α.hom.app Y ≫ (forgetDerived k A).map g := fun g => α.hom.naturality g
  have h₂ := (Comod.forget k A).mapDerivedCategoryFactors.hom.naturality θ.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₂
  change valueAtCofree Φ α f = U.map (f ≫ j.hom) ≫ β.hom.app C ≫ DerivedCategory.Q.map _
  simp only [valueAtCofree, derivedAdjunction_counit_app, j, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (h₁ ((cofree k A).mapDerivedCategoryFactors.hom.app V))]
  refine congrArg
    (U.map f ≫ U.map (Φ.map ((cofree k A).mapDerivedCategoryFactors.hom.app V)) ≫ ·) ?_
  have h₃ : α.hom.app (DerivedCategory.Q.obj (((cofree k A).mapHomologicalComplex _).obj V)) =
      U.map (Φ.map (DerivedCategory.Q.map θ.inv)) ≫
        α.hom.app (DerivedCategory.Q.obj (T.obj C)) ≫
        (forgetDerived k A).map (DerivedCategory.Q.map θ.hom) := by
    rw [reassoc_of% (h₁ (DerivedCategory.Q.map θ.inv)), ← Functor.map_comp,
      ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [h₃, hα]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, Iso.inv_hom_id_app_assoc]

end SatakeTheory.RankOne.Comod
