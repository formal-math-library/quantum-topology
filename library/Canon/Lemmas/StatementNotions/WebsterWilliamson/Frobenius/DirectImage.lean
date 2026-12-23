import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdjunct
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Filtration

/-!
# Direct images of sheaves with Frobenius maps

Without its Frobenius map, the derived direct image of a complex of sheaves with Frobenius maps is
the derived direct image of the complex. Its Frobenius map is base change, followed by the direct
image of the Frobenius map.

## Main result

* `WebsterWilliamson.FrobeniusSheaf.exists_forgetPlus_directImage_iso`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X Y : TopCat.{0}} (φ : X ⟶ X) {ψ : Y ⟶ Y}

/-- The Frobenius map of a complex, as a map to its derived direct image. -/
def strPlus : forgetPlus φ ⟶ forgetPlus φ ⋙ directImagePlus ℂ φ where
  app E := (directImageAdjunction ℂ φ).homEquiv _ _ ((inversePlus φ).app E)
  naturality _ _ g := ((directImageAdjunction ℂ φ).homEquiv_naturality_left _ _).symm.trans
    ((congrArg ((directImageAdjunction ℂ φ).homEquiv _ _) ((inversePlus φ).naturality g)).trans
      ((directImageAdjunction ℂ φ).homEquiv_naturality_right _ _))

/-- The Frobenius map of a complex of sheaves, on complexes up to homotopy. -/
abbrev strHomotopy := homotopyStr (StatementNotions.EndofunctorCoalgebra.structureMap
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ))

/-- The Frobenius map of a complex of injective sheaves. -/
theorem strPlus_app_Qh (K : HomotopyCategory.Plus (FrobeniusSheaf φ))
    (hK : ∀ n, Injective (((Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
      φ)).mapHomotopyCategoryPlus.obj K).obj.as.X n)) :
    (strPlus φ).app (DerivedCategory.Plus.Qh.obj K) =
      (Endofunctor.Coalgebra.forget _).mapDerivedPlusFactors.hom.app K ≫
        (DerivedCategory.Plus.Qh.map ((strHomotopy φ).app K) ≫
          (TopCat.Sheaf.pushforward _ φ).rightDerivedFunctorPlusUnit.app _) ≫
            (directImagePlus ℂ φ).map
              ((Endofunctor.Coalgebra.forget _).mapDerivedPlusFactors.inv.app K) :=
  have := comp_preservesFiniteLimits (Endofunctor.Coalgebra.forget
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)) (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteColimits (Endofunctor.Coalgebra.forget
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)) (TopCat.Sheaf.pullback _ φ)
  homEquiv_mapDerivedPlus (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ)
    (fun _ ↦ (Adjunction.homEquiv_counit _ _ _ _).symm) K hK

variable {φ} (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ)

/-- The Frobenius map of the direct image of a complex is the direct image of its Frobenius map. -/
theorem strHomotopy_directImage (K : HomotopyCategory.Plus (FrobeniusSheaf φ)) :
    (strHomotopy ψ).app ((directImage f h).mapHomotopyCategoryPlus.obj K) =
      (TopCat.Sheaf.pushforward _ f).mapHomotopyCategoryPlus.map ((strHomotopy φ).app K) ≫
        (pushforwardSquarePlusIso ℂ h.symm).hom.app _ := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  let u : U.mapHomotopyCategoryPlus.obj K ⟶ (TopCat.Sheaf.pushforward
      (ModuleCat.{0} ℂ) φ).mapHomotopyCategoryPlus.obj (U.mapHomotopyCategoryPlus.obj K) :=
    (strHomotopy φ).app K
  let v : (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ).mapHomologicalComplex _).obj
        ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as) :=
    (NatTrans.mapHomologicalComplex (StatementNotions.EndofunctorCoalgebra.structureMap _)
      (ComplexShape.up ℤ)).app K.obj.as
  refine ObjectProperty.hom_ext _
    (Eq.trans ?_ (hom_map_comp_pushforwardSquarePlusIso h.symm u v rfl).symm)
  refine congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  exact congrArg ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).map (K.obj.as.X n).str ≫ ·)
    (Category.id_comp ((eqToHom (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)) h)).app
      (K.obj.as.X n).V)).symm

/-- Without its Frobenius map, the derived direct image is the derived direct image. -/
def forgetPlusDirectImageIso : (directImage f h).rightDerivedFunctorPlus ⋙ forgetPlus ψ ≅
    forgetPlus φ ⋙ directImagePlus ℂ f :=
  have := preservesInjectiveObjects_forget φ
  derivedSquareIso _ _ (Iso.refl _)

/-- The Frobenius map of a derived direct image, as a map to a derived direct image. -/
theorem strPlus_directImage (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    (strPlus ψ).app ((directImage f h).rightDerivedFunctorPlus.obj E) ≫
        (directImagePlus ℂ ψ).map ((forgetPlusDirectImageIso f h).hom.app E) =
      (forgetPlusDirectImageIso f h).hom.app E ≫ (directImagePlus ℂ f).map ((strPlus φ).app E) ≫
        (directImageSquareIso ℂ h.symm).hom.app ((forgetPlus φ).obj E) := by
  have := preservesInjectiveObjects_forget φ
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  let V := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) ψ)
  let D := directImage f h
  let i : D ⋙ V ≅ U ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f := Iso.refl _
  let α := Functor.whiskerLeft D.rightDerivedFunctorPlus (strPlus ψ) ≫
    Functor.whiskerRight (forgetPlusDirectImageIso f h).hom (directImagePlus ℂ ψ)
  let β := (forgetPlusDirectImageIso f h).hom ≫
    Functor.whiskerRight (strPlus φ) (directImagePlus ℂ f) ≫
      Functor.whiskerLeft (forgetPlus φ) (directImageSquareIso ℂ h.symm).hom
  suffices α = β from congr_app this E
  refine ((Functor.whiskeringLeft _ _ _).obj (DerivedCategory.Plus.modelFunctor _)).map_injective
    (NatTrans.ext (funext fun L ↦ ?_))
  let K := (InjectiveObject.ι (FrobeniusSheaf φ)).mapHomotopyCategoryPlus.obj L
  have hK (n : ℤ) : Injective ((U.mapHomotopyCategoryPlus.obj K).obj.as.X n) :=
    U.injective_obj_of_injective (L.obj.as.X n).property
  have h₁ : DerivedCategory.Plus.Qh.map ((homotopySquare i.hom).app K) = 𝟙 _ := by
    refine (congrArg DerivedCategory.Plus.Qh.map (ObjectProperty.hom_ext _ ?_)).trans
      (DerivedCategory.Plus.Qh.map_id _)
    exact (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_id
      ((V.mapHomologicalComplex _).obj ((D.mapHomologicalComplex _).obj K.obj.as))
  exact comp_map_eq_of_model (directImageSquareIso ℂ h.symm).hom
    ((@asIso _ _ _ _ _ (isIso_whisker_unit V D)).app L).isIso_hom
    ((strPlus ψ).naturality (D.rightDerivedFunctorPlusUnit.app K)) (V.mapDerivedPlusFactors.app _)
    (strPlus_app_Qh ψ (D.mapHomotopyCategoryPlus.obj K) fun n ↦ injective_pushforward f _ (hK n))
    (U.mapDerivedPlusFactors.app K) (strPlus_app_Qh φ K hK) h₁ (map_unit_derivedSquareIso U V i L)
    ((TopCat.Sheaf.pushforward _ f).rightDerivedFunctorPlusUnit.naturality ((strHomotopy φ).app K))
    (directImageCompUnit_app_directImageSquareIso ℂ h.symm hK)
    ((congrArg DerivedCategory.Plus.Qh.map (strHomotopy_directImage f h K)).trans
      (DerivedCategory.Plus.Qh.map_comp _ _))

/-- Without its Frobenius map, the derived direct image of a complex is the derived direct image of
the complex, and the Frobenius map is base change followed by the direct image of the Frobenius
map. -/
theorem exists_forgetPlus_directImage_iso :
    ∃ c : (directImage f h).rightDerivedFunctorPlus ⋙ forgetPlus ψ ≅
      forgetPlus φ ⋙ directImagePlus ℂ f, ∀ E, (inversePlus ψ).app _ ≫ c.hom.app E =
        (inverseImagePlus ℂ ψ).map (c.hom.app E) ≫ (baseChange ℂ h.symm).app _ ≫
          (directImagePlus ℂ f).map ((inversePlus φ).app E) :=
  ⟨forgetPlusDirectImageIso f h, fun E ↦ comp_eq_of_homEquiv (directImageSquareIso ℂ h.symm).hom
    (directImageAdjunction ℂ φ) (directImageAdjunction ℂ ψ)
    (((directImageAdjunction ℂ ψ).homEquiv _ _).apply_symm_apply _) (strPlus_directImage f h E)⟩

end WebsterWilliamson.FrobeniusSheaf
