import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# The sheaf of the maps between the restrictions of two sheaves

The maps between the restrictions of two sheaves of modules `K` and `L` to the objects of a site
form a sheaf. Its sections can be evaluated at the sections of `K`.

## Main definitions and results

* `WebsterWilliamson.localMapsSheaf L`: the sheaves of maps to `L`.
* `WebsterWilliamson.localMapsValue K L`: the values of the maps.
* `WebsterWilliamson.nonempty_mapsSheaf_iso`: the sheaves of maps are those of the maps from the
  restrictions of `K`, extended by zero.
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] (K L : Sheaf J (ModuleCat.{0} R))

variable (J) in
/-- The presheaf of the maps between the restrictions of two sheaves. -/
abbrev localMaps : Cᵒᵖ ⥤ ModuleCat.{0} R :=
  ((mapsPresheaf R (extendedRestriction J R)).obj L).obj (op K)

/-- The sections of the presheaf of the maps between the restrictions of two sheaves. -/
def localMapsEquiv (X : C) : (localMaps J K L).obj (op X) ≃ₗ[R]
    ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ L.obj) :=
  (mapsToEquiv R).symm.trans (restrictedMapsEquiv X K L)

variable {K L}

/-- The maps between the restrictions are compatible with the restriction to another object. -/
theorem localMapsEquiv_map {X Y : C} (f : Y ⟶ X) (s : (localMaps J K L).obj (op X)) :
    localMapsEquiv K L Y ((localMaps J K L).map f.op s) =
      (presheafHom K.obj L.obj).map f.op (localMapsEquiv K L X s) := by
  obtain ⟨s, rfl⟩ := (mapsToEquiv R).surjective s
  refine NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  have h₁ : (localMaps J K L).map f.op (mapsToEquiv R s) =
    mapsToEquiv R (((extendedRestriction J R).map f).app K ≫ s) := map_mapsToEquiv _ s
  rw [h₁]
  refine (congrArg (fun s ↦ restrictedApp (restrictedMapsEquiv Y K L s) Z.unop.hom x)
    ((mapsToEquiv R).symm_apply_apply _)).trans ?_
  refine (restrictedApp_extendedRestriction_map_app f s Z.unop.hom x).trans ?_
  exact congrArg (fun s ↦ restrictedApp (restrictedMapsEquiv X K L s) (Z.unop.hom ≫ f) x)
    ((mapsToEquiv R).symm_apply_apply s).symm

/-- The values of the restriction of a map. -/
theorem restrictedApp_localMapsEquiv_map {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : (localMaps J K L).obj (op X)) (x : K.obj.obj (op Z)) :
    restrictedApp (localMapsEquiv K L Y ((localMaps J K L).map f.op s)) g x =
      restrictedApp (localMapsEquiv K L X s) (g ≫ f) x := by
  rw [localMapsEquiv_map]
  rfl

variable (K L) in
/-- The maps between the restrictions of two sheaves form a sheaf. -/
theorem isSheaf_localMaps : Presheaf.IsSheaf J (localMaps J K L) := by
  refine isSheaf_of_isSheaf_forget ?_
  refine (Presieve.isSheaf_iff_of_nat_equiv (P₂ := presheafHom K.obj L.obj)
    (fun X ↦ (localMapsEquiv K L X).toEquiv) fun X Y f s ↦ localMapsEquiv_map f s).2 ?_
  exact (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.IsSheaf.hom K.obj L.obj L.property)

variable (L) in
/-- The sheaves of the maps between the restrictions of two sheaves. -/
def localMapsSheaf : (Sheaf J (ModuleCat.{0} R))ᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R) :=
  ObjectProperty.lift _ ((mapsPresheaf R (extendedRestriction J R)).obj L)
    fun K ↦ isSheaf_localMaps K.unop L

variable (L) in
/-- The sheaves of the maps between the restrictions are those of the maps from the restrictions of
`K`, extended by zero. -/
theorem nonempty_mapsSheaf_iso :
    Nonempty ((mapsSheaf J R (extendedRestriction J R)).obj L ≅ localMapsSheaf L) :=
  ⟨Functor.isoWhiskerLeft (localMapsSheaf L)
    (asIso (sheafificationAdjunction J (ModuleCat.{0} R)).counit)⟩

/-- The map between the sections over `X` that a map between the restrictions to `X` defines. -/
def localMapsApp (X : C) :
    (localMaps J K L).obj (op X) →ₗ[R] K.obj.obj (op X) →ₗ[R] L.obj.obj (op X) where
  toFun s := restrictedApp (localMapsEquiv K L X s) (𝟙 X)
  map_add' s t := congrArg (restrictedApp · (𝟙 X)) (map_add (localMapsEquiv K L X) s t)
  map_smul' r s := congrArg (restrictedApp · (𝟙 X)) (map_smul (localMapsEquiv K L X) r s)

variable (K L) in
/-- The value of a map between the restrictions of two sheaves at a section. -/
def localMapsValue : localMaps J K L ⊗ K.obj ⟶ L.obj where
  app X := ModuleCat.ofHom (TensorProduct.lift (localMapsApp X.unop))
  naturality X _ f := ModuleCat.hom_ext (TensorProduct.ext' fun s x ↦
    (restrictedApp_localMapsEquiv_map f.unop (𝟙 _) s _).trans ((congrArg
      (fun g ↦ restrictedApp (localMapsEquiv K L X.unop s) g (K.obj.map f x))
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (restrictedApp_map (localMapsEquiv K L X.unop s) (𝟙 _) f.unop x)))

/-- The value of the composite with a map of sheaves. -/
theorem localMapsValue_map {K' : Sheaf J (ModuleCat.{0} R)} (e : K ⟶ K') {X : C}
    (s : (localMaps J K' L).obj (op X)) (x : K.obj.obj (op X)) :
    (localMapsValue K L).app (op X) (((localMapsSheaf L).map e.op).hom.app (op X) s ⊗ₜ[R] x) =
      (localMapsValue K' L).app (op X) (s ⊗ₜ[R] e.hom.app (op X) x) := by
  obtain ⟨s, rfl⟩ := (mapsToEquiv R).surjective s
  have h₁ : ((localMapsSheaf L).map e.op).hom.app (op X) (mapsToEquiv R s) =
    mapsToEquiv R (((extendedRestriction J R).obj X).map e ≫ s) := map_mapsToEquiv _ s
  rw [h₁]
  refine (congrArg (fun s ↦ restrictedApp (restrictedMapsEquiv X K L s) (𝟙 X) x)
    ((mapsToEquiv R).symm_apply_apply _)).trans ?_
  refine (restrictedApp_extendedRestriction_map e s (𝟙 X) x).trans ?_
  exact congrArg (fun s ↦ restrictedApp (restrictedMapsEquiv X K' L s) (𝟙 X) (e.hom.app (op X) x))
    ((mapsToEquiv R).symm_apply_apply s).symm

end WebsterWilliamson
