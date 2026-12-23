import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.OpenExtensionRestrict
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.ExtHomBijective

/-!
# Excision for extensions of D-modules

For an open immersion `j : V ⟶ Y`, restriction of D-modules has an exact left adjoint, extension
by zero from the image. So restriction keeps injectives, and it is bijective on the extensions out
of a module with zero stalks off the image of `j`.

## Main results

* `SatakeTheory.bijective_mapExtAddHom_restrictDModules`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement
  SatakePackage.LanglandsSatake SheafOfModules Abelian

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Unit

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (U : Opens T)

/-- The map of a module to the direct image of its restriction to an open. -/
def openDirectImageUnit : 𝟭 (SheafOfModules.{u} R) ⟶ openDirectImage U where
  app M := (extendFromOpenUnit U R).app M
  naturality _ _ f := (extendFromOpenUnit U R).naturality f

variable {U} {D : Type*} [Category D] {F : SheafOfModules.{u} R ⥤ D} {N : SheafOfModules.{u} R}

/-- A functor that inverts the map to the extension inverts it read in the direct image. -/
theorem isIso_map_openDirectImageUnit (h : IsIso (F.map ((extendFromOpenUnit U R).app N))) :
    IsIso (F.map ((openDirectImageUnit U).app N)) :=
  h

/-- The map to the direct image is invertible with that to the extension. -/
theorem isIso_openDirectImageUnit_app (h : IsIso ((extendFromOpenUnit U R).app N)) :
    IsIso ((openDirectImageUnit U).app N) :=
  h

/-- A functor that is bijective on the maps of a module supported in the open to extensions is
bijective on its maps to the modules that the functor takes to their extensions. -/
theorem bijective_map_of_extendFromOpen {A : SheafOfModules.{u} R}
    [IsIso (sectionsSupportedInι A U)]
    (h : IsIso (F.map ((extendFromOpenUnit U R).app N)))
    (hF : Function.Bijective fun g : A ⟶ (extendFromOpen U R).obj N => F.map g) :
    Function.Bijective fun f : A ⟶ N => F.map f := by
  refine (Function.Bijective.of_comp_iff' (f := fun g => g ≫ F.map ((extendFromOpenUnit U R).app N))
    (asIso (F.map ((extendFromOpenUnit U R).app N))).homToEquiv.bijective _).1 ?_
  exact (congrArg Function.Bijective (funext fun f => F.map_comp f _)).mp
    (hF.comp (bijective_comp_extendFromOpenUnit N))

end Unit

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- The unit at an extension from the image is invertible. -/
theorem isIso_unit_extendFromOpen (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsIso ((restrictDModulesAdjunction j).unit.app
      ((openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange).obj N)) :=
  isIso_of_bijective_app_affine _ fun W _ => by
    refine bijective_resHom_of_eq N (inf_le_inf_left _ (j.left.image_preimage_le W)) ?_
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_left_idem]

/-- Along `j` the extension from the image is the module. -/
def restrictExtendFromOpenIso (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (restrictDModules j).obj N ≅ (restrictDModules j).obj
      ((openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange).obj N) :=
  @asIso _ _ _ _ ((restrictDModules j).map ((openDirectImageUnit j.left.opensRange).app N))
    (isIso_map_openDirectImageUnit (isIso_restrictDModules_map_extendFromOpenUnit j N))

/-- The identification is natural. -/
theorem restrictExtendFromOpenIso_naturality
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : M ⟶ N) :
    (restrictDModules j).map
        ((openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange).map f) ≫
        (restrictExtendFromOpenIso j N).inv =
      (restrictExtendFromOpenIso j M).inv ≫ (restrictDModules j).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ((restrictDModules j).map_comp _ _).symm.trans ((congrArg (restrictDModules j).map
    ((openDirectImageUnit j.left.opensRange).naturality f).symm).trans
    ((restrictDModules j).map_comp _ _))

/-- The direct image from the image of `j` is restriction along `j` followed by pushforward. -/
def openDirectImageRestrictIso :
    openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange ≅
      restrictDModules j ⋙ pushforwardDModules j :=
  NatIso.ofComponents (fun N =>
    haveI := isIso_unit_extendFromOpen j N
    asIso ((restrictDModulesAdjunction j).unit.app
        ((openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange).obj N)) ≪≫
      (pushforwardDModules j).mapIso (restrictExtendFromOpenIso j N).symm)
    fun {M N} f => by
      have h := (restrictDModulesAdjunction j).unit.naturality
        ((openDirectImage (R := differentialOperatorSheaf Y) j.left.opensRange).map f)
      dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
        Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h ⊢
      rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, restrictExtendFromOpenIso_naturality]

/-- Restriction along an open immersion keeps injectives. -/
theorem preservesInjectiveObjects_restrictDModules :
    (restrictDModules j).PreservesInjectiveObjects := by
  let adj : pushforwardDModules j ⋙ sectionsSupportedInFunctor j.left.opensRange ⊣
      restrictDModules j :=
    (openDirectImageAdj (R := differentialOperatorSheaf Y) j.left.opensRange).restrictFullyFaithful
      (restrictDModulesAdjunction j).fullyFaithfulROfIsIsoCounit (Functor.FullyFaithful.id _)
      (Iso.refl _) (openDirectImageRestrictIso j)
  have : PreservesLimitsOfSize.{0, 0} (pushforwardDModules j) :=
    (restrictDModulesAdjunction j).rightAdjoint_preservesLimits
  exact ⟨fun {I} hI => Injective.injective_of_adjoint adj I⟩

/-- Restriction is bijective on the maps out of a module supported in the image. -/
theorem bijective_restrictDModules_map_of_supported
    {A : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    [IsIso (sectionsSupportedInι A j.left.opensRange)]
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Function.Bijective fun f : A ⟶ N => (restrictDModules j).map f :=
  bijective_map_of_extendFromOpen (isIso_restrictDModules_map_extendFromOpenUnit j N)
    (bijective_restrictDModules_map j A N)

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf V))]

/-- **Excision**: restriction along an open immersion is bijective on the extensions out of a
module with zero stalks off its image. -/
theorem bijective_mapExtAddHom_restrictDModules
    (A : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (hA : ∀ y : Y.left, y ∉ j.left.opensRange →
      IsZero ((stalkAb (differentialOperatorSheaf Y) y).obj A))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (n : ℕ) :
    Function.Bijective ((restrictDModules j).mapExtAddHom A N n) := by
  have : IsIso (sectionsSupportedInι A j.left.opensRange) := isIso_of_stalkAb _ fun y => by
    by_cases hy : y ∈ j.left.opensRange
    · exact isIso_stalkAb_sectionsSupportedInι _ hy
    · exact (isZero_stalkAb_sectionsSupportedIn _ hy).isIso (hA y hy) _
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := preservesInjectiveObjects_restrictDModules j
  exact bijective_mapExtAddHom_of_hom (restrictDModules j) A
    (fun N => bijective_restrictDModules_map_of_supported j N) N n

end SatakePackage.SatakeTheory

end
