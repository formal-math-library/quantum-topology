import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescent

/-!
# Restriction along an open immersion and extension from its image

For an open immersion `j : V ⟶ Y` the map from a D-module to its extension from the image of `j`
becomes invertible along `j`, and the maps into such an extension are the maps of the restrictions
along `j`.

## Main results

* `LanglandsSatake.isIso_restrictDModules_map_extendFromOpenUnit`
* `LanglandsSatake.bijective_restrictDModules_map`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

/-- Restriction between equal opens is bijective. -/
theorem bijective_resHom_of_eq {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (M : SheafOfModules.{u} R)
    {V W : Opens X} (h : V ≤ W) (e : V = W) : Function.Bijective (resHom M h) := by
  subst e
  have hid : ∀ x, resHom M h x = x := fun x =>
    (ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op V)))) x).trans
        (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) x)
  rw [show ⇑(resHom M h) = id from funext hid]
  exact Function.bijective_id

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- Along `j` the map to the extension from the image is invertible. -/
theorem isIso_restrictDModules_map_extendFromOpenUnit
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsIso ((restrictDModules j).map
      ((extendFromOpenUnit j.left.opensRange (differentialOperatorSheaf Y)).app N)) :=
  isIso_of_bijective_app_affine _ fun W _ =>
    bijective_resHom_of_eq N inf_le_right (inf_eq_right.2 (j.left.image_le_opensRange W))

/-- **Maps into the extension from the image are the maps of the restrictions.** -/
theorem bijective_restrictDModules_map
    (M N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Function.Bijective fun h : M ⟶
      (extendFromOpen j.left.opensRange (differentialOperatorSheaf Y)).obj N =>
        (restrictDModules j).map h := by
  let adj := restrictDModulesAdjunction j
  let E := (extendFromOpen j.left.opensRange (differentialOperatorSheaf Y)).obj N
  have hu : IsIso (adj.unit.app E) := isIso_of_bijective_app_affine _ fun W _ => by
    refine bijective_resHom_of_eq N (inf_le_inf_left _ (j.left.image_preimage_le W)) ?_
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_left_idem]
  have h : (fun g : M ⟶ E => (restrictDModules j).map g) =
      fun g => (adj.homEquiv _ _).symm (g ≫ adj.unit.app E) := by
    funext g
    refine (adj.homEquiv _ _).injective
      (Eq.trans ?_ ((adj.homEquiv _ _).apply_symm_apply _).symm)
    exact (adj.homEquiv_unit (X := M) (f := (restrictDModules j).map g)).trans
      (adj.unit.naturality g).symm
  change Function.Bijective fun g : M ⟶ E => (restrictDModules j).map g
  rw [h]
  exact (adj.homEquiv _ _).symm.bijective.comp (asIso (adj.unit.app E)).homToEquiv.bijective

end SatakePackage.LanglandsSatake

end
