import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalEssentialImage

/-!
# Isomorphisms of restrictions as maps into extensions

An isomorphism of the restrictions of two `D`-modules along an open immersion gives a map from one
into the extension of the other from the image, bijective on the sections inside the image.

## Main results

* `LanglandsSatake.exists_bijective_map_extendFromOpen`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra

/-- Maps `a : A ⟶ A'` and `b : B ⟶ B'` bijective inside an open and an isomorphism `A' ≅ B'` give
a map from `A` into the extension of `B`, bijective inside the open. -/
theorem exists_bijective_map_extendFromOpen_of_iso {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {W : Opens T}
    {A A' B B' : SheafOfModules.{u} R} (a : A ⟶ A') (b : B ⟶ B') (e : A' ≅ B')
    (ha : ∀ O ≤ W, Function.Bijective (a.val.app (op O)))
    (hb : ∀ O ≤ W, Function.Bijective (b.val.app (op O))) :
    ∃ f : A ⟶ (extendFromOpen W R).obj B, ∀ O ≤ W, Function.Bijective (f.val.app (op O)) := by
  obtain ⟨g, hg⟩ := (bijective_comp_into_extendFromOpen (W := W) b hb).2
    ((extendFromOpenUnit W R).app B)
  refine ⟨a ≫ e.hom ≫ g, fun O hO => ?_⟩
  have hB : Function.Bijective ((b ≫ g).val.app (op O)) := by
    rw [show b ≫ g = _ from hg]
    exact bijective_extendFromOpenUnit_app_of_le hO
  have hgO : Function.Bijective (g.val.app (op O)) :=
    (Function.Bijective.of_comp_iff _ (hb O hO)).1 hB
  have he : Function.Bijective (e.hom.val.app (op O)) :=
    Function.bijective_iff_has_inverse.2 ⟨e.inv.val.app (op O),
      fun z => congr(($(e.hom_inv_id)).val.app (op O) z),
      fun z => congr(($(e.inv_hom_id)).val.app (op O) z)⟩
  exact hgO.comp (he.comp (ha O hO))

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- The unit of restriction along an open immersion is bijective on the sections inside the
image. -/
theorem bijective_restrictDModulesAdjunction_unit_app
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) {O : Y.left.Opens}
    (hO : O ≤ j.left.opensRange) :
    Function.Bijective (((restrictDModulesAdjunction j).unit.app M).val.app (op O)) := by
  have hle : O ≤ j.left ''ᵁ (j.left ⁻¹ᵁ O) :=
    (le_inf hO le_rfl).trans (j.left.image_preimage_eq_opensRange_inf O).ge
  have : IsIso (j.left.opensFunctorAdjunction.counit.app O) :=
    ⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ConcreteCategory.bijective_of_isIso
    (M.val.presheaf.map (j.left.opensFunctorAdjunction.counit.app O).op)

omit [IsOpenImmersion j.left] in
/-- The case of D-modules of `exists_bijective_map_extendFromOpen_of_iso`. -/
theorem exists_bijective_dModuleMap_extendFromOpen_of_iso {W : Y.left.Opens}
    {A A' B B' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : A ⟶ A') (b : B ⟶ B')
    (e : A' ≅ B') (ha : ∀ O ≤ W, Function.Bijective (a.val.app (op O)))
    (hb : ∀ O ≤ W, Function.Bijective (b.val.app (op O))) :
    ∃ f : A ⟶ (extendFromOpen W (differentialOperatorSheaf Y)).obj B,
      ∀ O ≤ W, Function.Bijective (f.val.app (op O)) :=
  exists_bijective_map_extendFromOpen_of_iso a b e ha hb

/-- **An isomorphism of restrictions is a map into the extension from the image**, bijective on
the sections inside it. -/
theorem exists_bijective_map_extendFromOpen
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : (restrictDModules j).obj A ≅ (restrictDModules j).obj B) :
    ∃ a : A ⟶ (extendFromOpen j.left.opensRange (differentialOperatorSheaf Y)).obj B,
      ∀ O ≤ j.left.opensRange, Function.Bijective (a.val.app (op O)) :=
  exists_bijective_dModuleMap_extendFromOpen_of_iso ((restrictDModulesAdjunction j).unit.app A)
    ((restrictDModulesAdjunction j).unit.app B) ((pushforwardDModules j).mapIso e)
    (fun _ hO => bijective_restrictDModulesAdjunction_unit_app j A hO)
    fun _ hO => bijective_restrictDModulesAdjunction_unit_app j B hO

end SatakePackage.LanglandsSatake

end
