import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreCone

/-!
# Descent along surjective maps

Inverse images under a surjective map detect the bounds of the cohomology, isomorphisms and zero
objects. An object without morphisms to the cone of the unit at `G` is isomorphic to `G` if its
inverse image is isomorphic to that of `G`.

## Main results

* `nonempty_iso_of_inverseImagePlus`.
-/

universe w u

open CategoryTheory TopologicalSpace Topology Pretriangulated TopCat.Sheaf TopCat.Sheaf.Microlocal
open Limits hiding pullback

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {P X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- Inverse images do not raise the lower bound of the cohomology. -/
theorem isGE_inverseImagePlus (f : X ⟶ Y) (F : DPlus R Y) (n : ℤ) [F.IsGE n] :
    ((inverseImagePlus R f).obj F).IsGE n := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  exact fun i hi ↦ (Functor.map_isZero (pullback (ModuleCat.{u} R) f)
    (DerivedCategory.Plus.isZero_homology_of_isGE F n i hi)).of_iso
      (((pullback (ModuleCat.{u} R) f).mapDerivedPlusHomologyIso i).app F)

/-- Inverse images do not lower the upper bound of the cohomology. -/
theorem isLE_inverseImagePlus (f : X ⟶ Y) (F : DPlus R Y) (n : ℤ) [F.IsLE n] :
    ((inverseImagePlus R f).obj F).IsLE n := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  exact fun i hi ↦ (Functor.map_isZero (pullback (ModuleCat.{u} R) f)
    (DerivedCategory.Plus.isZero_homology_of_isLE F n i hi)).of_iso
      (((pullback (ModuleCat.{u} R) f).mapDerivedPlusHomologyIso i).app F)

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] in
/-- A sheaf is zero if its inverse image under a surjective map is. -/
theorem isZero_of_isZero_pullback {f : X ⟶ Y} (hf : Function.Surjective f)
    {F : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (h : IsZero ((pullback (ModuleCat.{u} R) f).obj F)) : IsZero F :=
  isZero_of_isSupportedIn_empty fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact (Functor.map_isZero (moduleStalk R x) h).of_iso ((pullbackStalkIso f x).symm.app F)

theorem isGE_of_inverseImagePlus {f : X ⟶ Y} (hf : Function.Surjective f) {F : DPlus R Y} {n : ℤ}
    (h : ((inverseImagePlus R f).obj F).IsGE n) : F.IsGE n := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  exact fun i hi ↦ isZero_of_isZero_pullback hf
    ((DerivedCategory.Plus.isZero_homology_of_isGE _ n i hi).of_iso
      (((pullback (ModuleCat.{u} R) f).mapDerivedPlusHomologyIso i).symm.app F))

theorem isLE_of_inverseImagePlus {f : X ⟶ Y} (hf : Function.Surjective f) {F : DPlus R Y} {n : ℤ}
    (h : ((inverseImagePlus R f).obj F).IsLE n) : F.IsLE n := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  exact fun i hi ↦ isZero_of_isZero_pullback hf
    ((DerivedCategory.Plus.isZero_homology_of_isLE _ n i hi).of_iso
      (((pullback (ModuleCat.{u} R) f).mapDerivedPlusHomologyIso i).symm.app F))

/-- A morphism is invertible if its inverse image under a surjective map is. -/
theorem isIso_of_isIso_inverseImagePlus_map {f : X ⟶ Y} (hf : Function.Surjective f)
    {F G : DPlus R Y} (φ : F ⟶ G) (h : IsIso ((inverseImagePlus R f).map φ)) : IsIso φ := by
  refine (isIso_iff_pointMap φ).2 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  exact (NatIso.isIso_map_iff (inverseImagePlusCompIso (R := R) (pointMap x) f) φ).1
    (inferInstanceAs (IsIso ((inverseImagePlus R (pointMap x)).map ((inverseImagePlus R f).map φ))))

/-- **Descent.** Let `C` be a cone of the unit of a surjective map `q` at `G`. An object `N` without
morphisms to `C` is isomorphic to `G` as soon as the inverse images under `q` are isomorphic. -/
theorem nonempty_iso_of_inverseImagePlus {q : P ⟶ X} (hq : Function.Surjective q)
    {G N C : DPlus R X} (hC : IsUnitCone q G C) (hN : ∀ φ : N ⟶ C, φ = 0)
    (e : (inverseImagePlus R q).obj N ≅ (inverseImagePlus R q).obj G) : Nonempty (N ≅ G) := by
  obtain ⟨a, b, h⟩ := hC
  let adj := directImageAdjunction R q
  obtain ⟨φ, hφ⟩ : ∃ φ : N ⟶ G, adj.homEquiv _ _ e.hom = φ ≫ adj.unit.app G :=
    Triangle.coyoneda_exact₂ _ h (adj.homEquiv _ _ e.hom) (hN _)
  have h₁ : (inverseImagePlus R q).map φ = e.hom := by
    rw [← (adj.homEquiv _ _).symm_apply_apply e.hom, hφ, adj.homEquiv_counit, Functor.map_comp,
      Category.assoc, adj.left_triangle_components, Category.comp_id]
  have he : IsIso ((inverseImagePlus R q).map φ) := by
    rw [h₁]
    exact e.isIso_hom
  have := isIso_of_isIso_inverseImagePlus_map hq φ he
  exact ⟨asIso φ⟩

end StatementNotions.WebsterWilliamson
