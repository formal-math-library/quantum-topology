import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The projection formula for the right adjoint of a monoidal functor

Let `R` be right adjoint to a monoidal functor `F : D ⥤ P`.  Then `R` is lax monoidal, and there is
a natural morphism `X ⊗ R Z ⟶ R (F X ⊗ Z)`.

## Main results

* `isIso_projection`: the morphism is an isomorphism if `X` has a dual.
* `laxBraided`: if `F` is braided, then `R` respects the braidings.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace Published3.Links.ProjectionFormula

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] {F : D ⥤ P} {R : P ⥤ D} (adj : F ⊣ R)
  [R.LaxMonoidal]

section Monoidal

variable [F.Monoidal] [adj.IsMonoidal]

/-- The projection morphism `X ⊗ R Z ⟶ R (F X ⊗ Z)`. -/
def projection (X : D) (Z : P) : X ⊗ R.obj Z ⟶ R.obj (F.obj X ⊗ Z) :=
  adj.unit.app X ▷ R.obj Z ≫ μ R (F.obj X) Z

/-- The morphism that corresponds to the projection morphism under the adjunction. -/
theorem map_projection_counit (X : D) (Z : P) :
    F.map (projection adj X Z) ≫ adj.counit.app (F.obj X ⊗ Z) =
      δ F X (R.obj Z) ≫ F.obj X ◁ adj.counit.app Z := by
  have h := δ_natural_left F (adj.unit.app X) (R.obj Z)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  rw [projection, F.map_comp, Category.assoc, adj.map_μ_comp_counit_app_tensor, ← reassoc_of% h,
    tensorHom_def, ← comp_whiskerRight_assoc, adj.left_triangle_components, id_whiskerRight,
    Category.id_comp]
  rfl

/-- **The projection formula** `X ⊗ R Z ≅ R (F X ⊗ Z)` for an object `X` with a dual. -/
theorem isIso_projection (X X' : D) [ExactPairing X X'] (Z : P) : IsIso (projection adj X Z) := by
  let := Functor.Monoidal.mapExactPairing F X X'
  refine isIso_of_yoneda_map_bijective _ fun W => ?_
  let e := (tensorLeftHomEquiv W X X' (R.obj Z)).symm.trans ((adj.homEquiv _ _).symm.trans
    (((Functor.Monoidal.μIso F X' W).symm.homCongr (Iso.refl Z)).trans
      ((tensorLeftHomEquiv (F.obj W) (F.obj X) (F.obj X') Z).trans (adj.homEquiv _ _))))
  suffices (fun g => g ≫ projection adj X Z) = e from this ▸ e.bijective
  ext g
  obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv W X X' (R.obj Z)).surjective g
  apply (adj.homEquiv _ _).symm.injective
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rw [F.map_comp, Category.assoc, map_projection_counit]
  have hη : η_ (F.obj X) (F.obj X') = ε F ≫ F.map (η_ X X') ≫ δ F X X' := rfl
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, hη, Functor.map_comp,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Functor.Monoidal.μIso_hom, Category.comp_id]

end Monoidal

/-- The right adjoint of a braided functor respects the braidings. -/
@[reducible]
def laxBraided [BraidedCategory D] [BraidedCategory P] [F.Braided] [adj.IsMonoidal] :
    R.LaxBraided where
  braided X Y := by
    apply (adj.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      adj.map_μ_comp_counit_app_tensor, adj.counit_naturality, Functor.map_braiding]
    rw [adj.map_μ_comp_counit_app_tensor_assoc, Functor.Monoidal.μ_δ_assoc,
      BraidedCategory.braiding_naturality]

end Published3.Links.ProjectionFormula
