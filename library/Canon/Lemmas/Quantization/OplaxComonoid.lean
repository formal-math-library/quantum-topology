/-
Oplax braided functors carry tensor products of comonoids to comonoids compatibly.
-/
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# Comonoids under oplax braided functors

For an oplax monoidal functor `F` between braided categories that commutes with the braidings, the
comparison `F (A ⊗ B) ⟶ F A ⊗ F B` of two comonoids is a morphism of comonoids.  The
comultiplication of a cocommutative comonoid is a morphism of comonoids.

## Main results

* `CategoryTheory.Quantization.map_tensorμ_δ`: an oplax braided functor commutes with the middle
  exchange.
* `CategoryTheory.Quantization.isComonHom_δ`: the comparison is a morphism of comonoids.
* `CategoryTheory.Quantization.isComonHom_comul`: so is a cocommutative comultiplication.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
open scoped ComonObj

namespace CategoryTheory.Quantization

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [BraidedCategory D]

/-- An oplax monoidal functor commutes with the braidings: the image of a braiding followed by the
comparison is the comparison followed by the braiding. -/
def IsBraidedOplax (F : C ⥤ D) [F.OplaxMonoidal] : Prop :=
  ∀ X Y : C, F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom

variable {F : C ⥤ D} [F.OplaxMonoidal]

/-- An oplax braided functor carries the braiding of the first two of three factors, bracketed to
the right, to the braiding. -/
theorem map_braid_δ (hF : IsBraidedOplax F) (B A' B' : C) :
    F.map ((α_ B A' B').inv ≫ (β_ B A').hom ▷ B' ≫ (α_ A' B B').hom) ≫ δ F A' (B ⊗ B') ≫
        F.obj A' ◁ δ F B B' =
      δ F B (A' ⊗ B') ≫ F.obj B ◁ δ F A' B' ≫ (α_ _ _ _).inv ≫
        (β_ (F.obj B) (F.obj A')).hom ▷ F.obj B' ≫ (α_ _ _ _).hom := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← associativity, ← δ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hF,
    MonoidalCategory.comp_whiskerRight_assoc, associativity_inv_assoc]

/-- An oplax braided functor carries the exchange of the two middle factors to the exchange. -/
theorem map_tensorμ_δ (hF : IsBraidedOplax F) (A B A' B' : C) :
    F.map (tensorμ A B A' B') ≫ δ F (A ⊗ A') (B ⊗ B') ≫ (δ F A A' ⊗ₘ δ F B B') =
      δ F (A ⊗ B) (A' ⊗ B') ≫ (δ F A B ⊗ₘ δ F A' B') ≫
        tensorμ (F.obj A) (F.obj B) (F.obj A') (F.obj B') := by
  have h1 : F.map (α_ A A' (B ⊗ B')).inv ≫ δ F (A ⊗ A') (B ⊗ B') ≫ (δ F A A' ⊗ₘ δ F B B') =
      δ F A (A' ⊗ B ⊗ B') ≫ F.obj A ◁ (δ F A' (B ⊗ B') ≫ F.obj A' ◁ δ F B B') ≫
        (α_ _ _ _).inv := by
    rw [MonoidalCategory.tensorHom_def, ← associativity_inv_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
  have h2 : δ F (A ⊗ B) (A' ⊗ B') ≫ (δ F A B ⊗ₘ δ F A' B') ≫ (α_ _ _ _).hom =
      F.map (α_ A B (A' ⊗ B')).hom ≫ δ F A (B ⊗ A' ⊗ B') ≫
        F.obj A ◁ (δ F B (A' ⊗ B') ≫ F.obj B ◁ δ F A' B') := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, associator_naturality_right,
      associativity_assoc, MonoidalCategory.whiskerLeft_comp]
  rw [tensorμ, tensorμ, reassoc_of% h2]
  simp only [Functor.map_comp, Category.assoc]
  rw [h1]
  simp only [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
  have h3 := map_braid_δ hF B A' B'
  simp only [Functor.map_comp, Category.assoc] at h3
  rw [h3]

attribute [local instance] Functor.obj.instComonObj

/-- The comparison of an oplax braided functor at two comonoids is a morphism of comonoids. -/
theorem isComonHom_δ (hF : IsBraidedOplax F) (A B : C) [ComonObj A] [ComonObj B] :
    IsComonHom (δ F A B) := by
  constructor
  · simp only [Comon.tensorObj_counit, Functor.obj.ε_def, ← tensorHom_comp_tensorHom,
      Category.assoc, Functor.map_comp]
    rw [δ_natural_assoc]
    congr 1
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, Functor.OplaxMonoidal.left_unitality_hom_assoc]
  · simp only [Comon.tensorObj_comul, Functor.obj.Δ_def, ← tensorHom_comp_tensorHom,
      Category.assoc, Functor.map_comp]
    rw [δ_natural_assoc, map_tensorμ_δ hF]

/-- The comultiplication of a cocommutative comonoid is a morphism of comonoids. -/
theorem isComonHom_comul (M : C) [ComonObj M] [IsCommComonObj M] : IsComonHom Δ[M] := by
  constructor
  · simp only [Comon.tensorObj_counit]
    rw [tensorHom_def, Category.assoc, ComonObj.counit_comul_assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  · simp only [Comon.tensorObj_comul]
    have key : Δ[M] ≫ M ◁ Δ[M] ≫ M ◁ M ◁ Δ[M] = Δ[M] ≫ (Δ[M] ⊗ₘ Δ[M]) ≫ (α_ _ _ _).hom := by
      rw [tensorHom_def, Category.assoc, associator_naturality_right,
        ComonObj.comul_assoc_assoc]
    have swap : Δ[M] ≫ M ◁ Δ[M] ≫ (α_ M M M).inv ≫ (β_ M M).hom ▷ M ≫ (α_ M M M).hom =
        Δ[M] ≫ M ◁ Δ[M] := by
      rw [ComonObj.comul_assoc_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        IsCommComonObj.comul_comm, ComonObj.comul_assoc]
    have swap' : Δ[M] ≫ (Δ[M] ⊗ₘ Δ[M]) ≫ tensorμ M M M M = Δ[M] ≫ (Δ[M] ⊗ₘ Δ[M]) := by
      simp only [tensorμ]
      rw [← reassoc_of% key]
      have e : ∀ {Z : C} (g : M ⊗ M ⊗ M ⊗ M ⟶ Z),
          Δ[M] ≫ M ◁ Δ[M] ≫ M ◁ M ◁ Δ[M] ≫ g = Δ[M] ≫ M ◁ (Δ[M] ≫ M ◁ Δ[M]) ≫ g := by
        intro Z g; rw [whiskerLeft_comp, Category.assoc]
      rw [e]
      simp only [← whiskerLeft_comp_assoc, Category.assoc]
      rw [swap, whiskerLeft_comp, Category.assoc, reassoc_of% key, Iso.hom_inv_id,
        Category.comp_id]
    rw [swap']

end CategoryTheory.Quantization
