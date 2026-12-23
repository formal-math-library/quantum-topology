import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Maps that a functor kills

Formal lemmas on maps whose image under a functor is zero, and on objects with a multiplication and
a left unit.

## Main results

* `SatakeTheory.MainEquivalence.comp_eq_zero_of_map_eq_zero`: a map that a left adjoint kills.
* `SatakeTheory.MainEquivalence.exists_mul_of_adjunction`: the right adjoint of a monoidal functor.
* `SatakeTheory.MainEquivalence.eq_leftUnitor_inv_comp`: maps to an object with a multiplication.
-/

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory.MainEquivalence

section ZeroMaps

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']

/-- Isomorphic functors kill the same maps. -/
theorem map_eq_zero_of_natIso [HasZeroMorphisms D] {F G : C ⥤ D} (i : F ≅ G) {X Y : C} {a : X ⟶ Y}
    (h : F.map a = 0) : G.map a = 0 := by
  rw [← NatIso.naturality_1 i a, h, zero_comp, comp_zero]

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- A functor that factors over one that kills a map kills this map. -/
theorem map_eq_zero_of_iso [HasZeroMorphisms E] [HasZeroMorphisms E'] {t : C ⥤ D} {e₁ : D ⥤ E'}
    {e : C ⥤ E} {g : E ⥤ E'} [t.PreservesZeroMorphisms] [e₁.PreservesZeroMorphisms]
    [e.PreservesZeroMorphisms] (i : t ⋙ e₁ ≅ e ⋙ g) {X Y : C} {a : X ⟶ Y} (h : e.map a = 0) :
    e₁.map (t.map a) = 0 := by
  have h₀ (b : X ⟶ Y) : e₁.map (t.map b) = i.hom.app X ≫ g.map (e.map b) ≫ i.inv.app Y :=
    (NatIso.naturality_2 i b).symm
  rw [h₀, h, ← e.map_zero X Y, ← h₀, t.map_zero, e₁.map_zero]

variable {e : C ⥤ D} {c : D ⥤ C} (adj : e ⊣ c) {X Y : C} {a : X ⟶ Y}

include adj

/-- A map that a left adjoint kills is zero in the values of the right adjoint. -/
theorem comp_eq_zero_of_map_eq_zero (h : e.map a = 0) {Z : D} (z : Y ⟶ c.obj Z) : a ≫ z = 0 := by
  have := adj.isLeftAdjoint
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_naturality_left_symm, h, zero_comp, adj.homEquiv_counit, e.map_zero, zero_comp]

/-- A left adjoint kills a map that the unit of the adjunction kills. -/
theorem map_eq_zero_of_comp_eq_zero (h : a ≫ adj.unit.app Y = 0) : e.map a = 0 := by
  have := adj.isLeftAdjoint
  rw [← Category.comp_id (e.map a), ← adj.left_triangle_components, ← Category.assoc, ← e.map_comp,
    h, e.map_zero, zero_comp]

end ZeroMaps

section Multiplications

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

open Functor.LaxMonoidal

/-- The value at the unit of the right adjoint of a monoidal functor has a multiplication with a
left unit. -/
theorem exists_mul_of_adjunction {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G) :
    ∃ (u : 𝟙_ C ⟶ G.obj (𝟙_ D)) (m : G.obj (𝟙_ D) ⊗ G.obj (𝟙_ D) ⟶ G.obj (𝟙_ D)),
      u ▷ _ ≫ m = (λ_ _).hom := by
  let := adj.rightAdjointLaxMonoidal
  exact ⟨ε G, μ G _ _ ≫ G.map (λ_ _).hom, (left_unitality G (𝟙_ D)).symm⟩

variable {W : C} {u : 𝟙_ C ⟶ W} {m : W ⊗ W ⟶ W} (hm : u ▷ _ ≫ m = (λ_ _).hom)

include hm

/-- A map to an object with a multiplication is its product with the unit. -/
theorem eq_leftUnitor_inv_comp {M : C} (h : M ⟶ W) : h = (λ_ M).inv ≫ u ▷ M ≫ W ◁ h ≫ m := by
  rw [← whisker_exchange_assoc, hm, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Monoidal functors keep multiplications with a left unit. -/
theorem map_whiskerRight_comp (F : C ⥤ D) [F.Monoidal] :
    (ε F ≫ F.map u) ▷ _ ≫ μ F W W ≫ F.map m = (λ_ _).hom := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, hm, left_unitality]

/-- Isomorphisms carry multiplications with a left unit. -/
theorem exists_mul_of_iso {W' : C} (i : W ≅ W') :
    ∃ (u' : 𝟙_ C ⟶ W') (m' : W' ⊗ W' ⟶ W'), u' ▷ _ ≫ m' = (λ_ _).hom :=
  ⟨u ≫ i.hom, (i.inv ⊗ₘ i.inv) ≫ m ≫ i.hom, by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
      hom_inv_whiskerRight_assoc, ← whisker_exchange_assoc, reassoc_of% hm,
      leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]⟩

end Multiplications

end SatakeTheory.MainEquivalence
