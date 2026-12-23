/-
Images of bosons and of their algebras under monoidal functors.
-/
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra

/-!
# The algebra of a boson and monoidal functors

Let `A` be an algebra that is the sum `𝟙 ⊕ X` of its unit and of an object `X` whose square is the
unit along `ε : X ⊗ X ≅ 𝟙`.

* `Published5.mapSquare F ε`, `Published5.isBosonSum_map`: an additive monoidal functor `F` makes of
  it such an algebra for the object `F X` and the isomorphism `F X ⊗ F X ≅ 𝟙` that `ε` induces.
* `Published5.braiding_obj_eq_id`: if the braiding of `X` with itself is the identity, so is that of
  its image under a braided functor.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonObj Limits TensorCat
open scoped CategoryTheory.Obj

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- The isomorphism `F X ⊗ F X ≅ 𝟙` that a monoidal functor `F` makes of an isomorphism
`X ⊗ X ≅ 𝟙`. -/
noncomputable def mapSquare (F : C ⥤ D) [F.Monoidal] {X : C} (ε : X ⊗ X ≅ 𝟙_ C) :
    F.obj X ⊗ F.obj X ≅ 𝟙_ D :=
  Functor.Monoidal.μIso F X X ≪≫ F.mapIso ε ≪≫ (Functor.Monoidal.εIso F).symm

/-- A braided functor keeps the property that the braiding of an object with itself is the
identity. -/
theorem braiding_obj_eq_id [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {X : C}
    (h : (β_ X X).hom = 𝟙 (X ⊗ X)) : (β_ (F.obj X) (F.obj X)).hom = 𝟙 (F.obj X ⊗ F.obj X) := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← Functor.LaxBraided.braided (F := F), h,
    F.map_id, Category.comp_id, Category.id_comp]

variable [Preadditive C]

/-- An additive monoidal functor maps the sum of the unit and a boson to the sum of the unit and the
image of the boson. -/
theorem isBosonSum_map [Preadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive] {A : C} [MonObj A]
    {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C} (h : IsBosonSum A r p q ε) :
    IsBosonSum (F.obj A) (F.map r) (F.map p ≫ Functor.OplaxMonoidal.η F) (F.map q)
      (mapSquare F ε) where
  one_comp_p := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp_assoc, h.one_comp_p]
    simp
  r_comp_q := by rw [← F.map_comp, h.r_comp_q, F.map_id]
  one_comp_q := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp, h.one_comp_q]
    simp
  r_comp_p := by
    rw [← F.map_comp_assoc, h.r_comp_p]
    simp
  total := by
    rw [Functor.obj.η_def, Category.assoc, Functor.Monoidal.η_ε_assoc, ← F.map_comp, ← F.map_comp,
      ← F.map_add, h.total, F.map_id]
  mul := by
    rw [Functor.obj.μ_def, Functor.obj.η_def, Functor.LaxMonoidal.μ_natural_assoc F r r,
      ← F.map_comp, h.mul]
    simp [mapSquare]

end Published5
