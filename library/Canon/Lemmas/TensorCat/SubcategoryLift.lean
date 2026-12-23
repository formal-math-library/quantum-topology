/-
Lifting a tensor functor through a full monoidal subcategory.
-/
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Functors into a full monoidal subcategory

Take a monoidal class `Q` of objects of a monoidal category `C` (Mathlib's
`ObjectProperty.IsMonoidal`: the unit lies in `Q`, and so does the tensor product of two
members) and a functor `G : D ⥤ C` with all values in `Q`. Mathlib factors `G` through the
full subcategory on `Q` as `Q.lift G hG`.

* `TensorCat.SubcategoryLift.monoidal`: the lift of a monoidal functor is monoidal;
* `TensorCat.SubcategoryLift.additive`, `TensorCat.SubcategoryLift.linear`: the lift of an
  additive (linear) functor is additive (linear);
* `TensorCat.SubcategoryLift.isTensorEquivalent`: a fully faithful linear monoidal functor
  `G` whose essential image is `Q` makes `D` tensor equivalent to the full subcategory on
  `Q`.
-/

namespace TensorCat

namespace SubcategoryLift

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty

universe w v₁ v₂ u₁ u₂

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (Q : ObjectProperty C) [Q.IsMonoidal] (G : D ⥤ C) [G.Monoidal] (hG : ∀ X, Q (G.obj X))

/-- The lift of a monoidal functor through a full monoidal subcategory is monoidal, with
the unit and tensor isomorphisms of the functor. -/
@[instance_reducible]
def monoidal : (Q.lift G hG).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Q.isoMk (Functor.Monoidal.εIso G)
      μIso := fun X Y => Q.isoMk (Functor.Monoidal.μIso G X Y)
      μIso_hom_natural_left := fun f X' => by
        ext
        simp
      μIso_hom_natural_right := fun X' f => by
        ext
        simp
      associativity := fun X Y Z => by
        ext
        simp
      left_unitality := fun X => by
        ext
        simp
      right_unitality := fun X => by
        ext
        simp }

end Monoidal

section Additive

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  (Q : ObjectProperty C) (G : D ⥤ C)

/-- The lift of an additive functor through a full subcategory is additive. -/
theorem additive [G.Additive] (hG : ∀ X, Q (G.obj X)) : (Q.lift G hG).Additive where
  map_add := by
    intro X Y f g
    ext
    simp only [lift_map, homMk_hom, Functor.map_add]
    rfl

/-- The lift of a linear functor through a full subcategory is linear. -/
theorem linear {k : Type w} [Field k] [Linear k C] [Linear k D] [G.Additive] [G.Linear k]
    (hG : ∀ X, Q (G.obj X)) :
    haveI := additive Q G hG
    (Q.lift G hG).Linear k :=
  haveI := additive Q G hG
  { map_smul := by
      intro X Y f a
      ext
      simp only [lift_map, homMk_hom, Functor.map_smul]
      rfl }

end Additive

section Equivalence

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (Q : ObjectProperty C) [Q.IsMonoidal] (G : D ⥤ C) [G.Monoidal]

/-- A fully faithful linear monoidal functor `G : D ⥤ C` whose essential image is a
monoidal class `Q` of objects makes `D` tensor equivalent to the full subcategory of `C`
on `Q`. -/
theorem isTensorEquivalent [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
    (hG : ∀ X, Q (G.obj X)) (hQ : ∀ Y, Q Y → ∃ X, Nonempty (G.obj X ≅ Y)) :
    IsTensorEquivalent k D Q.FullSubcategory := by
  let _ := monoidal Q G hG
  have := additive Q G hG
  have := linear (k := k) Q G hG
  have : (Q.lift G hG).EssSurj :=
    ⟨fun Y => by
      obtain ⟨X, ⟨e⟩⟩ := hQ Y.obj Y.property
      exact ⟨X, ⟨Q.isoMk e⟩⟩⟩
  have : (Q.lift G hG).IsEquivalence := { }
  exact ⟨Q.lift G hG, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Equivalence

end SubcategoryLift

end TensorCat
