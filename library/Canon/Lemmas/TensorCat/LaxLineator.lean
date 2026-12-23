/-
Linear structures on a functor from a coherent family of lax lineator isomorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Linear structures from lax lineator isomorphisms

Mathlib's `CategoryTheory.Functor.LeftLinear` asks for two families of morphisms
`μₗ : c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` and `δₗ : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`, inverse to each other, each
with its naturality, associativity and unit laws. When the `μₗ` are the components of
isomorphisms that are natural, associative and unital, their inverses satisfy the laws asked
of `δₗ`, and the functor is left linear (`TensorCat.leftLinearOfLaxLineator`). The same holds
for right actions (`TensorCat.rightLinearOfLaxLineator`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

variable {C : Type*} [Category C] [MonoidalCategory C] {M N : Type*} [Category M]
  [Category N]

/-- A left linear structure on a functor `F` from isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` that
are natural in both variables and compatible with the associators and the unitors of the
two actions. The isomorphisms are the lineators `μₗ`, and their inverses are `δₗ`. -/
@[reducible]
def leftLinearOfLaxLineator [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (e : ∀ (c : C) (m : M), c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m))
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      f ⊵ₗ F.obj m ≫ (e c' m).hom = (e c m).hom ≫ F.map (f ⊵ₗ m))
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      c ⊴ₗ F.map f ≫ (e c m').hom = (e c m).hom ≫ F.map (c ⊴ₗ f))
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
        (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).hom ≫ (e c (c' ⊙ₗ m)).hom)
    (unitality : ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ C) m).hom ≫ F.map (λₗ m).hom) :
    F.LeftLinear C where
  μₗ c m := (e c m).hom
  δₗ c m := (e c m).inv
  μₗ_naturality_left := naturality_left
  μₗ_naturality_right := naturality_right
  μₗ_associativity := associativity
  μₗ_unitality := unitality
  δₗ_naturality_left f m := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δₗ_naturality_right c _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δₗ_associativity c c' m := by
    rw [Iso.inv_comp_eq, reassoc_of% associativity c c' m, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv m := by
    rw [Iso.eq_comp_inv, Iso.inv_comp_eq, unitality m, Category.assoc, ← F.map_comp,
      Iso.hom_inv_id, F.map_id, Category.comp_id]
  μₗ_comp_δₗ c m := (e c m).hom_inv_id
  δₗ_comp_μₗ c m := (e c m).inv_hom_id

/-- A right linear structure on a functor `F` from isomorphisms `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` that
are natural in both variables and compatible with the associators and the unitors of the
two actions. The isomorphisms are the lineators `μᵣ`, and their inverses are `δᵣ`. -/
@[reducible]
def rightLinearOfLaxLineator [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    (e : ∀ (m : M) (c : C), F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c))
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.obj m ⊴ᵣ f ≫ (e m c').hom = (e m c).hom ≫ F.map (m ⊴ᵣ f))
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map f ⊵ᵣ c ≫ (e m' c).hom = (e m c).hom ≫ F.map (f ⊵ᵣ c))
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
        (αᵣ (F.obj m) c c').hom ≫ (e m c).hom ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').hom)
    (unitality : ∀ m : M, (ρᵣ (F.obj m)).hom = (e m (𝟙_ C)).hom ≫ F.map (ρᵣ m).hom) :
    F.RightLinear C where
  μᵣ m c := (e m c).hom
  δᵣ m c := (e m c).inv
  μᵣ_naturality_right := naturality_right
  μᵣ_naturality_left := naturality_left
  μᵣ_associativity := associativity
  μᵣ_unitality := unitality
  δᵣ_naturality_right m _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δᵣ_naturality_left f c := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δᵣ_associativity m c c' := by
    rw [Iso.inv_comp_eq, reassoc_of% associativity m c c', Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  δᵣ_unitality_inv m := by
    rw [Iso.eq_comp_inv, Iso.inv_comp_eq, unitality m, Category.assoc, ← F.map_comp,
      Iso.hom_inv_id, F.map_id, Category.comp_id]
  μᵣ_comp_δᵣ m c := (e m c).hom_inv_id
  δᵣ_comp_μᵣ m c := (e m c).inv_hom_id

end TensorCat
