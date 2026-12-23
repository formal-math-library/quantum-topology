/-
Generators of module categories from which every object splits off naturally.
-/
import Canon.TensorCat.ModuleCategory

/-!
# Natural retractions onto free objects

A *retraction generator* of a category `M` with an action of `C` is an object `p`, a linear
functor `coord : M ⥤ C` commuting with the action, and maps `m ⟶ coord m ⊙ₗ p ⟶ m`, natural in
`m` and compatible with the action, that compose to the identity. So every object is a retract of
a free one by morphisms of module functors.

* `TensorCat.RetractGenerator k C M`: these data.
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- An object `p` of a category with an action of `C` and a natural retraction, compatible with
the action, of every object `m` into `coord m ⊙ₗ p`. -/
structure RetractGenerator (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] where
  /-- The generating object. -/
  p : M
  /-- The coordinates of an object. -/
  coord : M ⥤ C
  coord_additive : coord.Additive
  coord_linear : coord.Linear k
  /-- The coordinates commute with the action. -/
  coordIso (c : C) (m : M) : c ⊗ coord.obj m ≅ coord.obj (c ⊙ₗ m)
  /-- The inclusion of an object into a free one. -/
  incl (m : M) : m ⟶ coord.obj m ⊙ₗ p
  /-- The projection of a free object onto an object. -/
  proj (m : M) : coord.obj m ⊙ₗ p ⟶ m
  incl_proj (m : M) : incl m ≫ proj m = 𝟙 m
  incl_naturality {m n : M} (f : m ⟶ n) : f ≫ incl n = incl m ≫ coord.map f ⊵ₗ p
  proj_naturality {m n : M} (f : m ⟶ n) : coord.map f ⊵ₗ p ≫ proj n = proj m ≫ f
  incl_action (c : C) (m : M) :
    c ⊴ₗ incl m ≫ (αₗ c (coord.obj m) p).inv ≫ (coordIso c m).hom ⊵ₗ p = incl (c ⊙ₗ m)
  proj_action (c : C) (m : M) :
    (αₗ c (coord.obj m) p).inv ≫ (coordIso c m).hom ⊵ₗ p ≫ proj (c ⊙ₗ m) = c ⊴ₗ proj m

end TensorCat
