/-
Module categories that are retracts of the acting category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Module categories that are retracts of the acting category

Let a monoidal category `E` act on a category `M` from the left. The category `E` acts on
itself by its tensor product, and for every object `p` of `M` the functor `x ↦ x ⊙ₗ p` from
`E` to `M` commutes with the actions.

* `TensorCat.LeftModuleRetract E M`: the data exhibiting the identity functor of `M` as a
  retract of the composite of a functor `M ⥤ E` that commutes with the actions and a functor
  `x ↦ x ⊙ₗ p`, by natural transformations compatible with the actions.

Such data exist on the right member `M` of an adjunction between 1-morphisms of the
3-category of finite tensor categories when the unit takes the unit object to a projective
object, and they pass to external products with a regular bimodule category and then to
composites: every object of a composite `I ⊠ M` is then a retract of an object `i ⊠ p`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- The data exhibiting a left module category `M` over a monoidal category `E` as a retract
of `E`, which acts on itself by its tensor product:
* a functor `functor : M ⥤ E` with a left linear structure, isomorphisms
  `functor (x ⊙ₗ m) ≅ x ⊗ functor m`;
* an object `point` of `M`;
* morphisms `incl m : m ⟶ functor m ⊙ₗ point` and `retr m : functor m ⊙ₗ point ⟶ m`, natural
  in `m`, with `incl m ≫ retr m = 𝟙 m`;
* `incl` and `retr` commute with the actions: `incl (x ⊙ₗ m)` and `retr (x ⊙ₗ m)` are
  `x ⊴ₗ incl m` and `x ⊴ₗ retr m`, through the lineator of `functor` and the associator of
  the action. -/
structure LeftModuleRetract (E : Type*) [Category E] [MonoidalCategory E] (M : Type*)
    [Category M] [MonoidalLeftAction E M] where
  /-- The functor from the module category to the acting category. -/
  functor : M ⥤ E
  /-- The functor commutes with the actions of `E`. -/
  [leftLinear : functor.LeftLinear E]
  /-- The object on which the values of the functor act. -/
  point : M
  /-- The inclusion of an object into the action of its value on `point`. -/
  incl (m : M) : m ⟶ functor.obj m ⊙ₗ point
  /-- The retraction of the action of the value of an object on `point` onto the object. -/
  retr (m : M) : functor.obj m ⊙ₗ point ⟶ m
  incl_naturality {m m' : M} (f : m ⟶ m') : f ≫ incl m' = incl m ≫ functor.map f ⊵ₗ point
  retr_naturality {m m' : M} (f : m ⟶ m') : functor.map f ⊵ₗ point ≫ retr m' = retr m ≫ f
  incl_retr (m : M) : incl m ≫ retr m = 𝟙 m
  incl_linear (x : E) (m : M) :
    incl (x ⊙ₗ m) ≫ δₗ functor x m ⊵ₗ point ≫ (αₗ x (functor.obj m) point).hom = x ⊴ₗ incl m
  retr_linear (x : E) (m : M) :
    δₗ functor x m ⊵ₗ point ≫ (αₗ x (functor.obj m) point).hom ≫ x ⊴ₗ retr m = retr (x ⊙ₗ m)

namespace LeftModuleRetract

variable {E : Type*} [Category E] [MonoidalCategory E] {M : Type*} [Category M]
  [MonoidalLeftAction E M]

instance instLeftLinear (R : LeftModuleRetract E M) : R.functor.LeftLinear E :=
  R.leftLinear

end LeftModuleRetract

end TensorCat
