/-
Degenerate linear functors: the linear Hom functor, functors whose values are zero objects,
and the empty linear category.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.PEmpty

/-!
# Degenerate linear functors

Small facts used to test notions about cocontinuous linear functors.

* `PrTensorLemmas.linear_linearCoyoneda_obj`: the functor `Hom(c, -)` with values in modules
  is linear.
* `PrTensorLemmas.id_moduleCat_unit_ne_zero`: the ground field is not a zero object.
* `PrTensorLemmas.additive_of_isZero_obj`, `PrTensorLemmas.linear_of_isZero_obj`,
  `PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj`: a functor all of whose values are
  zero objects is additive, linear and preserves all colimits.
* `PrTensorLemmas.Void`: the empty category, with objects in `Type (u + 1)` and morphisms in
  `Type u`, as a linear category; every functor out of it is additive, linear and preserves
  all colimits, any two such functors are isomorphic, and it has no initial object.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w v' w'

section LinearCoyoneda

variable (k : Type u) [CommRing k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The functor `Hom(c, -)` with values in `k`-modules is `k`-linear. -/
theorem linear_linearCoyoneda_obj (Y : Cᵒᵖ) : ((linearCoyoneda k C).obj Y).Linear k where
  map_smul {X X'} f r := by
    ext g
    change g ≫ (r • f) = r • (g ≫ f)
    exact Linear.comp_smul _ _ _ g r f

end LinearCoyoneda

/-- The identity of the ground field, as a linear map, is not zero. -/
theorem id_moduleCat_unit_ne_zero (k : Type u) [Field k] : 𝟙 (ModuleCat.of k k) ≠ 0 := fun h => by
  have := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) h
  simp at this

section ZeroValues

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D]

/-- A functor all of whose values are zero objects is additive. -/
theorem additive_of_isZero_obj [Preadditive C] [Preadditive D] (F : C ⥤ D)
    (h : ∀ X : C, IsZero (F.obj X)) : F.Additive where
  map_add {X _ _ _} := (h X).eq_of_src _ _

/-- A functor all of whose values are zero objects is linear. -/
theorem linear_of_isZero_obj (k : Type u) [Semiring k] [Preadditive C] [Linear k C]
    [Preadditive D] [Linear k D] (F : C ⥤ D) (h : ∀ X : C, IsZero (F.obj X)) :
    F.Linear k where
  map_smul {X _} _ _ := (h X).eq_of_src _ _

/-- A functor all of whose values are zero objects preserves all colimits. -/
theorem preservesColimitsOfSize_of_isZero_obj (F : C ⥤ D) (h : ∀ X : C, IsZero (F.obj X)) :
    PreservesColimitsOfSize.{v, u} F where
  preservesColimitsOfShape {_} _ :=
    { preservesColimit := fun {K} =>
        { preserves := fun {c} _ =>
            ⟨{ desc := fun s => (h c.pt).to_ s.pt
               fac := fun _ j => (h (K.obj j)).eq_of_src _ _
               uniq := fun _ _ _ => (h c.pt).eq_of_src _ _ }⟩ } }

end ZeroValues

/-- The empty category with objects in `Type (u + 1)`. -/
inductive Void : Type (u + 1)

namespace Void

instance : Category.{u} Void.{u} where
  Hom x _ := nomatch x
  id x := nomatch x
  comp {x} := nomatch x

instance : Preadditive Void.{u} where
  homGroup x := nomatch x
  add_comp x := nomatch x
  comp_add x := nomatch x

instance (k : Type u) [Semiring k] : Linear k Void.{u} where
  homModule x := nomatch x
  smul_comp x := nomatch x
  comp_smul x := nomatch x

variable {C : Type w} [Category.{v} C]

/-- The functor from the empty category to a category. -/
def elim (C : Type w) [Category.{v} C] : Void.{u} ⥤ C where
  obj x := nomatch x
  map {x} := nomatch x
  map_id x := nomatch x
  map_comp {x} := nomatch x

/-- Any two natural transformations of functors out of the empty category are equal. -/
theorem natTrans_ext {F G : Void.{u} ⥤ C} (α β : F ⟶ G) : α = β := by
  ext x
  exact nomatch x

/-- Any two functors out of the empty category are isomorphic. -/
def natIso (F G : Void.{u} ⥤ C) : F ≅ G :=
  NatIso.ofComponents (fun x => nomatch x) (fun {x} => nomatch x)

/-- Every functor out of the empty category is additive. -/
theorem additive [Preadditive C] (F : Void.{u} ⥤ C) : F.Additive where
  map_add {x} := nomatch x

/-- Every functor out of the empty category is linear. -/
theorem linear (k : Type u) [Semiring k] [Preadditive C] [Linear k C] (F : Void.{u} ⥤ C) :
    F.Linear k where
  map_smul {x} := nomatch x

/-- Every functor out of the empty category preserves all colimits: there is no cocone in
the empty category. -/
theorem preservesColimitsOfSize (F : Void.{u} ⥤ C) : PreservesColimitsOfSize.{v', w'} F where
  preservesColimitsOfShape {_} _ :=
    { preservesColimit := fun {_} => { preserves := fun {c} _ => nomatch c.pt } }

/-- The empty category does not have all small colimits: it has no initial object. -/
theorem not_hasColimitsOfSize : ¬ HasColimitsOfSize.{u, u} Void.{u} := fun _ =>
  nomatch colimit (Functor.empty.{u} Void.{u})

end Void

end PrTensorLemmas
