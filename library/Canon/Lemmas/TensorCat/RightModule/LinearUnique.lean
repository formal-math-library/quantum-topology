import Canon.TensorCat.RightModule

/-!
# The linear structure on the category of right modules

The source of a faithful functor to a linear category has at most one additive structure and at most
one linear structure that the functor respects. For the functor that sends a right module over an
algebra to its underlying object, these are `TensorCat.RightMod.preadditive` and
`TensorCat.RightMod.linear`.

## Main results

* `CategoryTheory.Preadditive.eq_of_faithful`, `CategoryTheory.Linear.eq_of_faithful`: uniqueness of
  the additive and of the linear structure that a faithful functor respects.
* `TensorCat.RightMod.eq_preadditive_iff`, `TensorCat.RightMod.eq_linear_iff`: the additive and the
  linear structure of the category of right modules are the only ones that the forgetful functor
  respects.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- A category has at most one additive structure for which a given faithful functor is additive. -/
theorem Preadditive.eq_of_faithful (F : C ⥤ D) [F.Faithful] {P Q : Preadditive C}
    (hP : @Functor.Additive C D _ _ P _ F) (hQ : @Functor.Additive C D _ _ Q _ F) : P = Q := by
  have key (X Y : C) : P.homGroup X Y = Q.homGroup X Y :=
    AddCommGroup.ext <| funext fun f => funext fun g => F.map_injective <|
      (hP.map_add (f := f) (g := g)).trans (hQ.map_add (f := f) (g := g)).symm
  cases P with
  | mk hg _ _ =>
    obtain rfl : hg = Q.homGroup := funext fun X => funext fun Y => key X Y
    rfl

/-- A preadditive category has at most one linear structure for which a given faithful functor is
linear. -/
theorem Linear.eq_of_faithful [Preadditive C] {k : Type w} [Semiring k] [Linear k D] (F : C ⥤ D)
    [F.Faithful] {L M : Linear k C} (hL : @Functor.Linear k _ C D _ _ _ _ L _ F)
    (hM : @Functor.Linear k _ C D _ _ _ _ M _ F) : L = M := by
  have key (X Y : C) : L.homModule X Y = M.homModule X Y :=
    Module.ext' _ _ fun r f => F.map_injective <| (hL.map_smul f r).trans (hM.map_smul f r).symm
  cases L with
  | mk hm _ _ =>
    obtain rfl : hm = M.homModule := funext fun X => funext fun Y => key X Y
    rfl

end CategoryTheory

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {A : C} [MonObj A]

/-- The additive structure of the category of right modules over an algebra is the only one for
which the functor to the underlying objects is additive. -/
theorem eq_preadditive_iff (P : Preadditive (RightMod A)) :
    P = preadditive ↔ @Functor.Additive (RightMod A) C _ _ P _ (forget A) :=
  ⟨fun h => h ▸ forget_additive, fun h => Preadditive.eq_of_faithful (forget A) h forget_additive⟩

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The linear structure of the category of right modules over an algebra is the only one for which
the functor to the underlying objects is linear. -/
theorem eq_linear_iff (L : Linear k (RightMod A)) :
    L = linear k ↔ @Functor.Linear k _ (RightMod A) C _ _ _ _ L _ (forget A) :=
  ⟨fun h => h ▸ forget_linear k, fun h => Linear.eq_of_faithful (forget A) h (forget_linear k)⟩

end TensorCat.RightMod
