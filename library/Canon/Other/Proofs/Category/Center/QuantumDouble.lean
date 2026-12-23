import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Category.ReverseBraided

/-!
# From a braided category and its reverse to the Drinfeld centre

A braided category `C` has two functors into its centre, one by the braiding and one by the
inverse braiding; their product is a monoidal functor `C × C ⥤ DrinfeldCenter C`, whose second factor stands for
`C` with the reverse braiding.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace DrinfeldCenter

/-- The reverse of a braided category inside the centre, each object taking its braiding in the
reverse category, the inverse of that of `C`, as half-braiding: the centre of the reverse category
is that of `C`, as the two have one monoidal structure. -/
noncomputable def ofBraidedInv : C ⥤ DrinfeldCenter C :=
  @Center.ofBraided C _ _ (reverseBraidedCategory C)

noncomputable instance : (ofBraidedInv C).Monoidal :=
  inferInstanceAs (@Center.ofBraided C _ _ (reverseBraidedCategory C)).Monoidal

@[simp]
theorem ofBraidedInv_obj_fst (Y : C) : ((ofBraidedInv C).obj Y).1 = Y :=
  rfl

@[simp]
theorem ofBraidedInv_obj_β (Y U : C) : ((ofBraidedInv C).obj Y).2.β U = (β_ U Y).symm :=
  rfl

@[simp]
theorem ofBraidedInv_map_f {Y Z : C} (f : Y ⟶ Z) : ((ofBraidedInv C).map f).f = f :=
  rfl

/-- The canonical monoidal functor on pairs of an object of `C` and one of its reverse: a pair
`(X, Y)` goes to the tensor product in the centre of `X` with its braiding and `Y` with the reverse
braiding, that is to `X ⊗ Y` crossed past `U` first by `c(U, Y)⁻¹`, then by `c(X, U)`. Its
structure morphisms are isomorphisms.


-/
noncomputable def quantumDoubleFunctor :
    LaxMonoidalFunctor (C × C) (DrinfeldCenter C) :=
  LaxMonoidalFunctor.of ((ofBraided C).prod (ofBraidedInv C) ⋙ tensor (DrinfeldCenter C))

noncomputable instance : (quantumDoubleFunctor C).toFunctor.Monoidal :=
  inferInstanceAs ((ofBraided C).prod (ofBraidedInv C) ⋙ tensor (DrinfeldCenter C)).Monoidal

end DrinfeldCenter

end Canon
