/-
Equivariant objects for a monoidal functor to autoequivalences.
-/
import Canon.Lemmas.TensorCat.CategoryActionLink
import Canon.TensorCat.EquivariantObject

/-!
# Equivariant objects for a monoidal functor to autoequivalences

For a monoidal functor `T` from the discrete monoidal category of a group to the
autoequivalences of a category (`CategoryTheory.CategoryAction`), the equivariant objects
`T.EquivariantObject` and their morphisms are those of the action
`TensorCat.CategoryGroupAction.ofCategoryAction T`, in the sense of
`TensorCat.EquivariantObject`.
-/

namespace TensorCat

open CategoryTheory

universe w v u

namespace EquivariantObject

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- For a monoidal functor `T` to the autoequivalences of `C`, the equivalence between its
category of equivariant objects and the equivariant objects of the action given by `T`: the
underlying objects, the structure isomorphisms and the underlying morphisms are not changed. -/
def equivalenceOfCategoryAction (T : CategoryAction G C) :
    T.Equivariantization ≌ EquivariantObject (CategoryGroupAction.ofCategoryAction T) where
  functor :=
    { obj := fun X => ⟨X.obj, X.iso, X.iso_mul⟩
      map := fun f => ⟨f.hom, fun g => (f.comm g).symm⟩ }
  inverse :=
    { obj := fun X => ⟨X.obj, X.u, X.comm⟩
      map := fun f => ⟨f.hom, fun g => (f.comm g).symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end EquivariantObject

end TensorCat
