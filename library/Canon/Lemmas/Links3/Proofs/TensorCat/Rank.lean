import Canon.Other.Proofs.Category.Semisimple.Defs
import Canon.TensorCat.Simples

/-!
# The rank of a category: two versions that agree

The isomorphism classes of simple objects of a category `C` that a proof in the library counts
(`Canon.SimpleClass`, `Canon.simpleRank`) are those of the official library
(`TensorCat.SimpleClass`, `TensorCat.rank`), so the two ranks are equal.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace Published3.Links.CategoryRank

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- The bijection between the isomorphism classes of simple objects of a category in the two
versions: it sends the class of a simple object to its class. -/
def simpleClassEquiv : Canon.SimpleClass C ≃ TensorCat.SimpleClass C :=
  Quotient.congr (Equiv.refl _) fun _ _ => Iff.rfl

/-- The bijection between the two versions of the isomorphism classes of simple objects sends the
class of `X` to the class of `X`. -/
@[simp]
theorem simpleClassEquiv_mk {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (X : C) [Simple X] :
    simpleClassEquiv C (Canon.SimpleClass.mk X) = TensorCat.SimpleClass.mk X :=
  rfl

/-- The proof's rank of a category is the official one: both count the isomorphism classes of its
simple objects. -/
theorem simpleRank_eq_rank : Canon.simpleRank C = TensorCat.rank C :=
  Nat.card_congr (simpleClassEquiv C)

end Published3.Links.CategoryRank
