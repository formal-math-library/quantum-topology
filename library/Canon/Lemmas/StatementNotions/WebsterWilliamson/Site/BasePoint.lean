import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Atlas

/-!
# The quotient stack of a point

The spectrum of a field is a quotient stack, for the trivial group.

## Main definitions

* `WebsterWilliamson.QuotientStack.basePoint`: the quotient stack.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable (k : Type) [Field k]

/-- The quotient stack of a point by the trivial group. -/
def basePoint : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of PUnit)) ((Functor.const _).obj PUnit)
    (fun _ ↦ inferInstanceAs (MulAction PUnit PUnit)) fun _ _ _ ↦ rfl

/-- The point of the quotient stack `basePoint`. -/
def basePoint.point : (basePoint k).Points k := PUnit.unit

theorem isAtlas_basePoint : IsAtlas (basePoint.point k) :=
  .of_existsUnique (fun B _ _ _ ↦ ⟨Algebra.ofId k B, rfl, fun _ _ ↦ Subsingleton.elim _ _⟩)
    fun _ _ _ _ _ _ ↦ ⟨PUnit.unit, rfl⟩

end WebsterWilliamson.QuotientStack
