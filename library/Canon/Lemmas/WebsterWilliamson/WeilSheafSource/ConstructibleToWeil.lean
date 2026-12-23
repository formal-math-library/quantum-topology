import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.Descent

/-!
# The constructible Weil sheaf of a constructible sheaf over the finite field

Let `k` be a finite field with algebraic closure `F`. The inverse image over `F` of a constructible
`ℓ`-adic sheaf on a quotient stack over `k` is a constructible Weil sheaf, and this is an
equivalence of categories.

## Main definitions

* `WebsterWilliamson.QuotientStack.constructibleToWeil S F R ℓ`: the inverse image.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] (R : Type) [CommRing R] (ℓ : ℕ)

/-- The constructible Weil sheaf of a constructible `ℓ`-adic sheaf over `k`: its inverse image over
the algebraic closure. -/
def constructibleToWeil : (Weil.IsConstructible (S := S) (F := k) (R := R) ℓ).FullSubcategory ⥤
    (Charts.IsConstructible (S := S) (F := F) (R := R) ℓ).FullSubcategory :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toWeilSheaf S F R) fun K ↦
    isConstructible_toWeilSheaf_iff.2 K.property

instance : (constructibleToWeil S F R ℓ).IsEquivalence := by
  obtain ⟨e, ⟨i⟩⟩ := exists_constructible_equivalence S F R ℓ
  exact Functor.isEquivalence_of_iso (Functor.fullyFaithfulCancelRight (ObjectProperty.ι _) i)

end WebsterWilliamson.QuotientStack
