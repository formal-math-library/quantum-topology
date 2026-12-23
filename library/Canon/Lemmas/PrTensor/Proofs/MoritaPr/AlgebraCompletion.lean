import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Existence

/-!
# The Morita category of algebras in `Pr` in a given dimension

The number of directions of the Morita category of algebras with `n` compatible multiplications in
the 2-category `Pr` of locally presentable linear categories is `n + 2`.  For a number given in
another form, the category is again a completion of the uple Segal spaces of algebras.

## Main results

* `PrTensor.exists_isAlgRows_of_eq`: the completion, for any form of the number of directions.
-/

universe u

open CategoryTheory HigherCat

namespace PrTensor

variable {k : Type u} [Field k] {n N : ℕ}

/-- The Morita category of algebras in `Pr` is a completion of the uple Segal spaces of algebras,
for any form of the number of directions. -/
theorem exists_isAlgRows_of_eq (hn : 1 ≤ n) (h : N = n + 1 + 1)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} N} (hB : IsMoritaRows (prRows k) n (h ▸ B)) :
    IsSymmetricMonoidalComplete B ∧
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} N) (j : Y ⋙ underlyingSegal N ⟶ B),
        IsAlgRows (prRows k) n (h ▸ Y) ∧ (∀ m M, SSet.KanComplex ((Y.obj m).obj M)) ∧
          (∀ m, IsNUpleSegal (Y.obj m)) ∧ ∀ m, IsCompletion (j.app m) := by
  subst h
  exact exists_isAlgRows_of_isMoritaRows hn hB

end PrTensor
