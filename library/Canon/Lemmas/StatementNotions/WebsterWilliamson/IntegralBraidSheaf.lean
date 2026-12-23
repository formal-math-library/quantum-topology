import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack
import Canon.StatementNotions.WebsterWilliamson.OpenCell

/-!
# The complex of a closed braid over the `ℓ`-adic integers

## Main definitions

* `WebsterWilliamson.integralBraidSheaf`: the sheaf of a closed braid over the `ℓ`-adic integers,
  without the half twist.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The sheaf of the closure of a braid word over the `ℓ`-adic integers, without the half twist. The
constant sheaf is extended from the open cells of the crossings, by zero for the inverse generators
and by the derived direct image for the generators, and shifted by the number of the crossings. -/
def integralBraidSheaf : WeilComplex (braidStack w k) F ℓ :=
  (((List.finRange w.length).filter (fun a ↦ (w.get a).2) ++
      (List.finRange w.length).filter (fun a ↦ !(w.get a).2)).foldr
    (fun a ↦ (extension F ℤ_[ℓ] (braidStack.letter w k a).openPart (w.get a).2).obj)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ 0)))⟦(w.length : ℤ)⟧

end WebsterWilliamson
