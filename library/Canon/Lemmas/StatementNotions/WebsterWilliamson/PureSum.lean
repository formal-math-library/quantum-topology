import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack
import Canon.StatementNotions.WebsterWilliamson.OpenCell

/-!
# Pure complexes on a closed braid over the `ℓ`-adic integers

## Main definitions

* `WebsterWilliamson.constantOn`: the shifted constant sheaf on a closed stratum.
* `WebsterWilliamson.Charts.IsPureSum`: the finite sums of these, twisted to one weight.
* `WebsterWilliamson.HasPurity`: the sections of the constant sheaves on the closed strata with
  support in a further divisor.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (F ℓ) in
/-- The constant sheaf on the closed stratum where the matrices of the crossings in `S` are upper
triangular, twisted by `-b` and shifted by the codimension of the stratum from the number of the
crossings. -/
def constantOn (S : Finset (Fin w.length)) (b : ℤ) : WeilComplex (braidStack w k) F ℓ :=
  ((DerivedCategory.Plus.singleFunctor _ 0).obj
    (constantSheaf F ℓ (braidStack.letter w k '' S) (-b)))⟦(w.length - S.card : ℤ)⟧

/-- The complex is isomorphic to a finite direct sum of the shifted constant sheaves on the closed
strata, twisted to the weight `v`. -/
def Charts.IsPureSum (v : ℤ) (E : WeilComplex (braidStack w k) F ℓ) : Prop :=
  ∃ (r : ℕ) (S : Fin r → Finset (Fin w.length)) (b : Fin r → ℤ),
    (∀ i, 2 * b i - (S i).card = v) ∧ Nonempty (E ≅ ⨁ fun i ↦ constantOn F ℓ (S i) (b i))

variable (w k F ℓ) in
/-- Purity for the divisors of the letters of a braid word: the sections of a constant sheaf on a
closed stratum with support in a further divisor are the constant sheaf on the intersection, twisted
by `-1` and shifted by `-2`. -/
def HasPurity : Prop :=
  ∀ a (Z : Finset (Fin w.length)) (b : ℤ), a ∉ Z → Nonempty
    ((kernel
        (restrictionAdjunction F ℤ_[ℓ]
          (braidStack.letter w k a).openPart).unit).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (constantSheaf F ℓ (braidStack.letter w k '' Z) b)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (constantSheaf F ℓ (braidStack.letter w k '' (insert a Z : Finset _)) (b - 1)))⟦(-2 : ℤ)⟧)

end WebsterWilliamson
