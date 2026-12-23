import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.GridDiscs
import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence

/-!
# From little discs to iterated algebras

An algebra over little discs restricts along grids of discs to the iterated algebra given by the
operad `(Δ^op)^n`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- The canonical isomorphism `⟨1⟩ ∧ X ⟶ X`. -/
def SegalGamma.oneSmash (X : SegalGamma) : SegalGamma.smash.obj (SegalGamma.mk 1, X) ⟶ X :=
  ⟨fun i ↦ some (Fin.cast (Nat.one_mul _) i)⟩

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- An algebra `A` over little `n`-discs restricts to the iterated algebra `B` when, over grids
of discs, `A` pulled back along their inclusion into little discs is equivalent to `B` pulled back
along their projection to `(Δ^op)^n`.


-/
def RestrictsTo (A : DiscAlgebra n S)
    (B : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) : Prop :=
  (A.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).IsEquivalentTo fun {m} c ↦
    (S.diagram.map (SegalGamma.oneSmash _)).app m
      (B.1.app (m := m) (c ⋙ GridDiscs.toBase n))

end DiscAlgebra

end Canon
