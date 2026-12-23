import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.PointedMorita.Stratification

/-!
# Constructible factorization algebras on Euclidean space

The Morita category of factorization algebras has constructible factorization algebras on several
copies of `ℝⁿ`.  These are the ones on `ℝⁿ` itself, with values in the rows from which a pointed
Morita category is built.

## Main definitions

* `FactorizationHomology.Stratification.IsEuclideanConstructible`: factorization algebras on `ℝⁿ`
  that are constructible for a stratification.
* `HigherCat.PointedPresentation.constructibleAlgebras`: these in a row.
* `HigherCat.PointedPresentation.euclideanAlgebras`: these in the pointed objects of a row.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat FactorizationHomology

/-- A factorization algebra `A` on `ℝⁿ` is *constructible* for the stratification `X`, with flats in
the directions `𝒯`, if the map from its value on an open box `U` to its value on an open box `W`
that contains `U` is an equivalence whenever `U` and `W` meet the same flats of `X`. -/
def FactorizationHomology.Stratification.IsEuclideanConstructible {n m : ℕ} (𝒯 : Set (Set (Fin n)))
    (X : Stratification n m) (C : SymmetricMonoidalInfinityCategory.{u})
    (A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total) : Prop :=
  IsFactorizationAlgebra C A ∧ ∀ (U W : Opens (ULift.{u} (Fin n → ℝ))) (h : U ≤ W), IsOpenBox U →
    IsOpenBox W → X.MeetSameFlats 𝒯 U W → IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)))))

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
  (𝒯 : Set (Set (Fin n))) (X : Stratification n m) (l : (Fin m → SimplexCategory)ᵒᵖ)

/-- Factorization algebras on `ℝⁿ` that are constructible for `X`, with values in the row at
`(0, …, 0)`, read in the row `l`. -/
def constructibleAlgebras : Set (nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.rows.obj l) :=
  {a | ∃ A, X.IsEuclideanConstructible 𝒯 P.values A ∧ A ≫ P.rows.map (toZero l.unop).op = a}

/-- Maps to the pointed objects of the row `l` that are constructible factorization algebras without
the pointings. -/
def euclideanAlgebras : Set (nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj l) :=
  {a | a ≫ P.forget.app l ∈ P.constructibleAlgebras 𝒯 X l}

end HigherCat.PointedPresentation
