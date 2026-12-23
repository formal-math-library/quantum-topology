/-
Symmetric polynomiality of the evaluation of closed foams: statement.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation

/-!
# The evaluation of a closed foam is a symmetric polynomial
-/

namespace GlFoam

/-- **Robert–Wagner, Proposition 2.18.**  For every closed decorated foam the evaluation in `N`
variables, a priori a rational function, is a symmetric polynomial with integer coefficients.

It is stated for every triangulated foam with compatible cyclic orders, whether it lies in space
or not, so for the orders of either hand, one being the reverse of the other.

Catalogue: qt-thm-w-symmetric-polynomiality-of-the-robertwagner-eval

First proved or stated (we believe): Robert, Wagner (2020), A closed formula for the evaluation of foams.
See more: robert-wagner-closed-formula-evaluation p.26 -/
theorem exists_isSymmetric_algebraMap_eq_evaluation {α : Type} [DecidableEq α] (N : ℕ)
    (F : DecoratedFoam α) (hF : F.toFoam.IsClosed) :
    ∃ p : MvPolynomial (Fin N) ℤ, p.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        F.evaluation N :=
  sorry

end GlFoam
