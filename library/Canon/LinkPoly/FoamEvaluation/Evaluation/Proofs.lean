/-
Symmetric polynomiality of the evaluation of closed foams: proof.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation.Statements
import Canon.Lemmas.LinkPoly.FoamEvaluation.Assembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeSign

/-!
# Proof that the evaluation of a closed foam is a symmetric polynomial

The evaluation is fixed by the exchanges of neighbouring variables, so by all permutations.  Its
colourings fall into classes under Kempe moves of the first two pigments, and on each class the
pole along the diagonal of the first two variables cancels; symmetry moves this to every diagonal,
and a rational function with a denominator made of differences of variables that is regular along
all of them is a polynomial.
-/

namespace GlFoam

/-- **Robert–Wagner, Proposition 2.18**, proved.

Route: the transposition lemma, that exchanging neighbouring pigments exchanges the variables in
the value of a colouring, is `GlFoam.DecoratedFoam.colourValue_permute_swap`, with the identities
for Euler characteristics and circles it needs in `GlFoam.Colouring.eulerChar_bichrome` and
`GlFoam.Colouring.circles_eq_cycles_emod_two`; its corollary, symmetry, is
`GlFoam.DecoratedFoam.permuteVars_evaluation`.  The parity of positive circles with a third
pigment under a Kempe move is `GlFoam.Colouring.even_positiveCircleCount_kempe_other`, and the
sign of a move is `GlFoam.Colouring.even_sign_kempe`.  The locality of the Euler characteristic
under a move is `GlFoam.eulerChar_symmDiff` with
`GlFoam.Colouring.half_eulerChar_kempe`, and the cancellation on a class is
`GlFoam.DecoratedFoam.evaluation_mem_regularAlong`.  The passage from one diagonal to a polynomial
is `LinkPoly.FoamEvaluation.exists_isSymmetric_algebraMap_eq`.  Departures: foams are triangulated
and need not lie in space, the local behaviour of circles coming from the compatibility of the
cyclic orders (`GlFoam.Foam.exists_sector`); a Kempe move is taken on any union of components,
so the sign rule needs no induction over components;
decorations need not be homogeneous. -/
theorem exists_isSymmetric_algebraMap_eq_evaluation_proved {α : Type} [DecidableEq α] (N : ℕ)
    (F : DecoratedFoam α) (hF : F.toFoam.IsClosed) :
    ∃ p : MvPolynomial (Fin N) ℤ, p.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        F.evaluation N :=
  F.exists_isSymmetric_of_kempeSign hF N fun _ _ hab hside _ _ hA =>
    Colouring.even_sign_kempe hF hab hside hA

end GlFoam
