/-
The gl_N foam homology categorifies the invariant of Murakami, Ohtsuki and Yamada.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The Euler characteristic of foam link homology

Every resolution of a diagram has homogeneous dual families, so its state space is free with
graded rank the MOY evaluation; the chains then have the invariant as Euler characteristic.

* `GlFoam.gradedEulerChar_eq_colouredMOYInvariant_proved`.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-- **Foam link homology categorifies the `gl_N` invariant**, proved.

Route: Robert–Wagner: the state spaces of the webs categorify the calculus of Murakami, Ohtsuki and
Yamada, and a chain module is a sum of shifted state spaces of resolutions.  Their relations are
`Brick.hasDualFamilies_merge` (digon), `Brick.hasDualFamilies_slide` (associativity) and
`Brick.hasDualFamilies_switch_window` (square); their lemma that the relations compute every web
is `ColumnWord.BrickMoves.of_hasSweep` with `ColumnWord.BrickMoves.of_isClosedWord`.  For `N = 3`
the relations are Khovanov's Propositions 7 to 9, from which his Corollary 2 has the rank of the
state space of a web.  The Euler characteristic is `DrawnDiagram.finsum_chainRank` and, at zero,
`DrawnDiagram.eulerChar_specialHomology`; the complex is `DrawnDiagram.isComplex`.
Departures: the relations are proved only as transfers of homogeneous dual families
(`HasFoamRelation`), with non-vanishing determinants in place of their idempotents, so no sign or
Schur polynomial is computed; the webs are first moved onto brick webs
(`isTraceInvariant_hasDualFamilies`), where their cycle move becomes a lift by `N`
(`Brick.hasDualFamilies_web_lift`); a basis comes from dual families by
`HasDualFamilies.hasHomogeneousBasis`. -/
theorem gradedEulerChar_eq_colouredMOYInvariant_proved (N : ℕ) (_hN : 2 ≤ N) (D : DrawnDiagram)
    (_hD : ∀ e, D.colour e ≤ N - 1) :
    IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℚ)
        (C := D.Chain N ℚ) (D.differential N ℚ) (D.chainPart N ℚ) ∧
    (∃ p : ℤ → LaurentPolynomial ℤ, (Function.support p).Finite ∧
      (∀ i, D.HasChainRank N ℚ i (p i)) ∧
      ∑ᶠ i : ℤ, LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) * p i =
        D.colouredMOYInvariant N) ∧
    (∀ i j : ℤ, FiniteDimensional ℚ (D.specialHomology N ℚ ℚ i j)) ∧
    {x : ℤ × ℤ | Nontrivial (D.specialHomology N ℚ ℚ x.1 x.2)}.Finite ∧
    ∑ᶠ x : ℤ × ℤ, LaurentPolynomial.C
        (((x.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ (D.specialHomology N ℚ ℚ x.1 x.2) : ℤ)) *
      LaurentPolynomial.T x.2 = D.colouredMOYInvariant N := by
  have hb : ∀ r : D.State, HasHomogeneousBasis N (D.resolution r) := fun r =>
    (D.hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N) r).hasHomogeneousBasis
  have hc := D.isComplex N ℚ
  exact ⟨hc, ⟨D.chainRank N, D.finite_support_chainRank N,
    D.hasChainRank_chainRank N hb, D.finsum_chainRank N⟩,
    D.eulerChar_specialHomology N hb hc⟩

end GlFoam
