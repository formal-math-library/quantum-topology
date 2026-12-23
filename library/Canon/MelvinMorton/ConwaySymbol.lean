import Canon.Knot.ConwayPolynomial
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.Space
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol

/-!
# The weight system `S_A` of the Alexander–Conway power series

The Conway coefficient `c_n` of a knot, the coefficient of `z ^ n` of its Conway polynomial `C`,
is a Vassiliev invariant of order at most `n`, and its symbol is a linear functional on the space
of unframed chord diagrams with `n` chords. The symbols of all the `c_n` together are the symbol
of `C`, which is also the symbol of the Alexander–Conway power series `A`: the weight system
`S_A`, a linear functional on the space of unframed chord diagrams of all orders.

## Main definitions

* `MelvinMorton.conwaySymbol`: the weight system `S_A = symb(A) = symb(C)`.

The functional exists and is unique by
`MelvinMorton.existsUnique_forall_isSymbolAt_conwayCoefficient`, on which the definition rests.
That it is the symbol of the power series `A`, what it is on the chord diagrams with few chords,
and that `MelvinMorton.alexanderConwaySymbol`, the same weight system on closed diagrams, has the
same values on chord diagrams, is proved in the tests.
-/

open scoped Manifold

namespace MelvinMorton

attribute [local instance 10000] AddCommGroup.toAddCommMonoid in
/-- The weight system `S_A = symb(C)`, the sum over `n` of the symbols of the Conway coefficients
`c_n` of knots in `ℝ³`: the linear functional on the space of unframed chord diagrams on a circle
over `ℚ` (chord diagrams of all orders modulo the four-term relations and the framing
independence relations) whose value on the class of a chord diagram `D` with `n` chords is the
value at `D` of the symbol of `c_n`, that is, the value on every singular knot with chord diagram
`D` of the extension of the knot invariant `c_n` by the Vassiliev skein relation
(`Vassiliev.IsSymbolAt`). So on the part of degree `n` of the space it is the symbol of `c_n`,
taken as an invariant of order `n`. There is exactly one linear functional with these values,
by the theorem `MelvinMorton.existsUnique_forall_isSymbolAt_conwayCoefficient`, and `S_A` is
that functional.

See more: cdm-vassiliev-book p.410
See more: cdm-vassiliev-book p.410
Convention: a functional on the direct sum over all `n` of the spaces of unframed chord diagrams with `n` chords, with rational values. -/
noncomputable def conwaySymbol : ChordDiagram.ReducedSpace ℚ 1 →ₗ[ℚ] ℚ :=
  Exists.choose (ExistsUnique.exists
    (show ∃! S : ChordDiagram.ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : ChordDiagram.OnCircles 1,
      Vassiliev.IsSymbolAt
        (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
        D (S (ChordDiagram.ReducedSpace.of ℚ D))
      from existsUnique_forall_isSymbolAt_conwayCoefficient))

end MelvinMorton
