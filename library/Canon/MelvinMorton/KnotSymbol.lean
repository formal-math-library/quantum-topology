import Canon.MelvinMorton.Knot
import Canon.Vassiliev.Symbol

/-!
# The symbol `S_MM` of the Melvin–Morton series on chord diagrams

The Melvin–Morton series `MM(K) = ∑ₙ b_{n,n}(K) hⁿ` of a knot is a power series invariant whose
coefficient of `hⁿ` is a Vassiliev invariant of order at most `n`. The symbol of such a series is
the sum of the symbols of its coefficients, the coefficient of `hⁿ` being taken as an invariant
of order `n`: a function on the chord diagrams of all orders.

## Main definitions

* `MelvinMorton.symbol D`: the value of `S_MM = symb(MM)` on the chord diagram `D`.

That the value exists for every chord diagram, and what it is on the chord diagrams with at most
two chords, is proved in the tests; they also show that `MelvinMorton.highestOrderSymbol`, the
same weight system as a linear functional on closed diagrams, has the value
`MelvinMorton.symbol D` on the closed diagram of `D`.
-/

open scoped Manifold

namespace MelvinMorton

open Classical in
/-- The symbol `S_MM = symb(MM)` of the Melvin–Morton series, as a function on the chord diagrams
of all orders on one circle. On a chord diagram `D` with `n` chords it is the value at `D` of the
symbol of the coefficient `b_{n,n}` of `hⁿ` in the Melvin–Morton series `MelvinMorton.series`:
the number `r` such that the extension of the knot invariant `b_{n,n}` to singular knots by the
Vassiliev skein relation is `r` on every singular knot in `ℝ³` with chord diagram `D`
(`Vassiliev.IsSymbolAt`). So on the chord diagrams with `n` chords `S_MM` is the symbol of
`b_{n,n}`, taken as an invariant of order `n`, and `S_MM` is the sum of these symbols over
all `n`.

See more: cdm-vassiliev-book p.410
See more: cdm-vassiliev-book p.81
See more: cdm-vassiliev-book p.80
See more: cdm-vassiliev-book p.410
See more: cdm-vassiliev-book p.81
Convention: the values are rational numbers; the value on `D` is 0 if there is not exactly one number `r` as above, which happens for no chord diagram. -/
noncomputable def symbol (D : ChordDiagram.OnCircles 1) : ℚ :=
  if h : ∃! r : ℚ, Vassiliev.IsSymbolAt (fun K => PowerSeries.coeff D.order (series K)) D r
  then h.choose else 0

end MelvinMorton
