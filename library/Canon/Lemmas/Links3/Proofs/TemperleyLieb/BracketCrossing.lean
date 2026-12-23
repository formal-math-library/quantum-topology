import Canon.Lemmas.JonesDichotomy.Swap
import Canon.Published3.TemperleyLieb.BracketCrossing

/-!
# The bracket of a crossing in a Temperley–Lieb representation

The crossing of two neighbouring strands for a sequence of elements of an algebra,
`TemperleyLiebB.JonesForm.crossing`, is the official bracket of a crossing with the cup and cap at
these strands.

## Main result

* `Published3.Links.BracketCrossings.crossing_eq_bracketCrossing`
-/

namespace Published3.Links.BracketCrossings

/-- **The bracket of a crossing.**  The crossing of the strands `i` and `i + 1` is the official one
for the `i`-th element of the sequence. -/
theorem crossing_eq_bracketCrossing {K B : Type*} [CommRing K] [Ring B] [Algebra K B] (x y : K)
    (a : ℕ → B) (i : ℕ) :
    TemperleyLiebB.JonesForm.crossing x y a i = bracketCrossing x y (a i) :=
  rfl

end Published3.Links.BracketCrossings
