import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic

/-!
# `M`-essential equality of plane sets

Points of the plane are pairs `(l, m)` as for the A-polynomial. Two sets, in practice algebraic
ones, are `M`-essentially equal when they agree off finitely many lines on which `m` is constant.
-/

namespace Canon.CharacterVariety

/-- Two subsets of the plane of pairs `(l, m)` are `M`-essentially equal if they become equal once
each is enlarged by the same finitely many lines parallel to the `l`-axis, that is lines `m = c`.


-/
def MEssentiallyEqualSets (V W : Set (ℂ × ℂ)) : Prop :=
  ∃ F : Finset ℂ, V ∪ {x | x.2 ∈ F} = W ∪ {x | x.2 ∈ F}

end Canon.CharacterVariety
