import Mathlib.Data.List.Sublists

/-!
# The faces of listed tetrahedra

From lists of vertex numbers below a bound, the numbers that occur are renumbered in increasing
order and all nonempty faces of the lists are written out.

## Main definitions

* `Canon.usedNumbers`, `Canon.compactFaceList`.
-/

namespace Canon

/-- The numbers below `K` that occur in one of the lists, increasingly. -/
def usedNumbers (K : ℕ) (ts : List (List ℕ)) : List ℕ :=
  (List.range K).filter fun v => ts.any fun t => t.contains v

/-- The number of vertices that occur and the nonempty parts of the lists, renumbered. -/
def compactFaceList (K : ℕ) (ts : List (List ℕ)) : ℕ × List (List ℕ) :=
  ((usedNumbers K ts).length,
    ((ts.flatMap List.sublists).filter fun l => !l.isEmpty).map fun l =>
      l.map (usedNumbers K ts).idxOf)

end Canon
