/-
The Möbius band made of three squares.
-/
import Canon.Lemmas.Topology.CubeComplex.Examples

/-!
# The Möbius band of three squares

A strip of three squares whose ends are glued with a flip. The hyperplane along the band is
one-sided, and it takes three squares in a row to see this: no single square has an edge opposite
to its reverse.
-/

namespace SquareTable.Example

/-- Three squares in a row, the last vertical side glued to the reverse of the first. -/
abbrev mobiusThree : SquareTable where
  V := Fin 6
  E := Fin 9
  Q := Fin 3
  vert e b := (![![0, 3], ![1, 4], ![2, 5], ![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 0]] :
      Fin 9 → Fin 2 → Fin 6) e (boolFin b)
  side q i b := (![![![(0, false), (1, false)], ![(3, false), (6, false)]],
      ![![(1, false), (2, false)], ![(4, false), (7, false)]],
      ![![(2, false), (0, true)], ![(5, false), (8, false)]]] :
      Fin 3 → Fin 2 → Fin 2 → Fin 9 × Bool) q i (boolFin b)
  compat := by decide

end SquareTable.Example
