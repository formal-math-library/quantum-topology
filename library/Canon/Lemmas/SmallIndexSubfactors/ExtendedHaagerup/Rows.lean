/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.ArmEndData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.ConnectionData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DepthFourData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DepthTwoData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Glue

/-!
# Rows of the three connections and of the extended Haagerup connection

The numbers of vertical edges out of the eight even vertices that the eight objects are made
from, by counting in the tables of edges.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.rowVertex`: the vertex of the row of each object.
* `SmallIndexSubfactors.ExtendedHaagerup.algebraObj`: the connection `α ᾱ`.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The ends of the rows at the base of the eight objects: those of the long arm, then the arms
with the two short ends exchanged, as `α` does. -/
def rowVertex : Fin 8 → Fin 14 :=
  ![0, 2, 4, 6, 8, 13, 11, 10]

/-- These vertices are distinct. -/
theorem rowVertex_injective : Function.Injective rowVertex := by
  decide +kernel

/-- The connection `α ᾱ` of the first graph to itself. -/
noncomputable abbrev algebraObj : ConnCat graph :=
  conn.comp conn.dual

/-- The row of the first connection at the base. -/
theorem rowAt_depthTwo : ∀ x : Fin 14,
    rowAt depthTwo (0 : Fin 14) x = if rowVertex 1 = x then 1 else 0 := by
  decide +kernel

/-- The row of the second connection at the base. -/
theorem rowAt_depthFour : ∀ x : Fin 14,
    rowAt depthFour (0 : Fin 14) x = if rowVertex 2 = x then 1 else 0 := by
  decide +kernel

/-- The row of the arm end at the base. -/
theorem rowAt_armEnd : ∀ x : Fin 14,
    rowAt armEnd (0 : Fin 14) x = if rowVertex 5 = x then 1 else 0 := by
  decide +kernel

/-- The column of the arm end at the base. -/
theorem rowAt_armEnd_column : ∀ x : Fin 14,
    rowAt armEnd x (0 : Fin 14) = if rowVertex 7 = x then 1 else 0 := by
  decide +kernel

/-- The row of the arm end at its own end. -/
theorem rowAt_armEnd_end : ∀ x : Fin 14,
    rowAt armEnd (rowVertex 5) x = if rowVertex 3 = x then 1 else 0 := by
  decide +kernel

/-- The row of the first connection at the end of one short arm. -/
theorem rowAt_depthTwo_end : ∀ x : Fin 14,
    rowAt depthTwo (rowVertex 5) x = if rowVertex 4 = x then 1 else 0 := by
  decide +kernel

/-- The row of the first connection at the end of the other short arm. -/
theorem rowAt_depthTwo_end' : ∀ x : Fin 14,
    rowAt depthTwo (rowVertex 7) x = if rowVertex 6 = x then 1 else 0 := by
  decide +kernel

/-- The numbers of vertical edges of `α` between two vertices. -/
noncomputable def connCount (a : Fin 14) (b : Fin 12) : ℕ :=
  if (a.val, b.val) ∈ (List.range 24).map connEnds then 1 else 0

/-- The multiplicities of `α` are the entries of `connCount`. -/
theorem count_conn : ∀ (a : Fin 14) (b : Fin 12), conn.count a b = connCount a b := by
  decide +kernel

/-- The rows of `α ᾱ` at the eight vertices are those of the table. -/
theorem rowAt_algebraObj (i : Fin 8) (x : Fin 14) :
    rowAt algebraObj (rowVertex i) x =
      ∑ j, evenTable i j * if rowVertex j = x then 1 else 0 := by
  refine (Connection.count_comp (K := graph) conn conn.dual _ x).trans ?_
  simp only [Connection.count_dual, count_conn]
  revert i x
  decide +kernel

end ExtendedHaagerup

end SmallIndexSubfactors
