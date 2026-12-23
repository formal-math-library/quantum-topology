/-
The two perfect matchings of a single tile.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum

/-!
# Sums over the matchings of one tile

A function of the height set, summed over the perfect matchings of a snake graph with one tile,
takes the value at the empty set and that at the whole tile.
-/

noncomputable section

namespace MarkedSurface

open Cluster.Snake Cluster.Farey
open scoped Classical

/-- Over the two matchings of a tile, a function of the height set takes the values at `∅` and at
the whole tile. -/
theorem CrossingPath.sum_heightSets_one {F ι E B : Type*} [AddCommMonoid B]
    {side : F → Fin 3 → ι ⊕ E} (c : CrossingPath side 1) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (J : Finset c.SnakeEdge → Finset (Fin 1))
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q))
    (G : Finset (Fin 1) → B) :
    ∑ Q ∈ c.perfectMatchings, G (J Q) = G ∅ + G {0} := by
  rw [c.sum_perfectMatchings one_pos]
  have hl : c.heightLists = [[false], [true]] := by
    simp [CrossingPath.heightLists, CrossingPath.turnBits, stripPaths]
  have key : ∀ b : Bool,
      J (c.heightMatching ([b].getD · false)) = bif b then {0} else ∅ := by
    intro b
    have hA := ((c.mem_heightLists one_pos [b]).1 (by cases b <;> simp [hl])).2
    have hP := c.isPerfectMatching_heightMatching hA
    rw [(c.isHeightSet_iff hmin hP _).1 (hJ _ hP)]
    have hh : heightOf c.turn (c.tileEdges (c.heightMatching ([b].getD · false))) 0 = b := by
      rw [c.tileEdges_heightMatching]
      exact (heightOf_ofHeight hA one_pos).trans (by simp)
    ext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    cases b <;> simp_all
  simpa [hl] using congrArg₂ (· + ·) (congrArg G (key false)) (congrArg G (key true))

end MarkedSurface

end
