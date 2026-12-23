/-
The prism as a lattice.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.FurtherTheorems.WalkerWang.Prism
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorusString

/-!
# The prism cellulates a closed manifold

## Main results

* `FurtherTheorems.WalkerWang.Prism.isCellulation_faces`, `FurtherTheorems.WalkerWang.Prism.once_faces`
-/

namespace FurtherTheorems.WalkerWang.Prism

open CombinatorialMapB LatticeConjectures

/-- Distances of the gaps from one in their piece. -/
abbrev distances : Fin 18 → List (List ℕ) :=
  ![[[0], [3, 0, 3], [1], [2]], [[2], [3, 1, 5], [3], [4]], [[2], [5, 1, 3], [1], [2]],
    [[5], [5, 3, 8], [6], [7]], [[5], [8, 3, 6], [4], [5]], [[3], [6, 2, 4], [4], [5]],
    [[5], [8, 3, 5], [4], [5]], [[3], [4, 2, 6], [4], [5]], [[5], [6, 3, 8], [6], [7]],
    [[3], [6, 2, 4], [2], [3]], [[1], [4, 1, 4], [2], [3]], [[3], [4, 2, 6], [4], [5]],
    [[6], [7, 4, 9], [7], [8]], [[6], [9, 4, 6], [5], [6]], [[4], [5, 3, 7], [5], [6]],
    [[4], [7, 3, 5], [5], [6]], [[6], [6, 4, 9], [7], [8]], [[6], [9, 4, 7], [5], [6]]]

set_option synthInstance.maxSize 4000 in
/-- The faces leave two balls. -/
theorem natCard_pieces : Nat.card (Quot faceSystem.AreAdjacent) = 2 :=
  natCard_quot_areAdjacent faceSystem
    (fun g => if g.2.1 = false ∧ g.2.2.1 = true ∧ (g.2.2.2 : ℕ) = 1 then 1 else 0)
    ![⟨0, false, false, ⟨0, by decide +kernel⟩⟩, ⟨0, false, true, ⟨1, by decide +kernel⟩⟩]
    (fun g => rankOf distances g.1 g.2.1 g.2.2.1 g.2.2.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The faces cellulate a closed three-manifold. -/
theorem isCellulation_faces : faces.IsCellulation := by
  refine ⟨fun d => ⟨⟨d, false, true, ⟨0, by decide +kernel +revert⟩⟩, 0, rfl, rfl,
    fun k hk => absurd hk (Nat.not_lt_zero k), by decide +kernel +revert⟩, ?_⟩
  rw [faces, FurtherNotions.WalkerWang.SolidTorus.natCard_pieces_ofSystem, natCard_pieces]
  simp

/-- No face runs along an edge twice. -/
theorem once_faces (p : Fin 5) : ∀ x ∈ faces.loop p, ∀ y ∈ faces.loop p, x.2.1 = false →
    y.2.1 = false → graph.edge x.1 = graph.edge y.1 → x = y := by
  simp only [faces.mem_loop_iff_iterate]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact faceSystem.once p m n

end FurtherTheorems.WalkerWang.Prism
