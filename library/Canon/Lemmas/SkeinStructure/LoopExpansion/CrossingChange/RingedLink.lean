/-
The link of a knot diagram with rings above its changed crossings.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedCounts
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedKnot
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Descending

/-!
# The linking numbers of rings above crossings

In the diagram with a ring above every changed crossing of a knot diagram in which only strands of
opposite directions cross, the rings have linking number zero with each other and with the knot.

* `SkeinStructure.LoopExpansion.linkingNumber_ringed`: the linking numbers.
-/

open scoped Manifold
open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram)

namespace SkeinStructure.LoopExpansion

section rings

variable {D : ParenthesizedDiagram 1} {b : ℕ → Bool}
  {D' : ParenthesizedDiagram ((switchedLevels D b).length + 1)}
  (hl : D'.levels = ringedLevels D b)
  (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
  (hring : ∀ (a : Fin (switchedLevels D b).length) (i : ℕ),
    switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i → ∀ z : D'.Strand,
      D'.componentOf z = a.succ ↔
        IsRingPoint (ringOffset D b (switchedLevels D b)[(a : ℕ)]) i z.1)

include hl hsigns hring

/-- **The linking numbers.** No two components of the link of the diagram with rings link. -/
theorem linkingNumber_ringed
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ((switchedLevels D b).length + 1)}
    (hD : D'.Presents L) {c c' : Fin ((switchedLevels D b).length + 1)} (hcc : c ≠ c') :
    L.toLink.linkingNumber c c' = 0 := by
  wlog hc : c ≠ 0 generalizing c c'
  · rw [Knot.Link.linkingNumber_symm]
    exact this hcc.symm fun h => hc fun h' => hcc (h'.trans h.symm)
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hc
  have h := hD.mixedWrithe_eq_two_mul_linkingNumber hcc
  rw [(writhe_ringedDiagram_succ hl hsigns hring hopp a).2 c'] at h
  omega

end rings

end SkeinStructure.LoopExpansion
