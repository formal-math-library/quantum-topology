/-
Conormality near the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# Conormality near the boundary

For a function smooth for `y > 0` conormality near the boundary is conormality.

## Main results

* `KapustinWitten.IsConormalNear.isConormal`: conormality near the boundary is conormality.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

/-- Conormality near the boundary of a function smooth for `y > 0` is conormality. -/
theorem IsConormalNear.isConormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set Coord} (hW : IsOpen W) {a : ℝ} {f : Coord → E}
    (hs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z) (h : IsConormalNear W a f) :
    IsConormal a W f := IsConormal.of_forall_exists fun z hz => by
  by_cases h0 : z 3 = 0
  · have hz' : Fin.init z ∈ boundaryPart W := by
      show (Fin.snoc (Fin.init z) 0 : Coord) ∈ W
      rw [← h0, show (Fin.snoc (Fin.init z) (z 3) : Coord) = z from Fin.snoc_init_self z]
      exact hz
    obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset hW hz'
    exact ⟨_, isOpen_boundaryBox hU Y, ⟨hxU, by rwa [h0, abs_zero]⟩, h U Y hU hY hUW⟩
  · exact ⟨W ∩ {y | y 3 ≠ 0}, hW.inter (isOpen_ne_fun (continuous_apply 3) continuous_const),
      ⟨hz, h0⟩, isConormal_of_ne_zero (fun y hy => hy.2) fun y hy => hs y ⟨hy.1.1, hy.2⟩⟩

end KapustinWitten

end
