import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.StepMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Saddles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.TriangleStep

/-!
# Every step of a movie has a map

For a positive `n` each relabelling, Reidemeister move or its inverse, birth, death and saddle has
a step map, whether or not the diagrams are drawn.

## Main results

* `exists_isStepMap`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ} {D D' : LinkDiagram}

/-- A Reidemeister move and its inverse have step maps. -/
theorem exists_isStepMap_reidemeister (hn : 0 < n) :
    ∀ m : ReidemeisterMove D D',
      (∃ φ, IsStepMap n (.move m) φ) ∧ ∃ φ, IsStepMap n (.unmove m) φ
  | .one M => exists_isStepMap_one M hn
  | .two M => exists_isStepMap_two M hn
  | .three M => ⟨exists_isStepMap_move_three hn M, exists_isStepMap_unmove_three hn M⟩
  | .mirrorThree M =>
    ⟨exists_isStepMap_move_mirrorThree hn M, exists_isStepMap_unmove_mirrorThree hn M⟩

/-- Every step of a movie has a map. -/
theorem exists_isStepMap (hn : 0 < n) :
    ∀ step : MovieStep D D', ∃ φ, IsStepMap n step φ
  | .relabel e => have ⟨ρ, hρ, _⟩ := exists_isStepMap_relabel n e; ⟨ρ, hρ⟩
  | .move m => (exists_isStepMap_reidemeister hn m).1
  | .unmove m => (exists_isStepMap_reidemeister hn m).2
  | .birth E => by
    obtain ⟨L, hL⟩ := exists_isBirth E
    obtain ⟨f, hf⟩ := DiagramMatching.exists_isUnitMap (L := L) hL
    obtain ⟨φ, hφ⟩ := (hf.isChainMap (n := n)).exists_induces (resolutionParity_addCircle E).symm
    exact ⟨φ, L, f, hL, ⟨1, one_ne_zero, (one_smul ℚ f).symm ▸ hf⟩, hφ⟩
  | .death E => by
    obtain ⟨L, hL⟩ := exists_isMadeBy_death E
    obtain ⟨f, hf⟩ := DiagramMatching.exists_isCounitMap hL n (ζ := 1) one_ne_zero
    obtain ⟨φ, hφ⟩ := hf.isChainMap.exists_induces
      (by rw [resolutionParity_addCircle, add_assoc, CharTwo.add_self_eq_zero, add_zero])
    exact ⟨φ, L, f, hL, ⟨1, hf⟩, hφ⟩
  | .saddle D b => by
    obtain ⟨L, hL, hx⟩ := exists_isSaddle b
    obtain ⟨f, hf⟩ := DiagramMatching.exists_isSaddleMap hL hx n
    obtain ⟨φ, hφ⟩ := hf.isChainMap.exists_induces (resolutionParity_saddle D b).symm
    exact ⟨φ, L, f, hL, ⟨1, one_ne_zero, (one_smul ℚ f).symm ▸ hf⟩, hφ⟩

end Canon.LinkHomology.KhovanovRozansky

end
