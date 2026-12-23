/-
The straightening of a band of regular levels keeps the sign words of the levels, the words of
the windows, and the tangle vertical near the heights outside the band.
-/
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# The words of a straightened tangle

The straightening of a tangle over a band of regular levels (`TangleB.levelStraighten`) moves
the points of the band, level by level, keeping their order and their vertical velocities, and
moves nothing outside the band.

* `TangleB.IsLevelBand.isLevelWord_levelStraighten`: every level reads the same sign word in the
  straightened tangle.
* `TangleB.IsLevelBand.isWordIn_levelStraighten`: if all levels of the band are regular, every
  window of the full width reads the same word in the straightened tangle.
* `TangleB.IsVerticalAt.levelStraighten`: the straightened tangle is vertical near the heights
  outside the band near which the tangle is vertical.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The straightening of a band keeps the sign word of every level. -/
theorem IsLevelBand.isLevelWord_levelStraighten (hB : S.IsLevelBand ζ δ ξ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {z : ℝ} {l : List Bool} (h : S.IsLevelWord 0 S.width z l) :
    (S.levelStraighten hB s hs).IsLevelWord 0 S.width z l := by
  by_cases hz : |z - ζ| < δ
  · exact IsLevelWord.of_band (S := S) (S' := S.levelStraighten hB s hs) (Ψ := levelJet ζ δ ξ s)
      (fun κ t => levelStraighten_jet hB hs κ t) (levelJet_snd_snd ζ δ ξ s)
      (fun _ hj _ hj' hjz hzz hlt => hB.levelJet_fst_lt hs hj hj' hjz hzz hlt) hz h
  · exact (isLevelMap_id_of_not_band (S := S) (S' := S.levelStraighten hB s hs)
      (Ψ := levelJet ζ δ ξ s) (fun κ t => levelStraighten_jet hB hs κ t)
      (levelJet_snd_snd ζ δ ξ s) (fun _ hj => levelJet_of_not_lt hB.pos s hj) hz).isLevelWord h

/-- The straightening of a band all of whose levels are regular keeps the word of every window
of the full width. -/
theorem IsLevelBand.isWordIn_levelStraighten (hB : S.IsLevelBand ζ δ ξ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hreg : ∀ z, |z - ζ| < δ → ∃ l, S.IsLevelWord 0 S.width z l)
    {a₀ b₀ : ℝ} {w : List (Autonomous.WordCat.Slab RibbonCat.sig)}
    (h : S.IsWordIn 0 S.width a₀ b₀ [] w) :
    (S.levelStraighten hB s hs).IsWordIn 0 S.width a₀ b₀ [] w :=
  isWordIn_of_bandMove (S := S) (S' := S.levelStraighten hB s hs) (Ψ := levelJet ζ δ ξ s) rfl
    (fun κ t => levelStraighten_jet hB hs κ t) (levelJet_snd_snd ζ δ ξ s)
    (fun _ hj => levelJet_of_not_lt hB.pos s hj)
    (fun _ hj _ hj' hjz hzz hlt => hB.levelJet_fst_lt hs hj hj' hjz hzz hlt) hreg h

/-- The straightening of a band keeps the tangle vertical near every height outside the
band. -/
theorem IsVerticalAt.levelStraighten {z₀ : ℝ} (hv : S.IsVerticalAt z₀)
    (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : δ < |z₀ - ζ|) :
    (S.levelStraighten hB s hs).IsVerticalAt z₀ := by
  obtain ⟨η, hη, H⟩ := hv
  refine ⟨min η (|z₀ - ζ| - δ), lt_min hη (sub_pos.2 hz), fun j' hj' hlt => ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_jets_levelStraighten hB hs).1 hj'
  rw [(levelJet_snd_snd ζ δ ξ s j).1] at hlt
  have hout : ¬ |j.1.2.2 - ζ| < δ := by
    intro hin
    have h1 : |z₀ - ζ| ≤ |z₀ - j.1.2.2| + |j.1.2.2 - ζ| := abs_sub_le _ _ _
    have h2 : |z₀ - j.1.2.2| < |z₀ - ζ| - δ := by
      rw [abs_sub_comm]
      exact hlt.trans_le (min_le_right _ _)
    linarith
  rw [levelJet_of_not_lt hB.pos s hout]
  exact H j hj (hlt.trans_le (min_le_left _ _))

end TangleB
