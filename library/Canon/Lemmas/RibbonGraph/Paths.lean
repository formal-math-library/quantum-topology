/-
Concatenation and reversal of paths of block configurations, the paths that carry the
composites and the inverses of the structure morphisms of ribbon diagrams over the square
(Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# Concatenation and reversal of paths of block configurations

* `RibbonGraphB.Block.concat`: the path that runs along a first path at double speed and then
  along a second one.
* `RibbonGraphB.Block.rev`: the path run backwards.

Both are paths of block configurations (`RibbonGraphB.Block.IsPath.concat`,
`RibbonGraphB.Block.IsPath.rev`), as is a constant path (`RibbonGraphB.Block.isPath_const`).
-/

open scoped ContDiff

namespace RibbonGraphB

namespace Block

variable {ι : Type*} [Fintype ι]

/-- The concatenation of two paths of block configurations: the first path at double speed up
to the time `1 / 2`, then the second path at double speed. Since paths rest before the time `0`
and after the time `1`, it is the sum of the two reparametrised paths minus the common
configuration at which the first ends and the second starts. -/
def concat (P Q : ℝ → ι → Block) (t : ℝ) : ι → Block :=
  P (2 * t) + Q (2 * t - 1) - Q 0

/-- Before the time `1 / 2` the concatenation runs along the first path. -/
theorem concat_of_le (P : ℝ → ι → Block) {Q : ℝ → ι → Block} (hQ : IsPath Q) {t : ℝ}
    (ht : t ≤ 1 / 2) : concat P Q t = P (2 * t) := by
  obtain ⟨δ, hδ, h0, -⟩ := hQ.const_near
  rw [concat, h0 (2 * t - 1) (by linarith)]
  simp

/-- After the time `1 / 2` the concatenation runs along the second path. -/
theorem concat_of_ge {P Q : ℝ → ι → Block} (hP : IsPath P) (h : P 1 = Q 0) {t : ℝ}
    (ht : 1 / 2 ≤ t) : concat P Q t = Q (2 * t - 1) := by
  obtain ⟨δ, hδ, -, h1⟩ := hP.const_near
  rw [concat, h1 (2 * t) (by linarith), h]
  abel

/-- The concatenation starts where the first path starts. -/
theorem concat_zero (P : ℝ → ι → Block) {Q : ℝ → ι → Block} (hQ : IsPath Q) :
    concat P Q 0 = P 0 := by
  rw [concat_of_le P hQ (by norm_num)]
  norm_num

/-- The concatenation ends where the second path ends. -/
theorem concat_one {P Q : ℝ → ι → Block} (hP : IsPath P) (h : P 1 = Q 0) :
    concat P Q 1 = Q 1 := by
  rw [concat_of_ge hP h (by norm_num)]
  norm_num

/-- The concatenation of two paths of block configurations, the second of which starts where
the first ends, is a path of block configurations. -/
theorem IsPath.concat {P Q : ℝ → ι → Block} (hP : IsPath P) (hQ : IsPath Q) (h : P 1 = Q 0) :
    IsPath (concat P Q) where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => P (2 * t) :=
      hP.contDiff.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Q (2 * t - 1) :=
      hQ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (h1.add h2).sub contDiff_const
  isConfig t := by
    rcases le_total t (1 / 2) with ht | ht
    · rw [concat_of_le P hQ ht]
      exact hP.isConfig _
    · rw [concat_of_ge hP h ht]
      exact hQ.isConfig _
  const_near := by
    obtain ⟨δ, hδ, h0, -⟩ := hP.const_near
    obtain ⟨δ', hδ', -, h1⟩ := hQ.const_near
    refine ⟨min (min δ δ') (1 / 2) / 2, by positivity, fun t ht => ?_, fun t ht => ?_⟩
    · have hm : min (min δ δ') (1 / 2) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
      have hm' : min (min δ δ') (1 / 2) ≤ 1 / 2 := min_le_right _ _
      rw [concat_zero P hQ, concat_of_le P hQ (by linarith), h0 (2 * t) (by linarith)]
    · have hm : min (min δ δ') (1 / 2) ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
      have hm' : min (min δ δ') (1 / 2) ≤ 1 / 2 := min_le_right _ _
      rw [concat_one hP h, concat_of_ge hP h (by linarith), h1 (2 * t - 1) (by linarith)]

/-- A path of block configurations run backwards. -/
def rev (P : ℝ → ι → Block) (t : ℝ) : ι → Block :=
  P (1 - t)

omit [Fintype ι] in
/-- The reversed path starts where the path ends. -/
theorem rev_zero (P : ℝ → ι → Block) : rev P 0 = P 1 := by
  simp [rev]

omit [Fintype ι] in
/-- The reversed path ends where the path starts. -/
theorem rev_one (P : ℝ → ι → Block) : rev P 1 = P 0 := by
  simp [rev]

/-- A path of block configurations run backwards is a path of block configurations. -/
theorem IsPath.rev {P : ℝ → ι → Block} (hP : IsPath P) : IsPath (rev P) where
  contDiff := hP.contDiff.comp (contDiff_const.sub contDiff_id)
  isConfig t := hP.isConfig _
  const_near := by
    obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
    refine ⟨δ, hδ, fun t ht => ?_, fun t ht => ?_⟩
    · rw [rev_zero]
      exact h1 (1 - t) (by linarith)
    · rw [rev_one]
      exact h0 (1 - t) (by linarith)

/-- The constant path at a block configuration is a path of block configurations. -/
theorem isPath_const {c : ι → Block} (hc : IsConfig c) : IsPath (fun _ : ℝ => c) :=
  ⟨contDiff_const, fun _ => hc, ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end Block

end RibbonGraphB
