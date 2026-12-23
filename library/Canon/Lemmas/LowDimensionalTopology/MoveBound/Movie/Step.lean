/-
One step of the end game on disc movies.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.StepCases
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.FlipGrid
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.MergeGrid
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridRemove
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Promote

/-!
# A step of the end game

From a disc movie and a grid of it with grid number above two, boundedly many grid moves lead to a
grid of a disc movie with fewer points, through grid numbers at most the first.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.exists_merge_moves`: the step at an interior point of degree two.
* `LowDimensionalTopology.Movie.IsDisc.exists_step`: the step.
-/

open Finset Function Grid LowDimensionalTopology.GridMoves

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M T k : ℕ} [NeZero T] {m : Movie M T} {G : Diagram k}

/-- Merging at an interior point of degree two, on grids. -/
theorem IsDisc.exists_merge_moves (hm : m.IsDisc) (hG : IsGridOf G m) (hk : 2 < k) {p : Fin M}
    (hp : p ∈ m.interior) (hd : m.degree p = 2) (hL : (linkSteps m p).card ≤ 1) :
    ∃ M' < M, ∃ (m' : Movie M' T) (G' : Diagram k), m'.IsDisc ∧ IsGridOf G' m' ∧
      MovesWithin k (3 * (k * k / 4)) 2 0 G G' := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨M', m', hM, hm', hgrid⟩ := hm.exists_merge hp hd hL
  obtain ⟨G₀, G₁, G₂, h₀, h₁, h₂, hG₂⟩ := hgrid G hG
  exact ⟨M', by omega, m', G₂, hm', hG₂,
    ((MovesWithin.of_isCyclicPermutation le_rfl h₀).trans
      ((MovesWithin.of_isCyclicPermutation le_rfl h₁).trans
        (MovesWithin.of_commutesWithin le_rfl h₂))).mono (by omega) (by omega) le_rfl⟩

/-- **A step of the end game.** -/
theorem IsDisc.exists_step (hm : m.IsDisc) (hG : IsGridOf G m) (hk : 2 < k) :
    ∃ M' < M, ∃ T' : ℕ, ∃ _ : NeZero T', ∃ (k' : ℕ) (m' : Movie M' T') (G' : Diagram k'),
      m'.IsDisc ∧ IsGridOf G' m' ∧ MovesWithin k (k * k + 4 * k) 6 2 G G' := by
  have : NeZero k := ⟨by omega⟩
  have hcard : 2 < m.linkPts.card := by obtain ⟨c⟩ := hG; rwa [c.card_linkPts]
  have hdiv : 4 * (k * k / 4) ≤ k * k := Nat.mul_div_le _ 4
  rcases hm.exists_step_cases hcard with
    ⟨p, hp, hd | hd, hL⟩ | ⟨p, a, t, hpair⟩ | ⟨p, hp, t, hs, -, -, hy⟩
  · obtain ⟨M', hM, m', G', hm', hG', hmoves⟩ := hm.exists_merge_moves hG hk hp hd hL
    exact ⟨M', hM, T, inferInstance, k, m', G', hm', hG', hmoves.mono (by omega) (by omega)
      (by omega)⟩
  · obtain ⟨T₂, hT₂, m₂, hm₂, hq, hqd, hqL, hgrid⟩ := hm.exists_flip hp hd hL
    obtain ⟨G₁, G₂, h₁, h₂, hG₂⟩ := hgrid G hG
    obtain ⟨M', hM, m', G', hm', hG', hmoves⟩ := hm₂.exists_merge_moves hG₂ hk hq hqd hqL
    exact ⟨M', hM, T₂, hT₂, k, m', G', hm', hG',
      ((MovesWithin.of_isCyclicPermutation le_rfl h₁).trans
        ((MovesWithin.of_commutesWithin le_rfl h₂).trans hmoves)).mono (by omega) (by omega)
          (by omega)⟩
  · obtain ⟨M', m', k', G', hM, -, hm', hG', hmoves⟩ := hm.exists_step_remove hpair hG
    exact ⟨M', by omega, T, inferInstance, k', m', G', hm', hG',
      hmoves.mono (by omega) (by omega) le_rfl⟩
  · obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
    obtain ⟨M', m', G', hM, hm', hG', hmoves⟩ := hm.exists_promote ⟨hp, hs, hy⟩ hG
    exact ⟨M', by omega, T + 1, inferInstance, N + 1, m', G', hm', hG',
      hmoves.mono (by omega) (by omega) le_rfl⟩

end LowDimensionalTopology.Movie
