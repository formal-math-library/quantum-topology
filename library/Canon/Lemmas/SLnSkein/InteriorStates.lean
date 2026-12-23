/-
The end points in the interior relations between webs.
-/
import Canon.Skein.SLn.Relations

/-!
# The end points in the interior relations

A move in a ball does not touch the end points, so all webs of an interior relator have the same
end points with the same states.

## Main results

* `Skein.FramedWeb.IsBallMove.states_eq`, `Skein.FramedWeb.interiorRelators_states_eq`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} {o : Manifold.Orientation I S} {R : Type*} [CommRing R]

/-- All webs of a move in a ball have the same end points. -/
theorem IsBallMove.states_eq {ι : Type*} {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallMove o W A V) (i j : ι) :
    (W i).states = (W j).states := by
  obtain ⟨φ, -, hp, ha⟩ := h
  funext k
  have hi := (hp i).2.2 k
  have hj := (hp j).2.2 k
  simp only [Set.empty_inter, Set.image_empty] at hi hj
  rw [← Set.inter_union_sdiff ((W i).states k) (φ '' standardBall), hi,
    ← Set.inter_union_sdiff ((W j).states k) (φ '' standardBall), hj, (ha i j).2.2 k]

/-- All webs of an interior relator have the same end points with the same states. -/
theorem interiorRelators_states_eq {p : Rˣ} {y : FramedWeb I S n →₀ R}
    (hy : y ∈ interiorRelators n o p) :
    ∃ W₀ : FramedWeb I S n, ∀ W ∈ y.support, W.states = W₀.states := by
  classical
  rcases hy with ((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩
  · refine ⟨W 0, fun V hV => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV | hV
    · rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV | hV
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
        exact hW.states_eq 1 0
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
      exact hW.states_eq 2 0
  · refine ⟨W 0, fun V hV => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV | hV <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
    exact hW.states_eq 1 0
  · refine ⟨W 0, fun V hV => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV | hV <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
    exact hW.states_eq 1 0
  · refine ⟨W₀, fun V hV => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with hV | hV
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hV)]
    · obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hV)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)]
      exact hW.states_eq (some σ) none

end Skein.FramedWeb

end
