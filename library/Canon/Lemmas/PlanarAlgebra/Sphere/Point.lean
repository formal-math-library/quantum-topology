import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Places

/-!
# The gaps of a list of slices in a drawing
-/

open Set Metric ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {Y : Colour} {v : ι → ℂ} {ρ ρ' : ι → ℝ} {S : Set ℂ}
  {w u₁ u₂ : List (Slice ι)} {z : ℕ → ℂ} {s t r : ℝ} {B : Set ℝ} {a j : ℕ}

/-- Every gap of every row of a list of slices is seen in a drawing. -/
theorem IsDrawing.exists_point (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hu : w = u₁ ++ u₂) (ha : Runs X 0 u₁ a) (hj : j ≤ a) :
    ∃ q ∉ S, (∀ k < w.length, (z k).im ≠ q.im) ∧ storey z w.length q.im = u₁.length ∧
      leftCount S q = j := by
  obtain ⟨y, hy, h1, -⟩ := hz.exists_storey_eq_nat (k := u₁.length) (by simp [hu]) 0
  have h2 := hD.runs_take hz hy
  rw [h1, hu, List.take_left, ncard_empty] at h2
  obtain ⟨x, hx, h3⟩ := exists_notMem_ncard_eq (hD.finite_level y) (h2.eq ha ▸ hj)
  exact ⟨⟨x, y⟩, hx, hy, h1, (leftCount_eq _ _).trans h3⟩

/-- Smaller discs about the vertices are round discs, too. -/
theorem HasRoundDiscs.mono (h : HasRoundDiscs X v ρ S) (h0 : ∀ i, 0 < ρ' i)
    (hρ : ∀ i, ρ' i ≤ ρ i) : HasRoundDiscs X v ρ' S := by
  have h1 : ∀ i, closedBall (v i) (2 * ρ' i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [hρ i])
  exact ⟨h0, fun i z hz => h.mem_iff i z (h1 i hz), fun i => (h1 i).trans (h.subset_ball i),
    fun i j hij => (h.disjoint hij).mono (h1 i) (h1 j)⟩

/-- **The discs of a drawing can be made so small** that a given point other than the vertices lies
outside all of them. -/
theorem IsRoundDrawing.exists_radius {T : Picture X Y} (h : IsRoundDrawing T v ρ S) {q : ℂ}
    (hq : ∀ i, v i ≠ q) :
    ∃ ρ' : ι → ℝ, IsRoundDrawing T v (fun i => 2 * ρ' i) S ∧
      ∀ i, q ∉ closedBall (v i) (2 * ρ' i) := by
  refine ⟨fun i => min (ρ i / 2) (dist q (v i) / 4),
    ⟨h.mono (fun i => ?_) fun i => ?_, h.isDrawing⟩, fun i => ?_⟩
  · have h1 := h.pos i
    have h2 := dist_pos.2 (hq i).symm
    positivity
  · linarith [min_le_left (ρ i / 2) (dist q (v i) / 4)]
  · rw [mem_closedBall]
    linarith [min_le_right (ρ i / 2) (dist q (v i) / 4), dist_pos.2 (hq i).symm]

/-- **Every gap of every row of a picture is seen in a drawing**, outside small discs about the
vertices. -/
theorem IsRoundDrawing.exists_point {T : Picture X Y} (h : IsRoundDrawing T v ρ S)
    (hz : HasEvents X v T.word S z) (hu : T.word = u₁ ++ u₂) (ha : Runs X 0 u₁ a) (hj : j ≤ a) :
    ∃ (q : ℂ) (ρ' : ι → ℝ), IsRoundDrawing T v (fun i => 2 * ρ' i) S ∧ q ∉ S ∧
      (∀ i, q ∉ closedBall (v i) (2 * ρ' i)) ∧ (∀ k < T.word.length, (z k).im ≠ q.im) ∧
      storey z T.word.length q.im = u₁.length ∧ leftCount S q = j := by
  obtain ⟨q, hq, h1, h2, h3⟩ := h.isDrawing.exists_point hz hu ha hj
  obtain ⟨ρ', h4, h5⟩ := h.exists_radius (q := q) fun i hi => by
    obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 (T.mem i)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have h6 := (hz.event k hk).2.2
    generalize T.word[k] = g at hgi h6
    cases g <;> cases hgi
    exact h1 k hk (congrArg Complex.im (h6.1.symm.trans hi))
  exact ⟨q, ρ', h4, hq, h5, h1, h2, h3⟩

end FurtherNotions.PlanarIsotopy
