/-
The faces of the lifted cells of the three-torus.
-/
import Canon.Lemmas.Triangulation.TorusKuhnCellSimplices

/-!
# The faces of the lifted cells

The statements are checked cell by cell.

## Main results

* `TorusKuhn.LiftedCell.liftPoint_face`: the lifted point of a cell on a face is the translate
  of that of the face.
-/

namespace TorusKuhn.LiftedCell

set_option maxRecDepth 100000 in
/-- The faces of a cell are cells with periods. -/
theorem boundaryTerms_mem_cells : ∀ n < 3, ∀ c ∈ cells (n + 1), ∀ t ∈ boundaryTerms c,
    t.1.1 ∈ cells n := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The faces of a lifted cell lie over the faces of its simplex, translated. -/
theorem vertices_boundaryTerms : ∀ n < 3, ∀ c ∈ cells (n + 1), ∀ t ∈ boundaryTerms c,
    vertices t.1.1 ⊆ vertices c ∧
    ∀ k ∈ vertices t.1.1, ∀ j : Fin 3, coord (pointOver t.1.1 k) (4 ^ (j : ℕ)) =
      coord (pointOver c k) (4 ^ (j : ℕ)) + 3 * coord t.1.2 (4 ^ (j : ℕ)) := by
  decide +kernel

/-- The translation by the period `s`. -/
noncomputable def period (s : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => (coord s (4 ^ (j : ℕ)) : ℝ)

/-- **A lifted cell on a face** is the translate of the lift of the face. -/
theorem liftPoint_face {n : ℕ} (hn : n < 3) {c : List ℕ} (hc : c ∈ cells (n + 1))
    {t : (List ℕ × ℕ) × ℤ} (ht : t ∈ boundaryTerms c) {y : Fin (3 ^ 3) → ℝ}
    (hy : ∀ k, k ∉ vertices t.1.1 → y k = 0) (hsum : ∑ k, y k = 1) :
    liftPoint t.1.1 y = liftPoint c y + period t.1.2 := by
  obtain ⟨hsub, hco⟩ := vertices_boundaryTerms n hn c hc t ht
  have hsum' : ∑ k ∈ vertices t.1.1, y k = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hy k hk).trans hsum
  ext j
  show liftPoint t.1.1 y j = liftPoint c y j + period t.1.2 j
  rw [liftPoint_apply, liftPoint_apply, ← Finset.sum_subset hsub fun k _ hk => by simp [hy k hk],
    show period t.1.2 j = (coord t.1.2 (4 ^ (j : ℕ)) : ℝ) from rfl]
  have : ∑ k ∈ vertices t.1.1, y k * (coord (pointOver t.1.1 k) (4 ^ (j : ℕ)) : ℝ) =
      (∑ k ∈ vertices t.1.1, y k * (coord (pointOver c k) (4 ^ (j : ℕ)) : ℝ)) +
        3 * (coord t.1.2 (4 ^ (j : ℕ)) : ℝ) := by
    rw [← mul_one (3 * (coord t.1.2 (4 ^ (j : ℕ)) : ℝ)), ← hsum', Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hco k hk j]
    push_cast
    ring
  rw [this]
  ring

end TorusKuhn.LiftedCell
