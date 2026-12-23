/-
The antisymmetriser on `N` strands of the skein category at `v = s⁻ᴺ` is idempotent.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.QuantumGroup.QNumber

/-!
# The idempotent of the column with `N` cells

* `SkeinStructure.NegligibleSkein.antisymmetriser_comp_self`: for `s ^ 2` of order above `N` the
  antisymmetriser on `N` upward points is idempotent.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl TangleB

noncomputable section

namespace SkeinStructure.NegligibleSkein

open Homfly

/-- The diagram of `N` rows of length `1` is one column of `N` cells. -/
theorem column_replicate (N : ℕ) (h : (List.replicate N 1).SortedGE) :
    (YoungDiagram.ofRowLens (List.replicate N 1) h).colLen 1 = 0 ∧
      (YoungDiagram.ofRowLens (List.replicate N 1) h).cells.card = N := by
  have hcol : ∀ c, (YoungDiagram.ofRowLens (List.replicate N 1) h).colLen c =
      if c < 1 then N else 0 := fun c => by
    refine eq_of_forall_lt_iff fun b => ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_ofRowLens]
    simp only [List.length_replicate, List.getElem_replicate, exists_prop]
    split_ifs with hc <;> simp [hc]
  have h1 := hcol 1
  rw [if_neg (lt_irrefl 1)] at h1
  refine ⟨h1, ?_⟩
  rw [Homfly.cells_of_column h1,
    Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range, hcol,
    if_pos one_pos]

variable {N : ℕ} {x s : ℂˣ}

/-- The antisymmetriser on at most `N` strands is idempotent. -/
theorem antisymmetriser_comp_self (hNl : N < orderOf (s ^ 2)) :
    antisymmetriser x s (SkeinCategory.obj (k := ℂ) x (s ^ N)⁻¹ ((s : ℂ) - (↑s⁻¹ : ℂ))
        (qInt s N) [false]) N ≫ antisymmetriser x s _ N = antisymmetriser x s _ N := by
  let μ := YoungDiagram.ofRowLens (List.replicate N 1)
    (List.sortedGE_iff_pairwise.2 (List.pairwise_replicate.2 (Or.inr le_rfl)))
  obtain ⟨h1, h2⟩ := column_replicate N
    (List.sortedGE_iff_pairwise.2 (List.pairwise_replicate.2 (Or.inr le_rfl)))
  have h := youngMorphism_comp_self x s _ _
    (show (↑x⁻¹ : ℂ) • (β_ (SkeinCategory.obj (k := ℂ) x (s ^ N)⁻¹ ((s : ℂ) - (↑s⁻¹ : ℂ))
          (qInt s N) [false]) _).hom - (x : ℂ) • (β_ _ _).inv = ((s : ℂ) - (↑s⁻¹ : ℂ)) • 𝟙 _ from
      SkeinCategory.map_crossing _ _ _ _) rfl μ
    (hookProduct_ne_zero s μ fun c hc h => by
      rw [cells_of_column h1, Finset.mem_image] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      rw [Finset.mem_range] at hj
      rw [hookLength_of_column h1 hj] at h
      change j < μ.colLen 0 at hj
      have hle : μ.colLen 0 = N := by
        rw [← h2]
        change μ.colLen 0 = μ.cells.card
        rw [cells_of_column h1,
          Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
      have := orderOf_le_of_pow_eq_one (n := μ.colLen 0 - j) (by omega) (x := s ^ 2)
        (Units.ext (by push_cast; exact h))
      omega)
  rw [youngMorphism_of_column x s _ h1, h2] at h
  exact h

end SkeinStructure.NegligibleSkein

end
