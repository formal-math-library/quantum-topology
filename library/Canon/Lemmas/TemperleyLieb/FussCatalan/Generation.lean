/-
The generators of the Fuss–Catalan algebras generate.
-/
import Canon.Lemmas.Subfactor.Intermediate.Generation

/-!
# Generation of the Fuss–Catalan algebras

For two colours with positive loop values, each diagram is a multiple of a product of the diagrams
with one or two nested arcs on each edge at the boundary of two neighbouring blocks.

## Main results

* `TemperleyLiebB.FussCatalan.adjoin_blockGen_eq_top`.
-/

namespace TemperleyLiebB.FussCatalan

open Subfactor.Intermediate

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)

include ha hb in
/-- **The diagrams at the boundaries of neighbouring blocks generate the Fuss–Catalan algebra** of
two colours. -/
theorem adjoin_blockGen_eq_top :
    Algebra.adjoin ℂ {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n | ∃ (j r : ℕ) (hj : 1 ≤ j)
      (hjn : j < n) (hr : r ≤ 2), x = blockGen ![(b : ℂ), (a : ℂ)] n j r hj hjn hr} = ⊤ := by
  refine top_unique ((wordAlg_normGen_eq_top ha hb n).ge.trans (Algebra.adjoin_le ?_))
  rintro _ ⟨j, hj, rfl | rfl⟩
  · rw [normE, dif_pos (by omega)]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨_, _, _, _, _, rfl⟩
  · rw [normF, dif_pos (by omega)]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨_, _, _, _, _, rfl⟩

end TemperleyLiebB.FussCatalan
