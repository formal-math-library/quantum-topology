/-
The frontier of an open hemisphere of the 3-sphere is the equator of its collar.
-/
import Canon.Lemmas.WRT.SphereSplitting

/-!
# The frontier of the lower hemisphere

## Main results

* `WRT.Hemisphere.frontier_lower`: it is the level `0` of the collar.
-/

open scoped RealInnerProductSpace
open Metric Set

noncomputable section

namespace WRT.Hemisphere

/-- The frontier of the lower hemisphere is the level `0` of the collar of the equator. -/
theorem frontier_lower (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    frontier (lower v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      bicollar v '' (univ ×ˢ {0}) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [image_bicollar_zero]
    rintro (h | h)
    · exact hx.2 ((lower v).2.interior_eq.symm.subset h)
    · exact Set.disjoint_left.1 ((disjoint_lower_upper v).closure_left (upper v).2) hx.1 h
  · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    obtain rfl : t = 0 := ht
    refine ⟨?_, fun h => ?_⟩
    · refine mem_closure_of_tendsto (b := Filter.atTop) (f := fun n : ℕ => bicollar v (p, -(1 / (n + 1 : ℝ)))) ?_
        (Filter.Eventually.of_forall fun n => (inner_bicollar_neg_iff v _).2
          (neg_lt_zero.2 (by positivity)))
      refine ((isLocalDiffeomorph_bicollar v).contMDiff.continuous.tendsto _).comp ?_
      refine (tendsto_const_nhds (x := p)).prodMk_nhds ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · have h' : bicollar v (p, 0) ∈ (lower v : Set _) := interior_subset h
      exact lt_irrefl _ ((inner_bicollar_neg_iff v (p, 0)).1 h')

end WRT.Hemisphere

end
