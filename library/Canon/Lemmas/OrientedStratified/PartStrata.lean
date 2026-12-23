/-
The strata of glued and of disjoint bordisms.
-/
import Canon.Lemmas.OrientedStratified.DisjointUnion
import Canon.Lemmas.OrientedStratified.GluingLaws

/-!
# Strata of the parts

A point of a part lies in the stratum of a glued bordism, or of a disjoint union of two, exactly
when it lies in the stratum of the same dimension of its part.

* `OrientedStratified.Bord.inl_mem_stratum_comp_iff`,
  `OrientedStratified.Bord.inr_mem_stratum_comp_iff`: for gluing, on the seam too.
* `OrientedStratified.Bord.inl_mem_stratum_sum_iff`,
  `OrientedStratified.Bord.inr_mem_stratum_sum_iff`: for disjoint union.
-/

open Set

noncomputable section

universe u

namespace OrientedStratified.Bord

variable {n : ℕ} {M N P M' N' : Closed.{u} n}

/-- On the seam the strata are those of the collar of the middle manifold. -/
theorem seam_mem_stratum_comp_iff (W₁ : Bord M N) (W₂ : Bord N P) (y : N.carrier) (j : ℕ) :
    Gluing.seam W₁ W₂ (y, 0) ∈ (W₁.comp W₂).strat.stratum j ↔
      (y, halfLineZero) ∈ N.strat.prodHalf.stratum j := by
  cases j with
  | zero =>
    exact (Stratification.mem_stratum_iff
      (Gluing.isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).2.1.self_of_nhds 0).trans
        (iff_of_false (fun h => h.1) fun h => h.1)
  | succ j =>
    exact (Gluing.seam_mem_stratum_iff W₁ W₂ (y, 0) j).trans
      (Stratification.mem_stratumOf_prodSkeleton (p := (y, halfLineZero))).symm

/-- The first part of a glued bordism keeps its strata. -/
theorem inl_mem_stratum_comp_iff (W₁ : Bord M N) (W₂ : Bord N P) (x : W₁.carrier) (j : ℕ) :
    GluedSpace.inl _ _ x ∈ (W₁.comp W₂).strat.stratum j ↔ x ∈ W₁.strat.stratum j := by
  by_cases hx : x ∈ range (Gluing.outEnd W₁)
  · obtain ⟨y, rfl⟩ := hx
    rw [← Gluing.seam_zero W₁ W₂]
    exact (seam_mem_stratum_comp_iff W₁ W₂ y j).trans (Stratification.mem_stratum_iff
      (W₁.outCollar.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).symm
  · exact Stratification.mem_stratum_iff
      (Gluing.isOrientedIsoAt_inl W₁ W₂ x hx).2.1.self_of_nhds j

/-- The second part of a glued bordism keeps its strata. -/
theorem inr_mem_stratum_comp_iff (W₁ : Bord M N) (W₂ : Bord N P) (x : W₂.carrier) (j : ℕ) :
    GluedSpace.inr _ _ x ∈ (W₁.comp W₂).strat.stratum j ↔ x ∈ W₂.strat.stratum j := by
  by_cases hx : x ∈ range (Gluing.inEnd W₂)
  · obtain ⟨y, rfl⟩ := hx
    rw [← GluedSpace.inl_seam, ← Gluing.seam_zero W₁ W₂]
    exact (seam_mem_stratum_comp_iff W₁ W₂ y j).trans (Stratification.mem_stratum_iff
      (W₂.inCollar.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).symm
  · exact Stratification.mem_stratum_iff
      (Gluing.isOrientedIsoAt_inr W₁ W₂ x hx).2.1.self_of_nhds j

/-- The first part of a disjoint union keeps its strata. -/
theorem inl_mem_stratum_sum_iff (W : Bord M N) (W' : Bord M' N') (x : W.carrier) (j : ℕ) :
    (Sum.inl x : (W.sum W').carrier) ∈ (W.sum W').strat.stratum j ↔ x ∈ W.strat.stratum j :=
  Stratification.mem_stratum_iff
    (Stratification.isOrientedIsoAt_inl (S' := W'.strat) x).2.1.self_of_nhds j

/-- The second part of a disjoint union keeps its strata. -/
theorem inr_mem_stratum_sum_iff (W : Bord M N) (W' : Bord M' N') (x : W'.carrier) (j : ℕ) :
    (Sum.inr x : (W.sum W').carrier) ∈ (W.sum W').strat.stratum j ↔ x ∈ W'.strat.stratum j :=
  Stratification.mem_stratum_iff
    (Stratification.isOrientedIsoAt_inr (S := W.strat) x).2.1.self_of_nhds j

end OrientedStratified.Bord

end
