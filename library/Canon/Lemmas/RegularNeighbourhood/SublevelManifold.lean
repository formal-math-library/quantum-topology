/-
A smooth regular neighbourhood is a manifold with boundary.
-/
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Manifold3.WaldhausenSphere

/-!
# Smooth regular neighbourhoods are manifolds

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_isManifold`
-/

open Set Manifold
open scoped ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

/-- **A smooth regular neighbourhood in space is a smooth 3-manifold with boundary.** -/
theorem exists_isManifold {X N : Set (EuclideanSpace ℝ (Fin 3))}
    (h : Manifold3.IsSmoothRegularNeighbourhood X N) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) N, IsManifold (𝓡∂ 3) ∞ N := by
  obtain ⟨-, -, ρ, ε, hε, hρ, hρ0, hρX, rfl, hreg⟩ := h
  have hc : ∀ x : {x | ρ x ≤ ε}, ∃ c : DomainChart (𝓡∂ 3) {x | ρ x ≤ ε},
      (x : EuclideanSpace ℝ (Fin 3)) ∈ c.source := fun x => by
    rcases (show ρ x ≤ ε from x.2).lt_or_eq with hx | hx
    · exact DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
        (interior_maximal (fun y hy => le_of_lt hy) (isOpen_lt hρ.continuous continuous_const) hx)
    · refine DomainChart.exists_of_regular finrank_euclideanSpace_fin isOpen_univ (mem_univ _)
        (F := fun y => ε - ρ y) (contDiff_const.sub hρ).contDiffOn ?_ fun y _ =>
          (sub_nonneg (a := ε) (b := ρ y)).symm
      rw [fderiv_const_sub, neg_ne_zero]
      exact hreg x x.2 fun hX => hε.ne' (hx.symm.trans ((hρX x).2 hX))
  exact ⟨DomainChart.chartedSpace hc, DomainChart.isManifold hc⟩

end ComparisonTheorems.RegularNeighbourhood
