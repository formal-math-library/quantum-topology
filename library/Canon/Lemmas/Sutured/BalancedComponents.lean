/-
Balanced sutured manifolds by the map on components.
-/
import Canon.Sutured.Basic

/-!
# Balanced sutured manifolds and components

## Main results

* `Sutured.SuturedManifold.isBalanced_iff_surjective`
-/

open Set
open scoped Manifold ContDiff

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The annuli lie in the boundary. -/
theorem annuli_subset : γ.annuli ⊆ (𝓡∂ 3).boundary M :=
  iUnion_subset fun i => (image_subset_range _ _).trans (γ.collar_subset i)

/-- **Balanced sutured manifolds.**  They are those without closed components for which `R₊` and
`R₋` have the same Euler characteristic and the inclusion of the annuli `A(γ)` into the boundary of
`M` is surjective on components. -/
theorem isBalanced_iff_surjective : γ.IsBalanced ↔
    (¬ ∃ x : M, Disjoint (connectedComponent x) ((𝓡∂ 3).boundary M)) ∧
      AlgebraicTopology.eulerCharacteristic γ.rPlus =
        AlgebraicTopology.eulerCharacteristic γ.rMinus ∧
      Function.Surjective (continuous_inclusion γ.annuli_subset).connectedComponentsMap := by
  refine and_congr ?_ (and_congr_right fun _ => ⟨fun h c => ?_, fun h x hx => ?_⟩)
  · simp only [not_exists, not_disjoint_iff_nonempty_inter]
  · obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy, hyA⟩ := h x hx
    rw [connectedComponentIn_eq_image hx] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨(⟨z, hyA⟩ : γ.annuli), ConnectedComponents.coe_eq_coe'.2 hz⟩
  · obtain ⟨c, hc⟩ := h ((⟨x, hx⟩ : (𝓡∂ 3).boundary M) : ConnectedComponents _)
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponentIn_eq_image hx]
    exact ⟨a, ⟨_, ConnectedComponents.coe_eq_coe'.1 hc, rfl⟩, a.2⟩

end Sutured.SuturedManifold
