/-
The complexity of a closed topological surface with an orientation in local homology.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.ClosedSmoothStructure
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# The complexity of a closed surface

A closed topological surface with an orientation in local homology has a smooth structure, and its
components are the surfaces `Σ_g`, so its complexity `χ₋` is the sum of the numbers `max (-χ) 0` of
its components.

## Main result

* `ComparisonTheorems.ThurstonNorm.hasChiMinus_of_boundary_eq_empty`: the complexity.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped Manifold ContDiff

namespace ComparisonTheorems.ThurstonNorm

/-- **The complexity of a closed oriented surface** is the sum of the numbers `max (-χ) 0` of its
connected components. -/
theorem hasChiMinus_of_boundary_eq_empty {S : Type} [TopologicalSpace S] [CompactSpace S]
    (hS : IsTopologicalManifold 2 S) (hb : boundary 2 S = ∅)
    (ν : ROrientation ℤ 2 ↥(boundary 2 S)ᶜ) :
    Surface.HasChiMinus S (negEulerCharacteristic S) := by
  have := hS.t2Space
  obtain ⟨cs, hcs⟩ := Surface.exists_chartedSpace_isManifold_of_isClosedManifold
    (isClosedManifold_iff_isTopologicalManifold.2 ⟨hS, inferInstance, hb⟩)
  let := cs
  have : IsManifold (𝓡 2) ∞ S := hcs
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ρ⟩ : Nonempty (ROrientation ℤ 2 S) := by
    rw [hb, compl_empty] at ν
    exact ROrientation.nonempty_of_homeomorph (Homeomorph.Set.univ _) ν
  obtain ⟨o⟩ : Manifold.IsOrientableB (𝓡 2) S := Manifold.isOrientableB_iff_nonempty_rOrientation.2
    (by rw [finrank_euclideanSpace_fin]; exact ⟨ρ⟩)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  let C : ConnectedComponents S → Set S := fun K => ConnectedComponents.mk ⁻¹' {K}
  have htype : ∀ K, ∃ g, Surface.IsOfType ↥(C K) g 0 0 := fun K => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [show C x = connectedComponent x from connectedComponents_preimage_singleton]
    exact Knot.CassonGordon.exists_isOfType_connectedComponent o x
  choose g htype using htype
  have h : negEulerCharacteristic S = ∑ K, Surface.chiMinusOfType (g K) 0 := by
    rw [negEulerCharacteristic, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [(htype K).eulerCharacteristic_eq_of_compact.2, Surface.chiMinusOfType]
    omega
  rw [h]
  exact Surface.hasChiMinus_of_fintype C g (fun _ => 0)
    (fun K => (isOpen_discrete {K}).preimage ConnectedComponents.continuous_coe)
    (fun K L hKL => (disjoint_singleton.2 hKL).preimage _)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, rfl⟩) htype

end ComparisonTheorems.ThurstonNorm
