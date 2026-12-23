/-
The complexity of a compact orientable surface through the Euler characteristics of its components.
-/
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.Surface.TypeEuler

/-!
# The complexity of a surface and the Euler characteristic

The number `χ₋(S)` of a compact orientable surface `S` is defined by the genera and the numbers of
boundary circles of its connected components.  Here it is computed in the usual way: every component
contributes minus its Euler characteristic, or `0` if that is negative.

## Main results

* `Surface.HasChiMinus.eq_finsum`: the formula for every surface that has a complexity.
* `Surface.hasChiMinus_iff_eq_finsum`: for a compact oriented surface the formula is the definition.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

namespace Surface

variable {S : Type} [TopologicalSpace S] {c : ℕ}

/-- A surface that has a complexity has the sum over its connected components of the positive part
of minus the Euler characteristic for complexity. -/
theorem HasChiMinus.eq_finsum (h : HasChiMinus S c) :
    (c : ℤ) = ∑ᶠ x : ConnectedComponents S,
      max (-eulerCharacteristic ((↑) ⁻¹' {x} : Set S)) 0 := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have hconn j : IsConnected (C j) := isConnected_iff_connectedSpace.2 (htype j).connectedSpace
  choose y hy using fun j => (hconn j).nonempty
  have hcomp j {z : S} (hz : z ∈ C j) : connectedComponent z = C j :=
    connectedComponent_eq_of_mem_of_iUnion_eq_univ hopen hdisj hcover hconn hz
  have hbij : Function.Bijective fun j => (y j : ConnectedComponents S) := by
    refine ⟨fun i j hij => by_contra fun hne => ?_, fun x => ?_⟩
    · exact disjoint_left.1 (hdisj hne) (hy i)
        (hcomp j (hy j) ▸ ConnectedComponents.coe_eq_coe'.1 hij)
    · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ z)
      exact ⟨j, ConnectedComponents.coe_eq_coe'.2 (hcomp j hj ▸ hy j)⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hbij), finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.ofBijective_apply, connectedComponents_preimage_singleton, hcomp j (hy j),
    (htype j).eulerCharacteristic_eq_of_compact.2, chiMinusOfType]
  omega

/-- **The complexity of a compact oriented surface** `S` with connected components `S₁, …, S_k`, with
or without boundary, is `χ₋(S) = ∑ max (-χ(Sᵢ)) 0`. -/
theorem hasChiMinus_iff_eq_finsum [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    HasChiMinus S c ↔ (c : ℤ) = ∑ᶠ x : ConnectedComponents S,
      max (-eulerCharacteristic ((↑) ⁻¹' {x} : Set S)) 0 := by
  refine ⟨HasChiMinus.eq_finsum, fun h => ?_⟩
  obtain ⟨c', h'⟩ := BordismB.exists_hasChiMinus_of_compact o
  rwa [Int.ofNat_inj.1 (h.trans h'.eq_finsum.symm)]

end Surface
