/-
The group of a small Seifert fibration is not commutative.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RegularExterior

/-!
# The group of a small Seifert fibration is not commutative

The group of a fibration over a sphere with three cone points is presented with one element for
each cone, and the first two do not commute: they go to matrices of determinant one that do not.

## Main results

* `Manifold3.SeifertFibration.exists_not_commute_of_isSmallBase`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {I : SeifertSymbol}

/-- **The group of a small Seifert fibration is not commutative.** -/
theorem exists_not_commute_of_isSmallBase (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) (x : M) : ∃ a c : FundamentalGroup M x, ¬Commute a c := by
  obtain ⟨b₀, ε, g, pairs⟩ := I
  obtain ⟨rfl, rfl, hcard, -⟩ := hsmall
  obtain ⟨r, α, β, hpairs, ⟨P⟩⟩ := exists_markedPresentation hS
  dsimp only at hpairs hcard P
  obtain rfl : r = 3 := by simpa [hpairs] using hcard
  have hmem : ∀ i, (α i, β i) ∈ pairs := fun i => by
    rw [hpairs]
    exact Multiset.mem_map_of_mem (fun i => (α i, β i)) (Finset.mem_univ i)
  obtain ⟨u, v, huv⟩ := exists_not_commute_triangle (fun i => two_le_of_mem hI (hmem i))
    (fun i => (hI _ (hmem i)).2.2) b₀
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (P.basePoint : M) x)
  refine ⟨e (P.presentation u), e (P.presentation v), fun h => huv ?_⟩
  exact P.presentation.injective (e.injective (by simpa only [map_mul] using h.eq))

end Manifold3.SeifertFibration

end
