/-
Manifolds bounded by tori have infinite fundamental groups.
-/
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Manifold3.ToroidalBoundary
import Canon.Lemmas.TopManifold.BoundaryCharts

/-!
# An infinite fundamental group

By half lives a compact orientable 3-manifold with a non-empty boundary of tori has a non-zero
rational character, so its fundamental group is infinite.

## Main results

* `Manifold3.HasToroidalBoundary.infinite_fundamentalGroup`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- A compact connected orientable 3-manifold with non-empty toroidal boundary has an infinite
fundamental group. -/
theorem HasToroidalBoundary.infinite_fundamentalGroup {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hbd : HasToroidalBoundary M) (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hne : (TopManifold.boundary 3 M).Nonempty) (x : M) : Infinite (FundamentalGroup M x) := by
  obtain ⟨o⟩ := hor
  obtain ⟨k, ⟨f⟩⟩ := hbd
  let τ : BoundaryTori M k :=
    { torus := fun i a => f.symm (i, a)
      isEmbedding := fun i => IsEmbedding.subtypeVal.comp
        (f.symm.isEmbedding.comp (isEmbedding_prodMkRight i))
      disjoint := fun i j hij => disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => hij
        (congrArg Prod.fst (f.symm.injective (Subtype.ext (ha.trans hb.symm))))
      iUnion_range := by
        rw [← TopManifold.boundary_eq_modelBoundary]
        refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 fun a => (f.symm _).2)
          fun y hy => mem_iUnion.2 ⟨(f ⟨y, hy⟩).1, (f ⟨y, hy⟩).2, ?_⟩
        exact congrArg Subtype.val (f.symm_apply_apply ⟨y, hy⟩) }
  obtain ⟨y, hy⟩ := hne
  exact τ.infinite_fundamentalGroup o (f ⟨y, hy⟩).1 x

end Manifold3
