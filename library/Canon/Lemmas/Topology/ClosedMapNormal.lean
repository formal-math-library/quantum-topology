import Mathlib.Topology.Separation.GDelta

/-!
# Closed images of perfectly normal spaces

## Main results

* `Topology.perfectlyNormalSpace_of_isClosedMap`: the image of a perfectly normal space under a
  continuous closed map is perfectly normal.
-/

open Set

namespace Topology

/-- The image of a perfectly normal space under a continuous closed map is perfectly normal. -/
theorem perfectlyNormalSpace_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PerfectlyNormalSpace X] {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) : PerfectlyNormalSpace Y where
  normal s t hs' ht h := by
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ :=
      normal_separation (hs'.preimage hf) (ht.preimage hf) (h.preimage f)
    refine ⟨kernImage f U, kernImage f V, isClosedMap_iff_kernImage.1 hc hU,
      isClosedMap_iff_kernImage.1 hc hV, subset_kernImage_iff.2 hsU, subset_kernImage_iff.2 htV,
      disjoint_left.2 fun y hy hy' => ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    exact disjoint_left.1 hUV (hy rfl) (hy' rfl)
  closed_gdelta s h := by
    obtain ⟨U, hU, e⟩ := isGδ_iff_eq_iInter_nat.1 (h.preimage hf).isGδ
    refine isGδ_iff_eq_iInter_nat.2 ⟨fun n => kernImage f (U n),
      fun n => isClosedMap_iff_kernImage.1 hc (hU n), Set.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨fun hx => mem_iInter.2 fun n z hz => mem_iInter.1 (e.le ?_) n,
      fun hx => e.ge (mem_iInter.2 fun n => mem_iInter.1 hx n rfl)⟩
    exact (congrArg (· ∈ s) hz).mpr hx

end Topology
