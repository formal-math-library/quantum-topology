/-
Stratified spaces over finite posets.
-/
import Canon.Topology.Stratified.CZero

/-!
# Stratified spaces over finite posets

The closed sets of a finite poset `P` in its Alexandrov topology are the finite unions of the sets
of all elements below some `p`. So a map from a paracompact Hausdorff space to `P` is a
stratification if for every `p` the union of the strata up to `p` is closed.

* `Topology.StratifiedSpace.exists_strat_eq_iff_isClosed`
-/

universe u

namespace Topology.StratifiedSpace

/-- **Over a finite poset** the stratifications of a paracompact Hausdorff space are the maps for
which the union of the strata up to each `p` is closed. -/
theorem exists_strat_eq_iff_isClosed {X P : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [PartialOrder P] [Finite P] (g : X → P) :
    (∃ s h, ∀ x, WithUpper.ofUpper ((⟨X, P, s, h⟩ : StratifiedSpace).strat x) = g x) ↔
      ∀ p, IsClosed {x | g x ≤ p} := by
  refine ⟨fun ⟨s, h, hs⟩ p => ?_, fun h => ?_⟩
  · obtain rfl := funext hs
    exact (IsUpperSet.isClosed_iff_isLower.2 (isLowerSet_Iic (WithUpperSet.toUpperSet p))).preimage
      h
  · have hg : Continuous fun x => WithUpperSet.toUpperSet (g x) :=
      continuous_iff_isClosed.2 fun D hD => by
        convert (Set.toFinite {p : P | WithUpperSet.toUpperSet p ∈ D}).isClosed_biUnion
          fun p _ => h p using 1
        ext x
        rw [Set.mem_iUnion₂]
        exact ⟨fun hx => ⟨g x, hx, le_refl (g x)⟩, fun ⟨p, hp, hx⟩ =>
          IsUpperSet.isClosed_iff_isLower.1 hD hx hp⟩
    exact ⟨⟨_, WithUpperSet.continuous_toUpper hg⟩, hg, fun _ => rfl⟩

end Topology.StratifiedSpace
