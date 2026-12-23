/-
Points and regions of stratified manifolds.
-/
import Canon.Lemmas.OrientedStratified.TopStratum
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Strata of dimension zero and of top dimension

The strata of dimension `0` are discrete and those of top dimension are open, so that at their
points a stratified manifold is a product along its strata.

## Main result

* `OrientedStratified.Stratification.isProductAt_of_eq`
-/

open Set Filter Topology SignedModel DecompositionSpace

noncomputable section

namespace OrientedStratified.Stratification

variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : Stratification fullSpace n X}

/-- A manifold with charts in the full space has only interior points. -/
theorem mem_interiorPoints_fullSpace {j : ℕ} {G : StructureGroupoid (SignedModel (fullSpace j))}
    {Z : Type*} [TopologicalSpace Z] (a : MaximalAtlas G Z) (z : Z) : z ∈ interiorPoints a :=
  (a.exists_mem_source z).imp fun _ hc => ⟨hc.1, hc.2, by simp [fullSpace]⟩

theorem mem_skeleton_iff_le {j i : ℕ} {x : X} (hx : x ∈ S.stratum j) :
    x ∈ S.skeleton i ↔ j ≤ i :=
  ⟨fun h => not_lt.1 fun hi => hx.2 i hi h, fun h => S.monotone h hx.1⟩

/-- At the points of the strata of dimension `0` and `n` a stratified manifold is a product along
its strata. -/
theorem isProductAt_of_eq {j : ℕ} (hj : j = 0 ∨ j = n) {x : X} (hx : x ∈ S.stratum j) :
    S.IsProductAt x := by
  intro i hi
  obtain rfl := S.stratum_unique hx hi
  refine ⟨mem_interiorPoints_fullSpace _ _, ?_⟩
  rcases hj with rfl | rfl
  · refine ⟨Eventually.of_forall fun y i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    obtain ⟨c, hc, hxc⟩ := (S.strataAtlas 0).exists_mem_source ⟨x, hx⟩
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1
      (c.isOpen_inter_preimage (isOpen_discrete {c ⟨x, hx⟩}))
    have hUx' : ∀ y : S.stratum 0, (y : X) ∈ U ↔ y = ⟨x, hx⟩ := fun y => by
      rw [← mem_preimage, hUx]
      exact ⟨fun h => c.injOn h.1 hxc h.2, by rintro rfl; exact ⟨hxc, rfl⟩⟩
    refine ⟨Unit, U, inferInstance, inferInstance, fun q => q.2, ⟨x, (hUx' ⟨x, hx⟩).2 rfl⟩, ?_,
      ⟨((), ⟨x, (hUx' ⟨x, hx⟩).2 rfl⟩), rfl⟩, fun _ z => ?_, fun i _ _ z => Iff.rfl⟩
    · exact hU.isOpenEmbedding_subtypeVal.comp (Homeomorph.punitProd _).isOpenEmbedding
    · exact ⟨fun h => Subtype.ext (congrArg (fun y : S.stratum 0 => (y : X)) ((hUx' ⟨z, h⟩).1 z.2)),
        fun h => h ▸ hx⟩
  · have ho := S.isOpen_stratum_self
    refine ⟨eventually_of_mem (ho.mem_nhds hx) fun y hy => hy.2, S.stratum j, Unit, inferInstance,
      inferInstance, fun q => q.1, (), ?_, ⟨(⟨x, hx⟩, ()), rfl⟩, fun u _ => iff_of_true u.2 rfl,
      fun i u v _ => (mem_skeleton_iff_le u.2).trans (mem_skeleton_iff_le v.2).symm⟩
    exact ho.isOpenEmbedding_subtypeVal.comp (Homeomorph.prodPUnit _).isOpenEmbedding

end OrientedStratified.Stratification

end
