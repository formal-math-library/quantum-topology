import Canon.Lemmas.Topology.UnorderedConfiguration

/-!
# Unordered configurations as subsets

* `UnorderedConfigurationSpace.exists_equiv_subsets`: the unordered configurations of points of a
  space that are indexed by `I` are its subsets with as many elements as `I`.
-/

universe u v

open Set

namespace UnorderedConfigurationSpace

/-- **Unordered configurations are subsets.**  The configurations of distinct points of `M` with
indices in `I`, up to permutations of the indices, are the subsets of `M` in bijection with `I`. -/
theorem exists_equiv_subsets (I : Type u) (M : Type v) [TopologicalSpace M] :
    ∃ e : UnorderedConfigurationSpace I M ≃ {s : Set M // Nonempty (I ≃ s)},
      ∀ f : TopCat.configurationSpace I M, (e (mk f)).1 = range f.1 := by
  refine ⟨.ofBijective (descend (fun f => ⟨range f.1, ⟨.ofInjective f.1 f.2⟩⟩) fun σ f =>
    Subtype.ext (σ.surjective.range_comp f.1)) ⟨fun c c' h => ?_, fun ⟨s, ⟨e⟩⟩ => ?_⟩, fun f => rfl⟩
  · obtain ⟨f, rfl⟩ := mk_surjective c
    obtain ⟨g, rfl⟩ := mk_surjective c'
    let b := (Equiv.ofInjective g.1 g.2).trans (.setCongr (congrArg Subtype.val h).symm)
    exact mk_eq_mk_iff.2 ⟨b.trans (.symm (.ofInjective f.1 f.2)),
      funext fun i => (Equiv.apply_ofInjective_symm f.2 (b i)).symm⟩
  · exact ⟨mk ⟨fun i => e i, Subtype.val_injective.comp e.injective⟩,
      Subtype.ext ((e.surjective.range_comp Subtype.val).trans Subtype.range_coe)⟩

end UnorderedConfigurationSpace
