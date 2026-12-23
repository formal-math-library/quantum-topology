/-
A space made of finitely many open copies of another one.
-/
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finitely many open copies of a space

## Main results

* `Topology.nonempty_homeomorph_fin_prod`: a space covered by finitely many disjoint open copies of
  a second one is a finite disjoint union of copies of it.
-/

namespace Topology

/-- Finitely many disjoint open copies of a space that cover a second space. -/
theorem nonempty_homeomorph_fin_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {j : Fin k → X → Y} (hj : ∀ a, IsOpenEmbedding (j a))
    (hd : Pairwise fun a b => Disjoint (Set.range (j a)) (Set.range (j b)))
    (hc : ⋃ a, Set.range (j a) = Set.univ) : Nonempty (Y ≃ₜ Fin k × X) := by
  have hb : Function.Bijective fun p : Fin k × X => j p.1 p.2 := by
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ h => ?_, fun z => ?_⟩
    · obtain rfl : a = b := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨x, rfl⟩ ⟨y, h.symm⟩
      exact congrArg (Prod.mk a) ((hj a).injective h)
    · obtain ⟨a, x, hx⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ z)
      exact ⟨(a, x), hx⟩
  exact ⟨((Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen
    (continuous_prod_of_discrete_left.2 fun a => (hj a).continuous)
    (isOpenMap_prod_of_discrete_left.2 fun a => (hj a).isOpenMap)).symm⟩

end Topology
