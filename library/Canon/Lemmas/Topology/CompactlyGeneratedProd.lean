import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Products of compactly generated spaces with compact Hausdorff spaces

The product of a compactly generated space with a compact Hausdorff space is compactly generated,
so for such a pair the product topology is the product formed among compactly generated spaces.
The topological simplices are compact Hausdorff.
-/

universe u

open Topology

/-- The product of a compactly generated space with a compact Hausdorff space is compactly
generated. -/
theorem compactlyGeneratedSpace_prod_of_compactSpace {X L : Type u} [TopologicalSpace X]
    [TopologicalSpace L] [CompactlyGeneratedSpace X] [CompactSpace L] [T2Space L] :
    CompactlyGeneratedSpace (X × L) := by
  refine compactlyGeneratedSpace_of_isOpen fun U hU ↦ ?_
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, l₀⟩ h₀
  have hS : IsOpen {l : L | (x₀, l) ∈ U} := hU L (fun l ↦ (x₀, l)) (by fun_prop)
  obtain ⟨N, hN, hNc, hNS⟩ := exists_mem_nhds_isClosed_subset (hS.mem_nhds h₀)
  have hNK : IsCompact N := hNc.isCompact
  have hV : IsOpen {x : X | ∀ n ∈ N, (x, n) ∈ U} := by
    refine CompactlyGeneratedSpace.isOpen' fun K _ _ _ g hg ↦ ?_
    have hW : IsOpen ((fun p : K × L ↦ (g p.1, p.2)) ⁻¹' U) := hU (K × L) _ (by fun_prop)
    rw [isOpen_iff_mem_nhds]
    intro k hk
    exact hNK.eventually_forall_of_forall_eventually (x₀ := k) (P := fun k n ↦ (g k, n) ∈ U)
      fun n hn ↦ hW.mem_nhds (hk n hn)
  have hsub : {x : X | ∀ n ∈ N, (x, n) ∈ U} ×ˢ N ⊆ U := fun ⟨x, n⟩ ⟨hx, hn⟩ ↦ hx n hn
  exact Filter.mem_of_superset (prod_mem_nhds (hV.mem_nhds fun n hn ↦ hNS hn) hN) hsub

namespace SimplexCategory

/-- The topological simplex is compact. -/
theorem compactSpace_toTop (n : SimplexCategory) : CompactSpace (toTop.{u}.obj n) :=
  inferInstanceAs (CompactSpace (ULift.{u} (stdSimplex ℝ (Fin (n.len + 1)))))

/-- The topological simplex is Hausdorff. -/
theorem t2Space_toTop (n : SimplexCategory) : T2Space (toTop.{u}.obj n) :=
  inferInstanceAs (T2Space (ULift.{u} (stdSimplex ℝ (Fin (n.len + 1)))))

end SimplexCategory
