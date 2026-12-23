import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Homeomorphisms of punctured surfaces extend

A homeomorphism between the complements of finite sets of compact surfaces extends to a
homeomorphism of the surfaces carrying one finite set to the other: the punctured surface
determines the closed one with its marked points.
-/

noncomputable section

open Set Filter Topology

namespace Port

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- A surface has no isolated points. -/
theorem neBot_nhdsWithin_compl_singleton_surface (p : M) : (𝓝[≠] p).NeBot := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hp : p ∈ c.source := mem_chart_source _ p
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro U hU
  have hpre : c.symm ⁻¹' U ∩ c.target ∈ 𝓝 (c p) := by
    refine inter_mem ?_ (c.open_target.mem_nhds (c.map_source hp))
    exact (c.symm.continuousAt (c.map_source hp)) (by rwa [c.left_inv hp])
  obtain ⟨y, hy, hne⟩ :=
    (mem_closure_iff_nhds.1 (dense_compl_singleton (c p) (c p)) _ hpre)
  refine ⟨c.symm y, hy.1, fun h => hne ?_⟩
  rw [mem_singleton_iff, ← c.right_inv hy.2, mem_singleton_iff.1 h]

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- The complement of finitely many points of a surface is dense. -/
theorem dense_compl_finset_surface [T1Space M] (P : Finset M) : Dense ((P : Set M)ᶜ) := by
  have := fun x : M => neBot_nhdsWithin_compl_singleton_surface x
  exact Set.compl_eq_univ_sdiff (P : Set M) ▸ dense_univ.sdiff_finite P.finite_toSet

end Port
