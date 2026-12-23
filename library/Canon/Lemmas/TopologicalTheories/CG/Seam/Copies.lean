/-
Finitely many copies of a topological four-manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# Copies of a four-manifold with boundary

Finitely many copies of a compact four-manifold form one, whose boundary is the copies of the
boundary and which has the sum of the copies of a relative fundamental cycle as one.  A compact
smooth manifold with boundary is a topological one and its fundamental cycles generate.

## Main results

* `FarTopology.CG.isTopologicalManifold_copies`, `FarTopology.CG.boundary_copies`.
* `FarTopology.CG.isRelativeFundamentalCycle_copies`.
* `FarTopology.CG.isRelativeFundamentalCycle_of_isFundamentalCycle`: the smooth case.
-/

open scoped Manifold ContDiff
open Set Function Topology AlgebraicTopology
open TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.CG

variable {r : ℕ} {Z : Type} [TopologicalSpace Z]

/-- The inclusion of one copy. -/
def copyIncl (r : ℕ) (Z : Type) [TopologicalSpace Z] (j : Fin r) : C(Z, Fin r × Z) :=
  ⟨fun z => (j, z), by fun_prop⟩

/-- A copy is included openly. -/
theorem isOpenEmbedding_copyIncl (j : Fin r) : IsOpenEmbedding (copyIncl r Z j) :=
  .of_continuous_injective_isOpenMap (copyIncl r Z j).continuous (Prod.mk_right_injective j)
    fun U hU => by
      rw [show copyIncl r Z j '' U = {j} ×ˢ U from singleton_prod.symm]
      exact (isOpen_discrete _).prod hU

/-- The boundary of copies consists of the copies of the boundary. -/
theorem boundary_copies : boundary 4 (Fin r × Z) = univ ×ˢ boundary 4 Z := by
  ext ⟨j, z⟩
  exact (mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_copyIncl j) z).trans
    (and_iff_right (mem_univ _)).symm

/-- Copies of a compact manifold form a manifold. -/
theorem isTopologicalManifold_copies [CompactSpace Z] (hZ : IsTopologicalManifold 4 Z) :
    IsTopologicalManifold 4 (Fin r × Z) := by
  have := hZ.t2Space
  refine isTopologicalManifold_of_compactSpace fun ⟨j, z⟩ => ?_
  obtain ⟨Φ, hΦ⟩ := hZ.exists_halfSpace_chart z
  have : Nonempty Z := ⟨z⟩
  refine ⟨((isOpenEmbedding_copyIncl j).toOpenPartialHomeomorph (copyIncl r Z j)).symm.trans Φ,
    ⟨⟨z, trivial, rfl⟩, ?_⟩⟩
  have h := ((isOpenEmbedding_copyIncl j).toOpenPartialHomeomorph (copyIncl r Z j)).left_inv
    (x := z) trivial
  show ((isOpenEmbedding_copyIncl j).toOpenPartialHomeomorph (copyIncl r Z j)).symm _ ∈ Φ.source
  exact mem_of_eq_of_mem h hΦ

/-- The sum of the copies of a chain. -/
def copiesChain (r : ℕ) {n : ℕ} (z : singularChain Z n) : singularChain (Fin r × Z) n :=
  ∑ j, singularChainPush n (copyIncl r Z j) z

/-- Copies of a chain of a set lie in the copies of the set. -/
theorem copiesChain_mem {n : ℕ} {S : Set Z} {z : singularChain Z n}
    (hz : z ∈ singularChainsIn Z S n) :
    copiesChain r z ∈ singularChainsIn (Fin r × Z) (univ ×ˢ S) n :=
  Submodule.sum_mem _ fun _ _ =>
    singularChainPush_mem_singularChainsIn (T := univ ×ˢ S) n _ (fun _ hx => ⟨trivial, hx⟩) hz

/-- The boundary of copies of a chain. -/
theorem singularChainBoundary_copiesChain {n : ℕ} (z : singularChain Z (n + 1)) :
    singularChainBoundary (Fin r × Z) (n + 1) (copiesChain r z) =
      copiesChain r (singularChainBoundary Z (n + 1) z) := by
  simp only [copiesChain, map_sum, singularChainBoundary_singularChainPush]

/-- Copies of chains are additive. -/
theorem copiesChain_add {n : ℕ} (z z' : singularChain Z n) :
    copiesChain r (z + z') = copiesChain r z + copiesChain r z' := by
  simp only [copiesChain, map_add, Finset.sum_add_distrib]

/-- Copies of a pushed chain are pushed copies. -/
theorem push_copiesChain {Z' : Type} [TopologicalSpace Z'] {n : ℕ} (f : C(Z, Z'))
    (z : singularChain Z n) :
    singularChainPush n ((ContinuousMap.id (Fin r)).prodMap f) (copiesChain r z) =
      copiesChain r (singularChainPush n f z) := by
  simp only [copiesChain, map_sum, ← singularChainPush_comp]
  rfl

/-- **The copies of a relative fundamental cycle form one.** -/
theorem isRelativeFundamentalCycle_copies [CompactSpace Z] (hZ : IsTopologicalManifold 4 Z)
    {z : singularChain Z 4} (hz : IsRelativeFundamentalCycle z) :
    IsRelativeFundamentalCycle (copiesChain r z) := by
  have := hZ.t2Space
  obtain ⟨hb, hgen⟩ := Rho.isRelativeFundamentalCycle_iff.1 hz
  have hbd : singularChainBoundary (Fin r × Z) 4 (copiesChain r z) ∈
      singularChainsIn (Fin r × Z) (boundary 4 (Fin r × Z)) 3 := by
    rw [singularChainBoundary_copiesChain, boundary_copies]
    exact copiesChain_mem hb
  refine Rho.isRelativeFundamentalCycle_iff.2 ⟨hbd, ?_⟩
  rintro ⟨j, v⟩ hx
  have hv : v ∉ boundary 4 Z := fun h => hx (boundary_copies.symm.subset ⟨trivial, h⟩)
  have hopen : IsOpen (copyIncl r Z j '' (boundary 4 Z)ᶜ) :=
    (isOpenEmbedding_copyIncl j).isOpenMap _
      (isClosed_boundary_of_forall_exists_chart fun x => hZ.exists_halfSpace_chart x).isOpen_compl
  have h := Rho.generatesAt_push_sub hZ (e := copyIncl r Z j)
    (isOpenEmbedding_copyIncl j).isEmbedding hopen hz (b := 0) (zero_mem _) hv
  rw [sub_zero] at h
  refine h.of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem ?_))
    (singularChainsIn_mono (fun p hp hpx => hx ((show p = (j, v) from hpx) ▸ hp)) _ hbd)
  rw [copiesChain, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
  exact Submodule.sum_mem _ fun i hi =>
    singularChainPush_mem_singularChainsIn_of_forall (T := {copyIncl r Z j v}ᶜ) 4 (copyIncl r Z i)
      (fun w h => Finset.ne_of_mem_erase hi (congrArg Prod.fst h)) _

/-- A compact smooth manifold with boundary is a topological one. -/
theorem isTopologicalManifold_of_halfSpace (W : Type) [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] : IsTopologicalManifold 4 W :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 4) x, mem_chart_source _ x⟩

/-- A fundamental cycle of a compact smooth manifold with boundary is a relative one. -/
theorem isRelativeFundamentalCycle_of_isFundamentalCycle {W : Type} [TopologicalSpace W]
    [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle o z) : IsRelativeFundamentalCycle z := by
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨?_, fun x hx c hc => ?_⟩
  · rw [boundary_eq_modelBoundary]
    exact hz.2.1
  · have hi : (𝓡∂ 4).IsInteriorPoint x :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
        fun h => hx (by rw [boundary_eq_modelBoundary]; exact h)
    obtain ⟨m, w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul
      finrank_euclideanSpace_fin hi (hz.2.2 x hi) hc
    exact ⟨m, w, u, hu, hw⟩

end FarTopology.CG
