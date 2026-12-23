/-
Small spheres in a 3-manifold.
-/
import Canon.Lemmas.Manifold3.EssentialUnion
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.FlatChart
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Small spheres

Near an interior point of a 3-manifold a chart shows a two-sided sphere.  It is an essential surface
in the sense of `Manifold3.IsEssentialSurface`, which does not exclude spheres.

## Main results

* `Manifold3.exists_isEssentialSurface_sphere`: a small sphere.
-/

open Set Topology TopManifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

/-- Near an interior point of a 3-manifold there is a bicollared sphere. -/
theorem exists_isOpenEmbedding_sphere_prod_real (hM : IsTopologicalManifold 3 M) {U : Set M}
    (hU : IsOpen U) {p : M} (hp : p ∈ U) (hb : p ∉ boundary 3 M) :
    ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      range c ⊆ U := by
  rcases hM.2.2 p with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
  · let j : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q => (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
        (q.1, Real.expOrderIso q.2)
    have hj : IsOpenEmbedding j :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
          (IsOpenEmbedding.id.prodMap Real.expOrderIso.toHomeomorph.isOpenEmbedding))
    have hne : Nonempty (⟨U, hU⟩ : TopologicalSpace.Opens M) := ⟨⟨p, hp⟩⟩
    obtain ⟨e, -, he⟩ := AlgebraicTopology.exists_chart_target_eq_univ (Φ.subtypeRestr hne)
      (x := (⟨p, hp⟩ : U)) (by simpa using hΦ)
    refine ⟨fun q => e.symm (j q), hU.isOpenEmbedding_subtypeVal.comp
      ((e.symm.isOpenEmbedding he).comp hj), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (e.symm (j q)).2
  · exact absurd ⟨Φ, hΦ, h0⟩ hb

/-- **A small sphere.**  Near an interior point of a 3-manifold there is a two-sided sphere, which
is an essential surface: a closed curve of it bounds a disc in it, and it has no boundary. -/
theorem exists_isEssentialSurface_sphere [T2Space M] (hM : IsTopologicalManifold 3 M) {U : Set M}
    (hU : IsOpen U) {p : M} (hp : p ∈ U) (hb : p ∉ boundary 3 M) :
    ∃ S ⊆ U, Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ IsCompact S ∧
      IsTwoSided S ∧ IsEssentialSurface S := by
  obtain ⟨c, hc, hcU⟩ := exists_isOpenEmbedding_sphere_prod_real hM hU hp hb
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hi : IsEmbedding fun x => c (x, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hcomp : IsCompact (range fun x => c (x, 0)) := isCompact_range hi.continuous
  have h2 := isTwoSided_range_of_isOpenEmbedding_real hc
  have hprop := isProperSubmanifold_of_bicollar (k := 2) hc hcomp.isClosed
  refine ⟨range fun x => c (x, 0), (range_comp_subset_range _ c).trans hcU,
    ⟨hi.toHomeomorph.symm⟩, hcomp, h2, hprop, range_nonempty _, fun _ => ⟨?_, ?_⟩,
    fun h => absurd h2 h, hM⟩
  · have := hi.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    exact (isLoopContractible_of_forall_nullhomotopic
      Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace).isLoopIncompressible_of_sphere
        ⟨hi.toHomeomorph.symm⟩
  · intro α _ h0
    obtain ⟨y, hy⟩ := (α 0).2
    exact absurd ((hprop.mem_boundary_subtype_iff (α 0)).1 h0)
      (hy ▸ (hasFlatChartAt_of_bicollar (k := 2) hc y).notMem_boundary)

end Manifold3
