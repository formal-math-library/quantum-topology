/-
A chain with boundary off a boundary point is locally zero at an interior point.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.TopManifold.RhoInvariant

/-!
# Half balls at the boundary

Near a boundary point the local homology of a manifold vanishes, also along a small half ball.
So a chain whose boundary misses the point is zero at some interior point of the half ball.

## Main results

* `FarTopology.Rank.exists_interior_homologousRel_zero`.
-/

open CategoryTheory Set Topology
open AlgebraicTopology TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

variable {W : Type} [TopologicalSpace W]

/-- A chain whose boundary misses a small half ball at a boundary point is, relative to the
complement of the half ball, homologous to zero, so it is zero at some interior point. -/
theorem exists_interior_homologousRel_zero [T2Space W] (hW : IsTopologicalManifold 4 W)
    {y : W} (hy : y ∈ boundary 4 W) {d : singularChain W 4}
    (hd : singularChainBoundary W 4 d ∈ singularChainsIn W {y}ᶜ 3) :
    ∃ x ∉ boundary 4 W, HomologousRel {x}ᶜ d 0 := by
  classical
  set S : Set W := ⋃ σ ∈ (singularChainBoundary W 4 d).support,
    range (SingularSimplex.toMap σ) with hS
  have hSc : IsClosed S := ((singularChainBoundary W 4 d).support.finite_toSet.isCompact_biUnion
    fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous).isClosed
  have hyS : y ∉ S := fun h => by
    obtain ⟨σ, hσ, t, ht⟩ := mem_iUnion₂.1 h
    exact (mem_singularChainsIn_iff _).1 hd σ hσ t ht
  obtain ⟨Φ, hΦ, hΦ0⟩ := hy
  let U : Set W := Φ.source ∩ Sᶜ
  have hU : IsOpen U := Φ.open_source.inter hSc.isOpen_compl
  let φ : U → EuclideanHalfSpace 4 := fun w => Φ w
  have hφ : IsOpenEmbedding φ := Φ.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion (inter_subset_left : U ⊆ Φ.source)
      (hU.preimage continuous_subtype_val))
  obtain ⟨ε, hε, hball⟩ := exists_pos_forall_closedBall_chart hU φ hφ ⟨y, hΦ, hyS⟩
  obtain ⟨hK, hKc, hKU, hnhds⟩ := hball (ε / 2) (half_pos hε) (half_lt_self hε)
  set A : Set W := Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹'
    Metric.closedBall (φ ⟨y, hΦ, hyS⟩).1 (ε / 2)))
  have hdA : singularChainBoundary W 4 d ∈ singularChainsIn W Aᶜ 3 :=
    (mem_singularChainsIn_iff _).2 fun σ hσ t hA => by
      obtain ⟨v, -, hv⟩ := hA
      exact (hv ▸ v.2.2) (mem_iUnion₂.2 ⟨σ, hσ, t, rfl⟩)
  have hzero := relativeHomology.isZero_compl_of_convex_of_boundary ℤ hU φ hφ hK hKc hKU
    ⟨_, Metric.mem_closedBall_self (half_pos hε).le, hΦ0⟩ 4
  have hrel : HomologousRel Aᶜ d 0 :=
    homologousRel_of_relChainClass_eq hdA (by rw [map_zero]; exact Submodule.zero_mem _)
      ((ModuleCat.subsingleton_of_isZero hzero).elim _ _)
  obtain ⟨x, hxA, hx⟩ := (dense_compl_boundary_of_forall_exists_chart
    hW.exists_halfSpace_chart).inter_open_nonempty _ isOpen_interior
      ⟨y, mem_interior_iff_mem_nhds.2 hnhds⟩
  exact ⟨x, hx, hrel.mono (compl_subset_compl.2 (singleton_subset_iff.2 (interior_subset hxA)))⟩

end FarTopology.Rank
