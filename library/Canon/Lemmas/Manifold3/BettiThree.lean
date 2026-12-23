import Canon.AlgebraicTopology.BettiNumber
import Canon.Manifold.Orientation
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The third Betti number of a compact connected 3-manifold

Let `N` be a compact connected Hausdorff 3-manifold with boundary, modelled on the half space.

* If the boundary of `N` is not empty, then `H₃(N; ℤ) = 0`, so the third Betti number is `0`
  (`Manifold3.toNat_bettiNumber_three_of_boundary_nonempty`).
* If the boundary is empty and `N` is oriented, then `H₃(N; ℤ)` is infinite cyclic, so the third
  Betti number is `1` (`Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty`): the group is
  not zero, and it injects into the local homology `H₃(N, N ∖ x; ℤ)` at a point, which is
  infinite cyclic because the point has a Euclidean neighbourhood
  (`Manifold3.exists_bijective_smul_homologyAlong_singleton`).
-/

open Set

open scoped Manifold ContDiff

namespace Manifold3

/-- A non-zero abelian group which embeds into `ℤ` has rank one. -/
theorem finrank_eq_one_of_injective_int {H : Type*} [AddCommGroup H] [Module ℤ H]
    [Nontrivial H] (g : H →ₗ[ℤ] ℤ) (hg : Function.Injective g) : Module.finrank ℤ H = 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, LinearMap.range g = Submodule.span ℤ {d} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator (LinearMap.range g)).symm⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := exists_ne (0 : H)
    have h0 : g a ∈ Submodule.span ℤ ({0} : Set ℤ) := hd ▸ LinearMap.mem_range_self g a
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h0
    exact ha (hg (h0.trans (map_zero g).symm))
  rw [(LinearEquiv.ofInjective g hg).finrank_eq, hd,
    ← (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ d hd0).finrank_eq]
  exact Module.finrank_self ℤ

/-- Every point of a space with charts in the half space has an open neighbourhood with an open
embedding into the half space: the source of the preferred chart. -/
theorem exists_isOpenEmbedding_chartAt (M : Type*) [TopologicalSpace M] {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] (y : M) :
    ∃ (U : Set M) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ :=
  ⟨(chartAt (EuclideanHalfSpace n) y).source, _, (chartAt (EuclideanHalfSpace n) y).open_source,
    mem_chart_source _ y, (chartAt (EuclideanHalfSpace n) y).isOpenEmbedding_restrict⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [SecondCountableTopology N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- **The third Betti number of a compact connected 3-manifold with non-empty boundary is `0`**:
a chart at a boundary point sends it to the boundary plane of the half space, so `H₃(N; ℤ) = 0`
(`AlgebraicTopology.subsingleton_homology_univ_of_boundary_point`). -/
theorem toNat_bettiNumber_three_of_boundary_nonempty (h : ((𝓡∂ 3).boundary N).Nonempty) :
    (AlgebraicTopology.bettiNumber 3 N).toNat = 0 := by
  obtain ⟨x, hx⟩ := h
  have hb : ∃ (U : Set N) (φ : U → EuclideanHalfSpace 3) (y : U),
      IsOpen U ∧ Topology.IsOpenEmbedding φ ∧ (φ y).1 0 = 0 := by
    refine ⟨(chartAt (EuclideanHalfSpace 3) x).source, _, ⟨x, mem_chart_source _ x⟩,
      (chartAt (EuclideanHalfSpace 3) x).open_source,
      (chartAt (EuclideanHalfSpace 3) x).isOpenEmbedding_restrict, ?_⟩
    have h1 : extChartAt (𝓡∂ 3) x x ∈ frontier (range (𝓡∂ 3)) :=
      (𝓡∂ 3).isBoundaryPoint_iff.1 hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1.symm
  have h0 : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(univ : Set N))) :=
    AlgebraicTopology.subsingleton_homology_univ_of_boundary_point ℤ
      (exists_isOpenEmbedding_chartAt N) hb
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) :=
    (AlgebraicTopology.singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 3
      (Homeomorph.Set.univ N)).symm.toEquiv.subsingleton
  rw [AlgebraicTopology.bettiNumber_eq_zero_of_subsingleton 3 N]
  exact Cardinal.zero_toNat

omit [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
  [IsManifold (𝓡∂ 3) ∞ N] in
/-- The local homology `H₃(N, N ∖ x; R)` at a point of a 3-manifold with empty boundary is free
of rank one: some class `μ` is such that `r ↦ r • μ` is a bijection from `R`. -/
theorem exists_bijective_smul_homologyAlong_singleton (R : Type) [CommRing R]
    (h : (𝓡∂ 3).boundary N = ∅) (x : N) :
    ∃ μ : AlgebraicTopology.homologyAlong R ({x} : Set N) 3,
      Function.Bijective fun r : R => r • μ := by
  have hx : 0 < (chartAt (EuclideanHalfSpace 3) x x).1 0 := by
    have hint : (𝓡∂ 3).IsInteriorPoint x := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => (h ▸ hb : x ∈ (∅ : Set N))
    have h1 : extChartAt (𝓡∂ 3) x x ∈ interior (range (𝓡∂ 3)) := hint
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, -⟩ := AlgebraicTopology.exists_isOpenEmbedding_of_interior
    (chartAt (EuclideanHalfSpace 3) x).open_source
    ((chartAt (EuclideanHalfSpace 3) x).source.domRestrict (chartAt (EuclideanHalfSpace 3) x))
    (chartAt (EuclideanHalfSpace 3) x).isOpenEmbedding_restrict
  have key := AlgebraicTopology.homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding
    R g₁ hg₁ g₂ hg₂ ⟨⟨x, mem_chart_source _ x⟩, hx⟩ isClosed_singleton
  rw [h₁, (ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))).finrank_eq,
    finrank_euclideanSpace_fin] at key
  exact key

omit [SecondCountableTopology N] in
/-- **The third Betti number of a closed connected oriented 3-manifold is `1`**: the top homology
is not zero (`Manifold.nontrivial_homology_three_of_isOrientableB`) and injects into the local
homology at a point (`AlgebraicTopology.eq_zero_of_fromAbsolute_compl_singleton_eq_zero`),
which is infinite cyclic. -/
theorem toNat_bettiNumber_three_of_boundary_eq_empty (o : Manifold.Orientation (𝓡∂ 3) N)
    (h : (𝓡∂ 3).boundary N = ∅) : (AlgebraicTopology.bettiNumber 3 N).toNat = 1 := by
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) :=
    Manifold.nontrivial_homology_three_of_isOrientableB ⟨o⟩ h
  obtain ⟨x⟩ : Nonempty N := inferInstance
  obtain ⟨μ, hμ⟩ := exists_bijective_smul_homologyAlong_singleton ℤ h x
  -- the local homology at `x` is `ℤ`, and `H₃(N)` is the homology of the subset `univ`
  let e₁ : AlgebraicTopology.homologyAlong ℤ ({x} : Set N) 3 ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ).symm
  let e₂ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ≃ₗ[ℤ]
      (AlgebraicTopology.singularChainComplexB ℤ (univ : Set N)).homology 3 :=
    (AlgebraicTopology.singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 3
      (Homeomorph.Set.univ N)).symm
  have : Nontrivial ((AlgebraicTopology.singularChainComplexB ℤ (univ : Set N)).homology 3) :=
    e₂.symm.toEquiv.nontrivial
  -- the map to the local homology at `x` is injective
  let f : (AlgebraicTopology.singularChainComplexB ℤ (univ : Set N)).homology 3 →ₗ[ℤ]
      AlgebraicTopology.homologyAlong ℤ ({x} : Set N) 3 :=
    (AlgebraicTopology.relativeHomology.fromAbsolute ℤ (univ : Set N) {x}ᶜ (subset_univ _)
      3).hom
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz =>
    AlgebraicTopology.eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
      (exists_isOpenEmbedding_chartAt N) x z hz
  rw [AlgebraicTopology.toNat_bettiNumber, e₂.finrank_eq]
  exact finrank_eq_one_of_injective_int (e₁.toLinearMap ∘ₗ f)
    fun _ _ hab => hf (e₁.injective hab)

end Manifold3
