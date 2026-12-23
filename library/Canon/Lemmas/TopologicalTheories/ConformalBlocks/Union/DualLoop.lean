/-
Dual loops on a disjoint union of surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Bordism.Monoidal
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Bordism.PoincareDual
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.CWComplex.CircleRing

/-!
# Dual loops on a disjoint union

The Poincaré dual of a class of a disjoint union of two closed oriented surfaces is the sum of
the images of the duals of its two restrictions.  So a loop dual to a class of one summand is,
as a loop of the union, dual to the class which extends it by zero.

## Main results

* `FarTopology.ConformalBlocks.isPoincareDual_sum`: the dual of a class of a disjoint union.
* `FarTopology.ConformalBlocks.IsDualLoop.exists_inl`,
  `FarTopology.ConformalBlocks.IsDualLoop.exists_inr`: dual loops of a summand.
-/

open AlgebraicTopology BordismB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {M N : ClosedOrientedManifold 2}

/-- The simplex of a path takes the first vertex to the start of the path. -/
theorem simplexParameter_vertex_zero : simplexParameter (stdSimplex.vertex 0) = 0 := by
  simp [simplexParameter]

/-- The simplex of a path takes the second vertex to the end at time one. -/
theorem simplexParameter_vertex_one : simplexParameter (stdSimplex.vertex 1) = 1 := by
  simp [simplexParameter]

/-- A continuous map takes the class of a closed path to the class of its image. -/
theorem homologyMap_loopHomologyClass {T : ClosedOrientedManifold 2} (f : C(M.carrier, T.carrier))
    (γ : C(ℝ, M.carrier)) (hγ : γ 0 = γ 1) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom (loopHomologyClass M γ) =
      loopHomologyClass T (f.comp γ) := by
  unfold loopHomologyClass
  rw [homologyMap_cycleClass ℤ _ _ _ (isCycle_ofSimplex_one ℤ _ ?_),
    singularChainComplexB.map_ofSimplex]
  · rfl
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, simplexParameter_vertex_zero,
      simplexParameter_vertex_one, hγ]

/-- **The Poincaré dual of a class of a disjoint union** is the sum of the images of the duals
of its restrictions to the two summands. -/
theorem isPoincareDual_sum (c : singularCohomologyB ℤ (M.sum N).carrier ℤ 1)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)}
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of N.carrier)}
    (hy : M.IsPoincareDual (q := 1) (p := 1) (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) c) y)
    (hz : N.IsPoincareDual (q := 1) (p := 1) (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) c) z) :
    (M.sum N).IsPoincareDual (q := 1) (p := 1) c
      ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) 1).hom y +
       (HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))) 1).hom z) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨μ⟩ := FundamentalCycle.nonempty M
  obtain ⟨ν⟩ := FundamentalCycle.nonempty N
  have hμ := μ.isFundamentalCycle
  have hν := ν.isFundamentalCycle
  rw [singularCohomologyB.map_mk, ClosedOrientedManifold.isPoincareDual_mk_iff _ hμ] at hy
  rw [singularCohomologyB.map_mk, ClosedOrientedManifold.isPoincareDual_mk_iff _ hν] at hz
  have hsum : Manifold.IsFundamentalCycle (M.sum N).orientation
      (singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) μ.chain +
        singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) ν.chain) :=
    Manifold.IsFundamentalCycle.sum hμ hν
  refine (ClosedOrientedManifold.isPoincareDual_mk_iff (q := 1) (p := 1) (M := M.sum N) α
    hsum).2 ?_
  have h₁ := ClosedOrientedManifold.singularChainBoundary_capChain_cocycle
    (singularCocycleMap ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) α) hμ
  have h₂ := ClosedOrientedManifold.singularChainBoundary_capChain_cocycle
    (singularCocycleMap ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) α) hν
  rw [hy, hz, homologyMap_cycleClass_symm _ _ h₁, homologyMap_cycleClass_symm _ _ h₂,
    map_add, map_add, capChain_singularChainPush, capChain_singularChainPush]
  refine (cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ ?_)
    (isCycle_singularChainLinearEquivFinsupp_symm _ ?_)).symm
  · rw [singularChainBoundary_singularChainPush]
    exact (congrArg _ h₁).trans (map_zero _)
  · rw [singularChainBoundary_singularChainPush]
    exact (congrArg _ h₂).trans (map_zero _)

/-- A loop dual to a class of the first summand is dual, in the disjoint union, to the class
which is that one on the first summand and zero on the second. -/
theorem IsDualLoop.exists_inl {a : singularCohomologyB ℤ M.carrier ℤ 1} {γ : ℝ → M.carrier}
    (h : IsDualLoop M a γ) :
    ∃ c : singularCohomologyB ℤ (M.sum N).carrier ℤ 1,
      singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) c = a ∧
        singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) c = 0 ∧
        IsDualLoop (M.sum N) c (Sum.inl ∘ γ) := by
  obtain ⟨hs, hp, hc, hd⟩ := h
  obtain ⟨c, hc₁, hc₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1 a
    (0 : singularCohomologyB ℤ N.carrier ℤ 1)
  refine ⟨c, hc₁, hc₂, ContMDiff.inl.comp hs, hp.comp Sum.inl, continuous_inl.comp hc, ?_⟩
  have key := isPoincareDual_sum c (hc₁.symm ▸ hd)
    (hc₂.symm ▸ ClosedOrientedManifold.isPoincareDual_zero (q := 1) (p := 1) N)
  erw [map_zero, add_zero, homologyMap_loopHomologyClass (T := M.sum N) _ _
    (by simpa using (hp 0).symm)] at key
  exact key

/-- A loop dual to a class of the second summand is dual, in the disjoint union, to the class
which is that one on the second summand and zero on the first. -/
theorem IsDualLoop.exists_inr {a : singularCohomologyB ℤ N.carrier ℤ 1} {γ : ℝ → N.carrier}
    (h : IsDualLoop N a γ) :
    ∃ c : singularCohomologyB ℤ (M.sum N).carrier ℤ 1,
      singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) c = 0 ∧
        singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) c = a ∧
        IsDualLoop (M.sum N) c (Sum.inr ∘ γ) := by
  obtain ⟨hs, hp, hc, hd⟩ := h
  obtain ⟨c, hc₁, hc₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1
    (0 : singularCohomologyB ℤ M.carrier ℤ 1) a
  refine ⟨c, hc₁, hc₂, ContMDiff.inr.comp hs, hp.comp Sum.inr, continuous_inr.comp hc, ?_⟩
  have key := isPoincareDual_sum c
    (hc₁.symm ▸ ClosedOrientedManifold.isPoincareDual_zero (q := 1) (p := 1) M)
    (hc₂.symm ▸ hd)
  erw [map_zero, zero_add, homologyMap_loopHomologyClass (T := M.sum N) _ _
    (by simpa using (hp 0).symm)] at key
  exact key

end FarTopology.ConformalBlocks

end
