/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.SurfaceClass

/-!
# Cycles carried by the surfaces of a basis

A basis of the second homology carried by surfaces gives cycles on the surfaces to which every
`2`-cycle is homologous in a combination.

## Main results

* `FarTopology.Rho.exists_surfaceCycles_spanning`: the cycles.
-/

open CategoryTheory AlgebraicTopology Set

noncomputable section

namespace FarTopology.Rho

variable {W : Type} [TopologicalSpace W]

/-- A class carried by a surface is the class of a cycle of simplices of the surface. -/
theorem exists_surfaceCycle {S : Set W}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)} (h : IsSurfaceClass S α) :
    ∃ z : singularChain W 2, singularChainBoundary W 2 z = 0 ∧ z ∈ singularChainsIn W S 2 ∧
      cycleClass ℤ (singularChainComplexB ℤ W) 2
        ((singularChainLinearEquivFinsupp ℤ W 2).symm z) = α := by
  obtain ⟨-, -, n, σ, ε, -, hσ, -, -, w, hw, hwα⟩ := h
  let K := singularChainComplexB ℤ W
  obtain ⟨hw1, hw2⟩ := cycleClass_iCycles K 2 w
  let eqv := singularChainLinearEquivFinsupp ℤ W 2
  refine ⟨eqv ((K.iCycles 2).hom w), ?_, ?_, ?_⟩
  · apply (singularChainLinearEquivFinsupp ℤ W 1).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
      map_zero]
    exact (isCycle_succ_iff ℤ 1 _).1 hw1
  · rw [hw, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    rw [show eqv (simplexChain (σ j)) = Finsupp.single (SingularSimplex.ofMap (σ j)) 1 from
      singularChainLinearEquivFinsupp_singularSimplexChain ℤ _]
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
    rw [SingularSimplex.toMap_ofMap, ← hσ]
    exact mem_iUnion.2 ⟨j, mem_range_self t⟩
  · rw [LinearEquiv.symm_apply_apply]
    exact hw2.trans hwα

/-- A basis carried by surfaces gives cycles on them which span the cycles up to boundaries. -/
theorem exists_surfaceCycles_spanning {κ : Type} [Fintype κ] {S : κ → Set W}
    (b : Module.Basis κ ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)))
    (hb : ∀ s, IsSurfaceClass (S s) (b s)) :
    ∃ z : κ → singularChain W 2, (∀ s, singularChainBoundary W 2 (z s) = 0 ∧
        z s ∈ singularChainsIn W (S s) 2 ∧ cycleClass ℤ (singularChainComplexB ℤ W) 2
          ((singularChainLinearEquivFinsupp ℤ W 2).symm (z s)) = b s) ∧
      ∀ d : singularChain W 2, singularChainBoundary W 2 d = 0 → ∃ (n : κ → ℤ)
        (w : singularChain W 3), singularChainBoundary W 3 w = d - ∑ s, n s • z s := by
  choose z hz hzS hzb using fun s => exists_surfaceCycle (hb s)
  refine ⟨z, fun s => ⟨hz s, hzS s, hzb s⟩, fun d hd => ?_⟩
  let K := singularChainComplexB ℤ W
  let eqv := singularChainLinearEquivFinsupp ℤ W 2
  let n : κ → ℤ := fun s => b.repr (cycleClass ℤ K 2 (eqv.symm d)) s
  have hsum : singularChainBoundary W 2 (∑ s, n s • z s) = 0 := by
    simp [map_sum, hz]
  refine ⟨n, (cycleClass_symm_eq_iff d _ hd hsum).1 ?_⟩
  have hcyc : ∀ s, IsCycle ℤ K 2 (eqv.symm (z s)) := fun s =>
    isCycle_singularChainLinearEquivFinsupp_symm _ (hz s)
  have hker : ∀ s, eqv.symm (z s) ∈ LinearMap.ker (K.sc 2).g.hom := hcyc
  rw [cycleClass_eq_cycleClassHom ℤ 2 _ (isCycle_singularChainLinearEquivFinsupp_symm _ hsum),
    show (⟨_, isCycle_singularChainLinearEquivFinsupp_symm _ hsum⟩ :
        LinearMap.ker (K.sc 2).g.hom) = ∑ s, n s • ⟨_, hker s⟩ from
      Subtype.ext (by
        simp only [AddSubmonoidClass.coe_finsetSum, map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun _ _ => rfl), map_sum]
  refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_zsmul]
  exact (int_smul_eq_zsmul _ _ _).trans (congrArg (n s • ·)
    ((hzb s).symm.trans (cycleClass_eq_cycleClassHom ℤ 2 _ (hcyc s))))

end FarTopology.Rho

end
