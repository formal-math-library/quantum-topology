/-
Twisted products on homologous cycles and cohomologous cocycles.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Step
import Canon.Lemmas.TopologicalTheories.Rho.Duality.CupMatrix

/-!
# Twisted products on homologous cycles and cohomologous cocycles

As functionals of the first cochain, the twisted products with a cocycle on a cycle depend on the
cycle and on the cocycle only up to homology and cohomology, modulo values of twisted boundaries.
In particular the small chain of a cycle may stand for the cycle.

## Main results

* `FarTopology.Rank.cupValue_smallCycle_sub_mem`: passing to the small chain.
* `FarTopology.Rank.cupValue_coboundary_right_mem`: a coboundary in the second factor.
-/

open Finsupp AlgebraicTopology SingularSubdivision TopManifold.IsEquivariantL2Signature
open TopologicalFour.LTwo TopologicalFour.InfiniteRank FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [MetricSpace X] {ε : ℝ} {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- A cycle differs from its small chain by a boundary. -/
theorem exists_smallCycle_sub_eq_boundary (N : Nerve X ε) {n : ℕ} {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z = 0) :
    ∃ w, singularChainBoundary X (n + 2) w = smallCycle N z - z := by
  have hz' : sbdry X n (chainEquiv (TopCat.of X) (n + 1) z) = 0 := by
    rw [singularChainBoundary_succ_eq_intBoundary] at hz
    exact (chainEquiv_intBoundary (TopCat.of X) n z).symm.trans (by rw [hz, map_zero])
  refine ⟨(chainEquiv (TopCat.of X) (n + 2)).symm
    (-hop N.cover (n + 1) (chainEquiv (TopCat.of X) (n + 1) z)), ?_⟩
  rw [singularChainBoundary_succ_eq_intBoundary]
  apply (chainEquiv (TopCat.of X) (n + 1)).injective
  rw [chainEquiv_intBoundary, LinearEquiv.apply_symm_apply, map_neg, smallCycle, map_sub,
    LinearEquiv.apply_symm_apply, toSmall, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, hz', map_zero, sub_zero]
  abel

/-- A coboundary in the second factor gives the values of a boundary on a cycle. -/
theorem cupValue_coboundary_right_mem (ha : IsGroupCocycle a) {p q : ℕ}
    {z : singularChain X (p + q + 1)}
    (hz : singularChainBoundary X (p + q + 1) z = 0)
    (η : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    (fun ψ => cupValue a p (q + 1) (p + q + 1) z ψ (equivariantCoboundary a η)) ∈
      boundaryFunctionals a p := by
  have h := cupValue_coboundary_mem_boundaryFunctionals (a := a) (p := p) z η
  have key : ∀ ψ, cupValue a p (q + 1) (p + q + 1) z ψ (equivariantCoboundary a η) =
      -(-1 : ℤ) ^ p •
        cupValue a (p + 1) q (p + q + 1) z (equivariantCoboundary a ψ) η := fun ψ => by
    have hs := cupValue_singularChainBoundary ha p q z ψ η
    rw [hz] at hs
    rw [show cupValue a p q (p + q) (0 : singularChain X (p + q)) ψ η = 0 by
      rw [cupValue_apply, map_zero]] at hs
    rw [eq_neg_of_add_eq_zero_left hs.symm, smul_neg, neg_smul, neg_neg, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have h' := AddSubgroup.zsmul_mem _ h (-(-1 : ℤ) ^ p)
  convert h' using 1
  exact funext key

/-- The small chain of a cycle may stand for the cycle. -/
theorem cupValue_smallCycle_sub_mem (ha : IsGroupCocycle a) (N : Nerve X ε) {p q : ℕ}
    {z : singularChain X (p + q + 1)} (hz : singularChainBoundary X (p + q + 1) z = 0)
    {θ : singularCochain X (MonoidAlgebra ℂ Γ) (q + 1)} (hθ : equivariantCoboundary a θ = 0) :
    (fun ψ => cupValue a p (q + 1) (p + q + 1) (smallCycle N z) ψ θ -
        cupValue a p (q + 1) (p + q + 1) z ψ θ) ∈ boundaryFunctionals a p := by
  obtain ⟨w, hw⟩ := exists_smallCycle_sub_eq_boundary N hz
  convert cupValue_coboundary_mem_boundaryFunctionals (a := a) (p := p) w θ using 1
  funext ψ
  have hs := cupValue_singularChainBoundary ha p (q + 1) w ψ θ
  rw [hθ, map_zero, smul_zero, add_zero] at hs
  refine Eq.trans ?_ hs
  change _ = cupValue a p (q + 1) (p + q + 1) (singularChainBoundary X (p + q + 2) w) ψ θ
  rw [hw, cupValue_apply, cupValue_apply, cupValue_apply, map_sub]

end FarTopology.Rank

end
