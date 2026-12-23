/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Dependence
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry

/-!
# The rank of the pairing is at most the second Betti number

On a compact four-manifold more twisted cocycles than the second Betti number satisfy a relation
modulo coboundaries. By Stokes' formula the rows of the intersection pairing of as many relative
cocycles are dependent.

## Main results

* `FarTopology.Rho.not_rowsIndependent_of_rank_le`
-/

open CategoryTheory AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

/-- The rows of the pairing of more relative cocycles than the second Betti number are
dependent. -/
theorem not_rowsIndependent_of_rank_le {W : Type} [MetricSpace W] [CompactSpace W] {Γ : Type}
    [Group Γ] {a : singularCochain W Γ 1} {z : singularChain W 4} {D : ℕ}
    (hW : IsTopologicalManifold 4 W) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    {S : Set W} (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
    (hD : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) ≤ D)
    (x : Fin (D + 1) → equivariantCocycles a S) :
    ¬RowsIndependent (cocyclePairing a z S) x := fun hx => by
  obtain ⟨c, hc, w, hw⟩ := Rank.exists_relation_of_rank_lt hW hΓ ha hD
    (fun j => (x j).1) fun j => (x j).2.2
  refine hc (funext fun j => ?_)
  have h0 : (fun j => adjointElement (c j)) = 0 := hx _ fun y => ?_
  · simpa using congrArg adjointElement (congrFun h0 j)
  have hsym : ∀ j, adjointElement (c j) * cocyclePairing a z S (x j) y =
      adjointElement (equivariantPairing a z y.1 (x j).1 * c j) := fun j => by
    rw [adjointElement_mul]
    exact congrArg _ (equivariantPairing_symm ha hz (x j).2 y.2)
  simp only [hsym]
  rw [show (∑ j, adjointElement (equivariantPairing a z y.1 (x j).1 * c j)) =
    adjointElement (∑ j, equivariantPairing a z y.1 (x j).1 * c j) from
      (map_sum adjointAddHom _ _).symm]
  have h1 : ∑ j, equivariantPairing a z y.1 (x j).1 * c j = 0 := by
    rw [← cupValue_coboundary_eq_zero ha hz y.2 w, hw, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← equivariantPairing_eq_cupValue]
    rfl
  rw [h1, adjointElement_zero]

end FarTopology.Rho

end
