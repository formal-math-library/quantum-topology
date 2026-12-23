/-
The two directions of a loop; weighted degrees of products and sums.
-/
import Canon.Lemmas.Virtual.Arrow.LoopSides
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The directions of a loop and weighted degrees

A loop is met twice among the cycles of two involutions, once for each direction, with opposite
sums.  The weighted total degree is subadditive on products and sums of polynomials.

## Main results

* `Virtual.Arrow.sum_cycleSet_apply`: the two directions carry opposite sums.
* `Virtual.Arrow.weightedTotalDegree_prod_le`, `Virtual.Arrow.weightedTotalDegree_sum_le`: the
  degree of products and sums.
-/

open Finset MvPolynomial

namespace Virtual.Arrow

variable {H : Type*} [Fintype H] [DecidableEq H] {α δ : Equiv.Perm H}

/-- The two directions of a loop carry opposite sums. -/
theorem sum_cycleSet_apply (hα : ∀ x, α (α x) = x) (hδ : ∀ x, δ (δ x) = x) {w : H → ℤ}
    (hw : ∀ x, w (δ x) = -w x) (z : H) :
    ∑ x ∈ cycleSet (δ * α) (α z), w (α x) = -∑ x ∈ cycleSet (δ * α) z, w (α x) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun v _ => (δ * α)⁻¹ (α v)) (fun u _ => α ((δ * α) u)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_cycleSet] at hv ⊢
    refine Equiv.Perm.sameCycle_apply_right.1 ?_
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    rwa [← sameCycle_apply_iff hα hδ, hα]
  · intro u hu
    rw [mem_cycleSet] at hu ⊢
    exact (sameCycle_apply_iff hα hδ z _).2 (Equiv.Perm.sameCycle_apply_right.2 hu)
  · intro v _
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hα]
  · intro u _
    simp only [hα, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  · intro v _
    rw [inv_loop_apply hα hδ, hα, hw, neg_neg]

/-- The weighted degree of a product of two polynomials is at most the sum of their degrees. -/
theorem weightedTotalDegree_mul_le {σ S : Type*} [CommSemiring S] (wt : σ → ℕ)
    (p q : MvPolynomial σ S) :
    weightedTotalDegree wt (p * q) ≤ weightedTotalDegree wt p + weightedTotalDegree wt q := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (le_weightedTotalDegree wt ha) (le_weightedTotalDegree wt hb)

/-- The constants have weighted degree zero. -/
theorem weightedTotalDegree_C {σ S : Type*} [CommSemiring S] (wt : σ → ℕ) (a : S) :
    weightedTotalDegree wt (C a : MvPolynomial σ S) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => ?_)
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · rw [← h, map_zero]
  · exact absurd rfl hd

/-- A product has at most the sum of the weighted degrees. -/
theorem weightedTotalDegree_prod_le {ι σ S : Type*} [CommSemiring S] (wt : σ → ℕ) (s : Finset ι)
    (p : ι → MvPolynomial σ S) :
    weightedTotalDegree wt (∏ i ∈ s, p i) ≤ ∑ i ∈ s, weightedTotalDegree wt (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← C_1, weightedTotalDegree_C]; exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (weightedTotalDegree_mul_le wt _ _).trans (Nat.add_le_add_left ih _)

/-- A sum has at most the largest weighted degree of its terms. -/
theorem weightedTotalDegree_sum_le {ι σ S : Type*} [CommSemiring S] (wt : σ → ℕ) (s : Finset ι)
    (p : ι → MvPolynomial σ S) {b : ℕ} (h : ∀ i ∈ s, weightedTotalDegree wt (p i) ≤ b) :
    weightedTotalDegree wt (∑ i ∈ s, p i) ≤ b := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hd)
  exact (le_weightedTotalDegree wt hd').trans (h i hi)

end Virtual.Arrow
