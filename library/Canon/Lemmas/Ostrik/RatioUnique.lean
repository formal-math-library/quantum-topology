/-
The numbers on the edges of a diagram with loop value the negated eigenvalue are unique.
-/
import Canon.Lemmas.Graph.EdgePotential
import Canon.Lemmas.Graph.PositiveEigenvector

/-!
# The edge numbers of a loopless graph below norm two

Let `G` be symmetric adjacency numbers without loops, connected, with a positive eigenvector of
eigenvalue `d < 2`. Numbers `r` on the edges that multiply to `1` with those of the opposite
edges and add up to `-d` at every vertex are the ratios of an eigenvector of eigenvalue `-d`,
which is unique up to a scalar; so they are unique.

* `TensorCat.Ostrik.exists_ratio_eigenvector`: the eigenvector of a family of edge numbers.
* `TensorCat.Ostrik.ratio_unique`: two such families agree on the edges.
-/

open SmallNormGraph

namespace TensorCat.Ostrik

variable {I : Type*} [Fintype I] {G : I → I → ℕ} {v : I → ℝ} {d : ℝ}
  (symm : ∀ i j, G i j = G j i) (conn : (support G).Connected) (hv : ∀ i, 0 < v i)
  (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) (hd : d < 2) (loopless : ∀ i, G i i = 0)

include symm conn hv hGv hd loopless in
/-- Edge numbers are the ratios of a nowhere-zero eigenvector of the negated eigenvalue. -/
theorem exists_ratio_eigenvector {r : I → I → ℂ} (hr : ∀ i j, G i j = 1 → r i j * r j i = 1)
    (hsum : ∀ i, ∑ j, (G i j : ℂ) * r i j = -(d : ℂ)) :
    ∃ μ : I → ℂ, (∀ i, μ i ≠ 0) ∧ (∀ i, ∑ j, (G i j : ℂ) * μ j = -(d : ℂ) * μ i) ∧
      ∀ i j, G i j ≠ 0 → r i j = μ j / μ i := by
  have hle := PositiveEigenvector.adj_le_one symm conn hv hGv hd
  have hone : ∀ i j, (support G).Adj i j → G i j = 1 := fun i j h =>
    Nat.le_antisymm (hle i j)
      (Nat.one_le_iff_ne_zero.2 ((support_adj_iff symm loopless).1 h))
  obtain ⟨μ, hμ0, hμ⟩ := (PositiveEigenvector.support_isTree symm conn hv hGv hd).exists_potential
    r fun i j h => hr i j (hone i j h)
  have hμ' : ∀ i j, G i j ≠ 0 → r i j = μ j / μ i := fun i j h =>
    hμ i j ((support_adj_iff symm loopless).2 h)
  refine ⟨μ, hμ0, fun i => ?_, hμ'⟩
  rw [← hsum i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G i j = 0
  · simp [h]
  · rw [hμ' i j h, mul_assoc, div_mul_cancel₀ _ (hμ0 i)]

include symm conn hv hGv hd loopless in
/-- **The edge numbers are unique.** -/
theorem ratio_unique {r r' : I → I → ℂ} (hr : ∀ i j, G i j = 1 → r i j * r j i = 1)
    (hsum : ∀ i, ∑ j, (G i j : ℂ) * r i j = -(d : ℂ))
    (hr' : ∀ i j, G i j = 1 → r' i j * r' j i = 1)
    (hsum' : ∀ i, ∑ j, (G i j : ℂ) * r' i j = -(d : ℂ)) {i j : I} (h : G i j ≠ 0) :
    r i j = r' i j := by
  obtain ⟨μ, hμ0, hμ, hrμ⟩ := exists_ratio_eigenvector symm conn hv hGv hd loopless hr hsum
  obtain ⟨μ', hμ'0, hμ', hrμ'⟩ := exists_ratio_eigenvector symm conn hv hGv hd loopless hr' hsum'
  have hne : μ ≠ 0 := fun e => hμ0 i (congrFun e i)
  obtain ⟨c, rfl⟩ := PositiveEigenvector.neg_eigenvector_unique symm conn hv hGv hμ hne hμ'
  have hc : c ≠ 0 := fun e => hμ'0 i (by simp [e])
  rw [hrμ i j h, hrμ' i j h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hc]

end TensorCat.Ostrik
