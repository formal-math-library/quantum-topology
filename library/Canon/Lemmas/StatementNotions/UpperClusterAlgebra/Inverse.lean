/-
Inverses of cluster variables.
-/
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.PointValue

/-!
# Inverses of cluster variables

Where the cluster of the mutated seed has the values `1`, with all coefficients `1`, the old cluster
variable has the value `2`, by the exchange relation. So its inverse is not a Laurent polynomial in
the new cluster.

## Main result

* `StatementNotions.inv_x_notMem_laurentRing`: the inverse of `x k` is not Laurent in the cluster of
  the mutation at `k`.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The elements of the semifield have the value `1`. -/
theorem HasPointValue.coeff (S : SemifieldSeed P F ι) (c : ι → ℚ) (p : P) :
    HasPointValue S c (SemifieldSeed.coeff p) 1 :=
  ⟨MvPolynomial.C (MonoidAlgebra.of ℤ P p), 1, by simp [SemifieldSeed.coeff], by simp,
    by simp [pointEval]⟩

/-- Where all variables are `1`, so are their monomials. -/
theorem HasPointValue.prod_pow [Fintype ι] (S : SemifieldSeed P F ι) (e : ι → ℕ) :
    HasPointValue S (fun _ => 1) (∏ i, S.x i ^ e i) 1 :=
  ⟨∏ i, MvPolynomial.X i ^ e i, 1, by simp [map_prod], by simp, by simp [pointEval, map_prod]⟩

variable [Fintype ι] [DecidableEq ι]

/-- The old cluster variable has the value `2` where the new cluster has the values `1`. -/
theorem hasPointValue_x_mutate (S : SemifieldSeed P F ι) (k : ι) :
    HasPointValue (S.mutate k) (fun _ => 1) (S.x k) 2 := by
  have hx : ∀ e : ι → ℕ, e k = 0 → ∏ i, S.x i ^ e i = ∏ i, (S.mutate k).x i ^ e i := fun e he =>
    Finset.prod_congr rfl fun i _ => by
      rcases eq_or_ne i k with rfl | hi
      · rw [he, pow_zero, pow_zero]
      · simp [SemifieldSeed.mutate, Function.update_of_ne hi]
  have hk : S.exchangeVariable k = (S.mutate k).x k := by simp [SemifieldSeed.mutate]
  rw [S.x_eq_div k, hx _ (by simp [S.B_self]), hx _ (by simp [S.B_self]), hk]
  have h := (((HasPointValue.coeff (S.mutate k) (fun _ => 1) (S.y k)).mul (.prod_pow _
    fun i => (S.B i k).toNat)).add (.prod_pow _ fun i => (-S.B i k).toNat)).div
    ((HasPointValue.coeff (S.mutate k) (fun _ => 1) (S.y k + 1)).mul (.x _ _ k)) (by norm_num)
  norm_num at h
  exact h

/-- **The inverse of a cluster variable is not a Laurent polynomial after the mutation.** -/
theorem inv_x_notMem_laurentRing (S : SemifieldSeed P F ι) (k : ι) :
    (S.x k)⁻¹ ∉ (S.mutate k).laurentRing := by
  intro h
  obtain ⟨n, hn⟩ := HasPointValue.of_mem_laurentRing h
  have h2 := hn.unique ((hasPointValue_x_mutate S k).inv two_ne_zero)
  have h3 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℚ) = 1 := by rw [h2]; norm_num
    exact_mod_cast this
  omega

end StatementNotions
