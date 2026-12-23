/-
A cluster algebra with two isolated labels.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.PointValue
import Mathlib.Tactic.FinCases

/-!
# Two isolated labels

Without coefficients and with zero exchange matrix the mutations are `x ↦ 2 / x`. With two labels
the element `2 / (x y)` is a Laurent polynomial in the cluster and in the clusters one mutation
away, but not in the cluster two mutations away, where it is half the product of the variables.

## Main results

* `StatementNotions.isolatedElement_mem_laurentRing`: the element is Laurent in the neighbours.
* `StatementNotions.isolatedElement_notMem_laurentRing`: it is not Laurent two steps away.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F]

/-- The element `2 / (x y)` of a seed with two variables. -/
def isolatedElement (S : SemifieldSeed P F (Fin 2)) : F := 2 / (S.x 0 * S.x 1)

/-- It is a Laurent polynomial in the cluster. -/
theorem isolatedElement_mem (S : SemifieldSeed P F (Fin 2)) :
    isolatedElement S ∈ S.laurentRing := by
  rw [isolatedElement, div_eq_mul_inv, mul_inv]
  exact mul_mem (ofNat_mem S.laurentRing 2) (mul_mem (Algebra.subset_adjoin (.inr ⟨0, rfl⟩))
    (Algebra.subset_adjoin (.inr ⟨1, rfl⟩)))

variable [Subsingleton P]

/-- The exchange relation without coefficients. -/
theorem mutate_x_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SemifieldSeed P F ι) (k : ι) :
    (S.mutate k).x k * S.x k =
      ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat := by
  have h : ∀ p : P, (SemifieldSeed.coeff p : F) = 1 := fun p => by
    rw [Subsingleton.elim p 1, map_one]
  rw [show (S.mutate k).x k = S.exchangeVariable k from Function.update_self _ _ _,
    SemifieldSeed.exchangeVariable, h, h, one_mul, one_mul,
    div_mul_cancel₀ _ (S.algebraicIndependent.ne_zero k)]

/-- With zero exchange matrix and no coefficients a mutation replaces `x` by `2 / x`. -/
theorem mutate_x_isolated {ι : Type*} [Fintype ι] [DecidableEq ι] {S : SemifieldSeed P F ι}
    (hB : S.B = 0) (k : ι) : (S.mutate k).x k = 2 / S.x k := by
  rw [eq_div_iff (S.algebraicIndependent.ne_zero k), mutate_x_mul]
  simp [hB, one_add_one_eq_two]

/-- The element is a Laurent polynomial in the clusters one mutation away. -/
theorem isolatedElement_mem_laurentRing {S : SemifieldSeed P F (Fin 2)} (hB : S.B = 0)
    (k : Fin 2) : isolatedElement S ∈ (S.mutate k).laurentRing := by
  have hk := mutate_x_isolated hB k
  have hne : ∀ i, i ≠ k → (S.mutate k).x i = S.x i := fun i hi => by
    simp [SemifieldSeed.mutate, Function.update_of_ne hi]
  have h : isolatedElement S = (S.mutate k).x k * ((S.mutate k).x (k + 1))⁻¹ := by
    rw [hk, hne (k + 1) (by fin_cases k <;> decide), isolatedElement]
    fin_cases k
    · simp [div_eq_mul_inv, mul_assoc, mul_comm]
    · simp [div_eq_mul_inv, mul_assoc]
  rw [h]
  exact mul_mem (Algebra.subset_adjoin (.inl ⟨k, rfl⟩)) (Algebra.subset_adjoin (.inr ⟨k + 1, rfl⟩))

/-- **The element is not a Laurent polynomial two mutations away.** -/
theorem isolatedElement_notMem_laurentRing {S : SemifieldSeed P F (Fin 2)} (hB : S.B = 0) :
    isolatedElement S ∉ ((S.mutate 0).mutate 1).laurentRing := by
  set T := (S.mutate 0).mutate 1 with hT
  have h0 : T.x 0 = 2 / S.x 0 := by
    rw [← mutate_x_isolated hB]
    simp [hT, SemifieldSeed.mutate]
  have h1 : T.x 1 = 2 / S.x 1 := by
    have hB' : (S.mutate 0).B = 0 := by
      ext i j
      simp [SemifieldSeed.mutate, hB, matrixMutation]
    rw [hT, mutate_x_isolated hB']
    simp [SemifieldSeed.mutate]
  intro h
  obtain ⟨n, hn⟩ := HasPointValue.of_mem_laurentRing h
  have hx := fun i => HasPointValue.x T (fun _ => 1) i
  have h2 : HasPointValue T (fun _ => 1) (isolatedElement S * 2) 1 := by
    have : isolatedElement S * 2 = T.x 0 * T.x 1 := by
      rw [h0, h1, isolatedElement]
      ring
    rw [this]
    simpa using (hx 0).mul (hx 1)
  have h3 : HasPointValue T (fun _ => 1) (isolatedElement S * 2) (n * 2) := by
    rw [mul_two, mul_two]
    exact hn.add hn
  have h4 : (n * 2 : ℤ) = 1 := by exact_mod_cast h3.unique h2
  omega

end StatementNotions
