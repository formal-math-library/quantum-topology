/-
The cluster algebra of the Markov quiver.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.PointValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Markov quiver

The once-punctured torus has the quiver with three vertices and two arrows from each to the next.
Without coefficients its exchange relations are `x x' = y² + z²`, in every seed, and
`(x² + y² + z²) / (x y z)` is the same element for every seed. So this element is a Laurent
polynomial in each cluster. It is no element of the cluster algebra: where a cluster has the values
`2, 2, 2` all cluster variables have even values, and this element has the value `3 / 2`.

## Main results

* `StatementNotions.markovElement_mem_laurentRing`: the element is Laurent in every seed.
* `StatementNotions.markovElement_notMem_clusterAlgebra`: it is not in the cluster algebra.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra

/-- The exchange matrix of the Markov quiver. -/
def markovMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, -2; -2, 0, 2; 2, -2, 0]

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F]

/-- The element `(x² + y² + z²) / (x y z)` of a seed with three variables. -/
def markovElement (S : SemifieldSeed P F (Fin 3)) : F :=
  (S.x 0 ^ 2 + S.x 1 ^ 2 + S.x 2 ^ 2) / (S.x 0 * S.x 1 * S.x 2)

/-- The element of a seed is a Laurent polynomial in its cluster. -/
theorem markovElement_mem (S : SemifieldSeed P F (Fin 3)) : markovElement S ∈ S.laurentRing := by
  have h : ∀ i, S.x i ∈ S.laurentRing ∧ (S.x i)⁻¹ ∈ S.laurentRing := fun i =>
    ⟨Algebra.subset_adjoin (.inl ⟨i, rfl⟩), Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
  rw [markovElement, div_eq_mul_inv, mul_inv, mul_inv]
  exact mul_mem (add_mem (add_mem (pow_mem (h 0).1 2) (pow_mem (h 1).1 2)) (pow_mem (h 2).1 2))
    (mul_mem (mul_mem (h 0).2 (h 1).2) (h 2).2)

/-- Every mutation changes the sign of the matrix. -/
theorem matrixMutation_markovMatrix (k : Fin 3) :
    matrixMutation id markovMatrix k = -markovMatrix ∧
      matrixMutation id (-markovMatrix) k = markovMatrix := by
  fin_cases k <;> decide

variable [Subsingleton P]

/-- The exchange relation `x x' = y² + z²`. -/
theorem mutate_x_markov {S : SemifieldSeed P F (Fin 3)}
    (hB : S.B = markovMatrix ∨ S.B = -markovMatrix) (k : Fin 3) :
    (S.mutate k).x k = (S.x (k + 1) ^ 2 + S.x (k + 2) ^ 2) / S.x k := by
  have h1 : ∀ p : P, (SemifieldSeed.coeff p : F) = 1 := fun p => by
    rw [Subsingleton.elim p 1, map_one]
  simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable, h1,
    one_mul]
  rcases hB with hB | hB <;> fin_cases k <;>
    simp [hB, markovMatrix, Fin.prod_univ_three, add_comm]

/-- A seed reached from one of the Markov quiver has its matrix up to sign, and the same element. -/
theorem markov_of_reachable {S T : SemifieldSeed P F (Fin 3)} (hB : S.B = markovMatrix)
    (h : S.Reachable T) :
    (T.B = markovMatrix ∨ T.B = -markovMatrix) ∧ markovElement T = markovElement S := by
  induction h with
  | refl => exact ⟨.inl hB, rfl⟩
  | @tail T U _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨hT, he⟩ := ih
    refine ⟨?_, he ▸ ?_⟩
    · rcases hT with hT | hT
      · exact .inr (by simp [SemifieldSeed.mutate, hT, (matrixMutation_markovMatrix k).1])
      · exact .inl (by simp [SemifieldSeed.mutate, hT, (matrixMutation_markovMatrix k).2])
    · have hx : ∀ i, T.x i ≠ 0 := fun i => T.algebraicIndependent.ne_zero i
      have hx' : (T.mutate k).x k ≠ 0 := (T.mutate k).algebraicIndependent.ne_zero k
      have hk := mutate_x_markov hT k
      have hne : ∀ i, i ≠ k → (T.mutate k).x i = T.x i := fun i hi => by
        simp [SemifieldSeed.mutate, Function.update_of_ne hi]
      rw [hk] at hx'
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      fin_cases k
      · simp only [markovElement, hne 1 (by decide), hne 2 (by decide)]
        simp only [Fin.zero_eta, Fin.isValue, zero_add] at hk hx' ⊢
        rw [hk]
        have h3 := (div_ne_zero_iff.1 hx').1
        field_simp
        ring
      · simp only [markovElement, hne 0 (by decide), hne 2 (by decide)]
        simp only [Fin.mk_one, Fin.isValue, Fin.reduceAdd] at hk hx' ⊢
        rw [hk]
        have h3 := (div_ne_zero_iff.1 hx').1
        field_simp
        ring
      · simp only [markovElement, hne 0 (by decide), hne 1 (by decide)]
        simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at hk hx' ⊢
        rw [hk]
        have h3 := (div_ne_zero_iff.1 hx').1
        field_simp
        ring

/-- **The element of the Markov quiver is a Laurent polynomial in every cluster.** -/
theorem markovElement_mem_laurentRing {S T : SemifieldSeed P F (Fin 3)} (hB : S.B = markovMatrix)
    (h : S.Reachable T) : markovElement S ∈ T.laurentRing :=
  (markov_of_reachable hB h).2 ▸ markovElement_mem T

/-- Where the cluster of a Markov quiver has the values `2, 2, 2`, the cluster of every seed has the
values `2 a, 2 b, 2 c` for a solution `(a, b, c)` of the Markov equation in positive integers. -/
theorem exists_markov_triple {S T : SemifieldSeed P F (Fin 3)} (hB : S.B = markovMatrix)
    (h : S.Reachable T) : ∃ v : Fin 3 → ℤ, (∀ i, 0 < v i) ∧
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 3 * (v 0 * v 1 * v 2) ∧
      ∀ i, HasPointValue S (fun _ => 2) (T.x i) (2 * v i) := by
  induction h with
  | refl => exact ⟨fun _ => 1, fun _ => one_pos, by norm_num, fun i => by
      simpa using HasPointValue.x S (fun _ => 2) i⟩
  | @tail T U hT hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨v, hpos, hv, hval⟩ := ih
    have hk := mutate_x_markov (markov_of_reachable hB hT).1 k
    have hne : ∀ i, i ≠ k → (T.mutate k).x i = T.x i := fun i hi => by
      simp [SemifieldSeed.mutate, Function.update_of_ne hi]
    have hcyc : v k ^ 2 + v (k + 1) ^ 2 + v (k + 2) ^ 2 = 3 * (v k * v (k + 1) * v (k + 2)) := by
      fin_cases k
      · exact hv
      · change v 1 ^ 2 + v 2 ^ 2 + v 0 ^ 2 = 3 * (v 1 * v 2 * v 0)
        linear_combination hv
      · change v 2 ^ 2 + v 0 ^ 2 + v 1 ^ 2 = 3 * (v 2 * v 0 * v 1)
        linear_combination hv
    set w : ℤ := 3 * (v (k + 1) * v (k + 2)) - v k with hw
    have hprod : w * v k = v (k + 1) ^ 2 + v (k + 2) ^ 2 := by
      rw [hw]
      linear_combination -hcyc
    have hwpos : 0 < w := by
      have h1 := hpos (k + 1)
      have h2 := hpos (k + 2)
      by_contra! h
      have h3 : 0 < w * v k := hprod ▸ by positivity
      exact absurd h3 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h (hpos k).le))
    refine ⟨Function.update v k w, fun i => ?_, ?_, fun i => ?_⟩
    · rcases eq_or_ne i k with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hpos i
    · have hnew : w ^ 2 + v (k + 1) ^ 2 + v (k + 2) ^ 2 = 3 * (w * v (k + 1) * v (k + 2)) := by
        linear_combination -hprod + w * hw
      fin_cases k
      · simpa [Function.update_of_ne] using hnew
      · change w ^ 2 + v 2 ^ 2 + v 0 ^ 2 = 3 * (w * v 2 * v 0) at hnew
        simp only [Function.update, Fin.mk_one, Fin.isValue]
        simp
        linear_combination hnew
      · change w ^ 2 + v 0 ^ 2 + v 1 ^ 2 = 3 * (w * v 0 * v 1) at hnew
        simp [Function.update]
        linear_combination hnew
    · rcases eq_or_ne i k with rfl | hi
      · rw [Function.update_self, hk]
        have hvi : (v i : ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
        have h := (((hval (i + 1)).mul (hval (i + 1))).add ((hval (i + 2)).mul (hval (i + 2)))).div
          (hval i) (mul_ne_zero two_ne_zero hvi)
        have hprod' : (w : ℚ) * v i = v (i + 1) ^ 2 + v (i + 2) ^ 2 := by exact_mod_cast hprod
        rw [← pow_two, ← pow_two] at h
        convert h using 1
        rw [eq_div_iff (mul_ne_zero two_ne_zero hvi)]
        linear_combination 4 * hprod'
      · rw [Function.update_of_ne hi, hne i hi]
        exact hval i

/-- **The element of the Markov quiver is not in the cluster algebra.** -/
theorem markovElement_notMem_clusterAlgebra {S : SemifieldSeed P F (Fin 3)}
    (hB : S.B = markovMatrix) : markovElement S ∉ S.clusterAlgebra := by
  intro h
  obtain ⟨n, hn⟩ := HasPointValue.of_mem_clusterAlgebra (c := fun _ => 2) (fun z hz => by
    obtain ⟨T, hT, i, rfl⟩ := SemifieldSeed.mem_clusterVariables.1 hz
    obtain ⟨v, -, -, hv⟩ := exists_markov_triple hB hT
    exact ⟨2 * v i, by simpa using hv i⟩) h
  have hx := fun i => HasPointValue.x S (fun _ => 2) i
  have h32 := ((((hx 0).mul (hx 0)).add ((hx 1).mul (hx 1))).add ((hx 2).mul (hx 2))).div
    (((hx 0).mul (hx 1)).mul (hx 2)) (by norm_num)
  rw [← pow_two, ← pow_two, ← pow_two] at h32
  have := hn.unique h32
  norm_num at this
  have h2 : (2 * n : ℤ) = 3 := by
    have : (2 * n : ℚ) = 3 := by rw [this]; norm_num
    exact_mod_cast this
  omega

end StatementNotions
