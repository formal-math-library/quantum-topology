/-
The product of the differences in orthogonal coordinates of the Cartan subalgebra of `sl_n`.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.LieSuper.SlTrace.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The Weyl denominator on the Cartan subalgebra in orthogonal coordinates

The diagonal matrices `h_j = diag (1, …, 1, -(j + 1), 0, …)` are orthogonal for the trace form,
of squared lengths `(j + 1) (j + 2)`.  In the coordinates of one such basis for each colour the
product over the colours of the products of the differences is killed by every product of
symmetric homogeneous operators of positive total degree.

## Main definitions and results

* `MvPolynomial.cartanVector`, `MvPolynomial.cartanDual`
* `MvPolynomial.cartanPullback`, `MvPolynomial.cartanOperator`
* `MvPolynomial.diffOperator_vandermondeProd_eq_zero`, `MvPolynomial.weylDenominator`
* `MvPolynomial.diffOperator_prod_cartanOperator_weylDenominator`
-/

noncomputable section

open Finset SlTrace

namespace MvPolynomial

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- Exchanging two variables changes the sign of the product of the differences. -/
theorem rename_swap_vandermondeProd {i j : Fin n} (h : i ≠ j) :
    rename (Equiv.swap i j) (vandermondeProd n K) = -vandermondeProd n K := by
  have hm : (rename (Equiv.swap i j) : MvPolynomial (Fin n) K →ₐ[K] _).mapMatrix
      (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) K)) =
        (Matrix.vandermonde X).submatrix (Equiv.swap i j) id := by
    ext a b : 1
    simp [Matrix.vandermonde_apply]
  rw [vandermondeProd_eq_prod_Ioi, ← Matrix.det_vandermonde, AlgHom.map_det, hm,
    Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp

/-- **A symmetric homogeneous operator of positive degree kills the product of the differences.** -/
theorem diffOperator_vandermondeProd_eq_zero {U : MvPolynomial (Fin n) K} {k : ℕ}
    (hs : U.IsSymmetric) (hU : U.IsHomogeneous k) (hk : k ≠ 0) :
    diffOperator U (vandermondeProd n K) = 0 := by
  have hdeg : ∀ e, (diffOperator U (vandermondeProd n K)).coeff e ≠ 0 →
      e.degree + k = (orderedPairs n).card := fun e he => by
    obtain ⟨e', he', hd⟩ := exists_coeff_ne_zero_of_diffOperator hU he
    rw [← hd, ← isHomogeneous_vandermondeProd he', Finsupp.degree_eq_weight_one]
    rfl
  by_cases hg : (orderedPairs n).card < k
  · refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_zero]
    by_contra he
    have := hdeg e he
    omega
  refine eq_zero_of_antisymmetric_of_degree_lt (k := (orderedPairs n).card - k) (fun i j h => ?_)
    (fun e he => ?_) (by omega)
  · rw [rename_diffOperator, hs, rename_swap_vandermondeProd h, map_neg]
  · have h1 := hdeg e he
    rw [Finsupp.degree_eq_weight_one] at h1
    simp only [Pi.one_def] at h1 ⊢
    omega

/-- The sum of the derivatives kills the product of the differences. -/
theorem diffOperator_sum_X_vandermondeProd :
    diffOperator (∑ i, X i) (vandermondeProd n K) = 0 :=
  diffOperator_vandermondeProd_eq_zero (k := 1) (fun w => by
      simp only [map_sum, rename_X]
      exact Fintype.sum_equiv w _ _ fun i => rfl)
    (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X K i) one_ne_zero

/-- The `i`-th entry of `h_j = diag (1, …, 1, -(j + 1), 0, …)`. -/
def cartanVector (K : Type*) [Field K] {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : K :=
  if (i : ℕ) ≤ j then 1 else if (i : ℕ) = j + 1 then -((j : ℕ) + 1) else 0

/-- The `i`-th entry of `h_j` divided by its squared length. -/
def cartanDual (K : Type*) [Field K] {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : K :=
  cartanVector K i j / (((j : ℕ) + 1) * ((j : ℕ) + 2) : ℕ)

omit [CharZero K] in
/-- The value of a dual entry. -/
theorem cartanDual_mul (i k : Fin n) (j : Fin (n - 1)) :
    cartanDual K i j * cartanVector K k j =
      cartanVector K i j * cartanVector K k j / (((j : ℕ) + 1) * ((j : ℕ) + 2) : ℕ) :=
  div_mul_eq_mul_div _ _ _

/-- **The vectors `h_j` and their duals resolve the projection to trace zero.** -/
theorem sum_cartanDual_mul (i k : Fin n) :
    ∑ j, cartanDual K i j * cartanVector K k j = (if i = k then 1 else 0) - (n : K)⁻¹ := by
  set f : ℕ → ℕ → ℕ → K := fun a b j =>
    (if a ≤ j then 1 else if a = j + 1 then -((j : K) + 1) else 0) *
      (if b ≤ j then 1 else if b = j + 1 then -((j : K) + 1) else 0) / ((j + 1) * (j + 2) : ℕ)
  have key : ∀ m a b, a ≤ m → b ≤ m → ∑ j ∈ range m, f a b j =
      (if a = b then 1 else 0) - ((m + 1 : ℕ) : K)⁻¹ := by
    intro m
    induction m with
    | zero =>
      intro a b ha hb
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      simp
    | succ m ih =>
      intro a b ha hb
      rw [sum_range_succ]
      have h1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have h2 : ((m : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hlast : ∀ a, a = m + 1 → ∀ j ∈ range m, ∀ b, f a b j = 0 ∧ f b a j = 0 := by
        rintro _ rfl j hj b
        rw [mem_range] at hj
        simp only [f, show ¬(m + 1 ≤ j) by omega, show m + 1 ≠ j + 1 by omega, if_false, zero_mul,
          mul_zero, zero_div, and_self]
      rcases Nat.lt_or_eq_of_le ha with ha' | ha' <;> rcases Nat.lt_or_eq_of_le hb with hb' | hb'
      · rw [ih a b (by omega) (by omega)]
        simp only [f, show a ≤ m by omega, show b ≤ m by omega, if_true]
        push_cast
        rw [show (m : K) + 1 + 1 = m + 2 by ring]
        field_simp
        ring
      · rw [sum_eq_zero fun j hj => (hlast b hb' j hj a).2, if_neg (by omega)]
        subst hb'
        simp only [f, show a ≤ m by omega, show ¬(m + 1 ≤ m) by omega, if_true, if_false]
        push_cast
        rw [show (m : K) + 1 + 1 = m + 2 by ring]
        field_simp
        ring
      · rw [sum_eq_zero fun j hj => (hlast a ha' j hj b).1, if_neg (by omega)]
        subst ha'
        simp only [f, show b ≤ m by omega, show ¬(m + 1 ≤ m) by omega, if_true, if_false]
        push_cast
        rw [show (m : K) + 1 + 1 = m + 2 by ring]
        field_simp
        ring
      · rw [sum_eq_zero fun j hj => (hlast a ha' j hj b).1, if_pos (by omega)]
        subst ha' hb'
        simp only [f, show ¬(m + 1 ≤ m) by omega, if_true, if_false]
        push_cast
        rw [show (m : K) + 1 + 1 = m + 2 by ring]
        field_simp
        ring
  have hn : n - 1 + 1 = n := by have := i.pos; omega
  have h := key (n - 1) (i : ℕ) (k : ℕ) (by omega) (by omega)
  rw [hn, ← Fin.sum_univ_eq_sum_range] at h
  simp only [cartanDual_mul, ← Fin.ext_iff] at h ⊢
  exact h

/-- The substitution of the coordinates of the colour `x` for the diagonal entries. -/
def cartanPullback (x : ι) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (ι × Fin (n - 1)) K :=
  linearSubstitution fun i p => if p.1 = x then cartanVector K i p.2 else 0

/-- The substitution of the dual coordinates of the colour `x` for the diagonal derivatives. -/
def cartanOperator (x : ι) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (ι × Fin (n - 1)) K :=
  linearSubstitution fun i p => if p.1 = x then cartanDual K i p.2 else 0

/-- The operators in the coordinates of a colour on a pullback of a polynomial that the sum of
the derivatives kills. -/
theorem diffOperator_cartanOperator_cartanPullback (x : ι) (U : MvPolynomial (Fin n) K)
    {P : MvPolynomial (Fin n) K} (hP : diffOperator (∑ k, X k) P = 0) :
    diffOperator (cartanOperator x U) (cartanPullback x P) =
      cartanPullback x (diffOperator U P) := by
  rw [cartanOperator, cartanPullback, diffOperator_linearSubstitution]
  congr 1
  have hM : (fun i k : Fin n => ∑ p : ι × Fin (n - 1),
      (if p.1 = x then cartanDual K i p.2 else 0) * (if p.1 = x then cartanVector K k p.2 else 0)) =
        fun i k => (if i = k then 1 else 0) + -(n : K)⁻¹ := by
    funext i k
    rw [Fintype.sum_prod_type, sum_eq_single x (fun y _ hy => by simp [hy]) (by simp),
      ← sub_eq_add_neg, ← sum_cartanDual_mul]
    simp
  rw [hM]
  exact diffOperator_linearSubstitution_add _ U P hP

/-- The product over the colours of the Weyl denominators in orthogonal coordinates. -/
def weylDenominator (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    MvPolynomial (ι × Fin (n - 1)) K :=
  ∏ x, cartanPullback x (vandermondeProd n K)

omit [CharZero K] in
/-- The Weyl denominator is homogeneous. -/
theorem isHomogeneous_weylDenominator :
    (weylDenominator K ι n).IsHomogeneous (Fintype.card ι * (orderedPairs n).card) := by
  rw [← card_univ, ← smul_eq_mul, ← sum_const]
  refine IsHomogeneous.prod _ _ _ fun x _ => ?_
  have h := (isHomogeneous_vandermondeProd (K := K) (n := n)).aeval
    (fun i : Fin n => ∑ p : ι × Fin (n - 1),
      C (if p.1 = x then cartanVector K i p.2 else 0) * X p) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun p _ => by
      simpa using (isHomogeneous_C (ι × Fin (n - 1)) _).mul (isHomogeneous_X K p)
  rw [one_mul] at h
  exact h

/-- The Weyl denominator is not zero. -/
theorem weylDenominator_ne_zero : weylDenominator K ι n ≠ 0 := by
  refine prod_ne_zero_iff.2 fun x _ => ?_
  rw [vandermondeProd_eq_prod_Ioi, map_prod]
  refine prod_ne_zero_iff.2 fun i _ => ?_
  rw [map_prod]
  refine prod_ne_zero_iff.2 fun k hk h => ?_
  have h' := congrArg (eval fun p : ι × Fin (n - 1) => cartanDual K i p.2) h
  have hik : i ≠ k := (mem_Ioi.1 hk).ne
  have hval : ∀ l : Fin n, eval (fun p : ι × Fin (n - 1) => cartanDual K i p.2)
      (cartanPullback x (X l)) = ∑ j, cartanDual K i j * cartanVector K l j := fun l => by
    rw [cartanPullback, linearSubstitution, aeval_X, map_sum, Fintype.sum_prod_type,
      sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp [mul_comm]
  rw [map_sub, map_sub, hval, hval, sum_cartanDual_mul, sum_cartanDual_mul, if_pos rfl, if_neg hik,
    map_zero] at h'
  exact one_ne_zero (α := K) (by linear_combination -h')

/-- **Products of symmetric homogeneous operators of positive degree kill the Weyl
denominator.** -/
theorem diffOperator_prod_cartanOperator_weylDenominator (U : ι → MvPolynomial (Fin n) K)
    (k : ι → ℕ) (hs : ∀ x, (U x).IsSymmetric) (hU : ∀ x, (U x).IsHomogeneous (k x)) {x₀ : ι}
    (hk : k x₀ ≠ 0) :
    diffOperator (∏ x, cartanOperator x (U x)) (weylDenominator K ι n) = 0 := by
  rw [← mul_prod_erase univ _ (mem_univ x₀), mul_comm, diffOperator_mul, weylDenominator,
    ← mul_prod_erase univ _ (mem_univ x₀), cartanOperator, diffOperator_linearSubstitution_mul,
    ← cartanOperator,
    diffOperator_cartanOperator_cartanPullback x₀ _ diffOperator_sum_X_vandermondeProd,
    diffOperator_vandermondeProd_eq_zero (hs x₀) (hU x₀) hk, map_zero, zero_mul, map_zero]
  intro i p hp
  have hp' : p.1 = x₀ := by by_contra h; exact hp (if_neg h)
  refine prod_induction _ (fun r : MvPolynomial (ι × Fin (n - 1)) K => pderiv p r = 0)
    (fun a b ha hb => by rw [pderiv_mul, ha, hb]; simp) pderiv_one fun y hy => ?_
  rw [cartanPullback, pderiv_linearSubstitution]
  have hne : p.1 ≠ y := fun h => (mem_erase.1 hy).1 (h.symm.trans hp')
  simp [hne]

end MvPolynomial

end
