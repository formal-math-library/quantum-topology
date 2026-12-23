import Canon.Lemmas.NumberTheory.Roth.Defs

/-!
# The Wronskian of linearly independent polynomials

The Wronskian of polynomials `ψ 0, …, ψ (k - 1)` in one variable is the determinant of the matrix
of their Hasse derivatives of the orders `0, …, k - 1`.  Over a field of characteristic zero it
is not the zero polynomial when the `ψ l` are linearly independent.

The proof reduces to polynomials of pairwise different degrees by subtracting multiples of one
polynomial from another, which changes neither the Wronskian nor the linear independence.  For
such polynomials the matrix of the `X ^ j * D ^ (j) ψ l` has entries of degree at most
`deg (ψ l)` in the row `l`, and the matrix of the coefficients of `X ^ deg (ψ l)` is the matrix of
the binomial coefficients `(deg (ψ l)).choose j` with its rows scaled by the leading coefficients;
its determinant is a Vandermonde determinant divided by factorials.

## Main results

* `Polynomial.coeff_det_of_natDegree_le`: the coefficient of `X ^ ∑ l, a l` in the determinant of
  a matrix of polynomials whose row `l` has degrees at most `a l`.
* `Polynomial.det_hasseDeriv_ne_zero`: the Wronskian of linearly independent polynomials over a
  field of characteristic zero is not zero.
-/

open Finset

namespace Polynomial

section Coeff

variable {R : Type*} [CommRing R]

/-- The coefficient of `X ^ ∑ i ∈ s, b i` in a product of polynomials `f i` of degrees at most
`b i` is the product of the coefficients of `X ^ b i` in `f i`. -/
theorem coeff_prod_of_forall_natDegree_le {ι : Type*} (s : Finset ι) (f : ι → R[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, b i :=
      (natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi => h i (mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s)) hs,
      ih fun i hi => h i (mem_insert_of_mem hi)]

/-- Let `N` be a square matrix of polynomials such that every entry of the row `l` has degree at
most `a l`.  Then the coefficient of `X ^ ∑ l, a l` in the determinant of `N` is the determinant
of the matrix of the coefficients of `X ^ a l` in the entries of the row `l`. -/
theorem coeff_det_of_natDegree_le {k : ℕ} (N : Matrix (Fin k) (Fin k) R[X]) (a : Fin k → ℕ)
    (h : ∀ l j, (N l j).natDegree ≤ a l) :
    N.det.coeff (∑ l, a l) = (Matrix.of fun l j => (N l j).coeff (a l)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsum : ∑ l, a l = ∑ i, a (σ i) := (Equiv.sum_comp σ a).symm
  rw [coeff_smul, hsum,
    coeff_prod_of_forall_natDegree_le Finset.univ (fun i => N (σ i) i) (fun i => a (σ i))
      fun i _ => h (σ i) i]
  rfl

end Coeff

section Wronskian

variable {K : Type*} [Field K] [CharZero K] {k : ℕ}

/-- The matrix of the binomial coefficients `(d l).choose j`, for pairwise different natural
numbers `d 0, …, d (k - 1)` and `j < k`, has a nonzero determinant over a field of characteristic
zero. -/
theorem det_choose_ne_zero (d : Fin k → ℕ) (hd : Function.Injective d) :
    (Matrix.of fun l j : Fin k => (((d l).choose j : ℕ) : K)).det ≠ 0 := by
  have hv : (Matrix.vandermonde fun l => (d l : K)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.2 fun l m h => hd (Nat.cast_injective h)
  have hdesc : (Matrix.vandermonde fun l => (d l : K)).det =
      (Matrix.of fun l j : Fin k => ((j : ℕ).factorial : K) * (((d l).choose j : ℕ) : K)).det := by
    rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun l => (d l : K))
      (fun j : Fin k => descPochhammer K j) (fun j => descPochhammer_natDegree K j)
      fun j => monic_descPochhammer K j]
    congr 1
    ext l j
    simp only [Matrix.of_apply]
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hrow := Matrix.det_mul_row (fun j : Fin k => ((j : ℕ).factorial : K))
    (Matrix.of fun l j : Fin k => (((d l).choose j : ℕ) : K))
  simp only [Matrix.of_apply] at hrow
  rw [hdesc, hrow] at hv
  exact right_ne_zero_of_mul hv

/-- The Wronskian of nonzero polynomials of pairwise different degrees over a field of
characteristic zero is not zero. -/
theorem det_hasseDeriv_ne_zero_of_injective_natDegree (ψ : Fin k → K[X]) (h0 : ∀ l, ψ l ≠ 0)
    (hd : Function.Injective fun l => (ψ l).natDegree) :
    (Matrix.of fun l j : Fin k => hasseDeriv (j : ℕ) (ψ l)).det ≠ 0 := by
  intro hW
  set N : Matrix (Fin k) (Fin k) K[X] :=
    Matrix.of fun l j : Fin k => (X : K[X]) ^ (j : ℕ) * hasseDeriv (j : ℕ) (ψ l) with hN
  have hNdet : N.det = 0 := by
    have hrow := Matrix.det_mul_row (fun j : Fin k => (X : K[X]) ^ (j : ℕ))
      (Matrix.of fun l j : Fin k => hasseDeriv (j : ℕ) (ψ l))
    simp only [Matrix.of_apply] at hrow
    rw [hN, hrow, hW, mul_zero]
  have hcoeff : ∀ (l j : Fin k) (n : ℕ), (ψ l).natDegree ≤ n →
      (N l j).coeff n = ((n.choose j : ℕ) : K) * (ψ l).coeff n := by
    intro l j n hn
    simp only [hN, Matrix.of_apply]
    rw [coeff_X_pow_mul']
    split_ifs with hj
    · rw [hasseDeriv_coeff, Nat.sub_add_cancel hj]
    · rw [Nat.choose_eq_zero_of_lt (not_le.1 hj), Nat.cast_zero, zero_mul]
  have hdeg : ∀ l j, (N l j).natDegree ≤ (ψ l).natDegree := by
    intro l j
    refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [hcoeff l j n hn.le, coeff_eq_zero_of_natDegree_lt hn, mul_zero]
  have hdet := coeff_det_of_natDegree_le N (fun l => (ψ l).natDegree) hdeg
  rw [hNdet, coeff_zero] at hdet
  have hmat : (Matrix.of fun l j : Fin k => (N l j).coeff (ψ l).natDegree) =
      Matrix.of fun l j : Fin k =>
        (ψ l).leadingCoeff * (((ψ l).natDegree.choose j : ℕ) : K) := by
    ext l j
    simp only [Matrix.of_apply]
    rw [hcoeff l j _ le_rfl, mul_comm]
    rfl
  have hcol := Matrix.det_mul_column (fun l : Fin k => (ψ l).leadingCoeff)
    (Matrix.of fun l j : Fin k => (((ψ l).natDegree.choose j : ℕ) : K))
  simp only [Matrix.of_apply] at hcol
  rw [hmat, hcol] at hdet
  rcases mul_eq_zero.1 hdet.symm with h | h
  · obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
    exact h0 l (leadingCoeff_eq_zero.1 hl)
  · exact det_choose_ne_zero (fun l => (ψ l).natDegree) hd h

omit [CharZero K] in
/-- Subtracting a multiple of the polynomial `ψ l` from the polynomial `ψ m`, `m ≠ l`, does not
change the Wronskian. -/
theorem det_hasseDeriv_sub_smul (ψ : Fin k → K[X]) {l m : Fin k} (hlm : m ≠ l) (c : K) :
    (Matrix.of fun i j : Fin k =>
        hasseDeriv (j : ℕ) (ψ i - if i = m then c • ψ l else 0)).det =
      (Matrix.of fun i j : Fin k => hasseDeriv (j : ℕ) (ψ i)).det := by
  rw [← Matrix.det_updateRow_add_smul_self
    (Matrix.of fun i j : Fin k => hasseDeriv (j : ℕ) (ψ i)) hlm (C (-c))]
  congr 1
  ext i j
  by_cases him : i = m
  · subst him
    simp only [Matrix.of_apply, if_true, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_sub, map_smul]
    rw [map_neg, neg_mul, ← sub_eq_add_neg, smul_eq_C_mul]
  · simp [him]

omit [CharZero K] in
/-- Subtracting a multiple of the polynomial `ψ l` from the polynomial `ψ m`, `m ≠ l`, keeps a
linearly independent family linearly independent. -/
theorem linearIndependent_sub_smul {ψ : Fin k → K[X]} (hψ : LinearIndependent K ψ)
    {l m : Fin k} (hlm : m ≠ l) (c : K) :
    LinearIndependent K fun i => ψ i - if i = m then c • ψ l else 0 := by
  rw [Fintype.linearIndependent_iff] at hψ ⊢
  intro g hg
  have key : ∑ i, (g i - if i = l then g m * c else 0) • ψ i = 0 := by
    rw [← hg]
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ite_smul, smul_ite, zero_smul,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_smul]
  have h := hψ _ key
  have hm : g m = 0 := by simpa [hlm] using h m
  intro i
  have hi := h i
  rw [hm, zero_mul] at hi
  simpa using hi

/-- **The Wronskian of linearly independent polynomials is not zero.**  Let `ψ 0, …, ψ (k - 1)`
be polynomials in one variable over a field of characteristic zero that are linearly independent
over the field.  Then the determinant of the matrix of their Hasse derivatives
`(1 / j !) (d / dX) ^ j (ψ l)`, `j < k`, is not the zero polynomial. -/
theorem det_hasseDeriv_ne_zero (ψ : Fin k → K[X]) (hψ : LinearIndependent K ψ) :
    (Matrix.of fun l j : Fin k => hasseDeriv (j : ℕ) (ψ l)).det ≠ 0 := by
  induction hn : ∑ l, (ψ l).natDegree using Nat.strong_induction_on generalizing ψ with
  | _ n ih =>
    have h0 : ∀ l, ψ l ≠ 0 := fun l => hψ.ne_zero l
    by_cases hd : Function.Injective fun l => (ψ l).natDegree
    · exact det_hasseDeriv_ne_zero_of_injective_natDegree ψ h0 hd
    · obtain ⟨m, l, hml, hne⟩ : ∃ m l, (ψ m).natDegree = (ψ l).natDegree ∧ m ≠ l := by
        simpa [Function.Injective] using hd
      set c : K := (ψ m).leadingCoeff / (ψ l).leadingCoeff with hc
      have hc0 : c ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.2 (h0 m)) (leadingCoeff_ne_zero.2 (h0 l))
      have hind := linearIndependent_sub_smul hψ hne c
      rw [← det_hasseDeriv_sub_smul ψ hne c]
      have hm0 : ψ m - c • ψ l ≠ 0 := by
        simpa using hind.ne_zero m
      have hlt : (ψ m - c • ψ l).natDegree < (ψ m).natDegree := by
        refine natDegree_lt_natDegree hm0 (degree_sub_lt_left ?_ (h0 m) ?_)
        · rw [smul_eq_C_mul, degree_C_mul hc0, degree_eq_natDegree (h0 m),
            degree_eq_natDegree (h0 l), hml]
        · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hc,
            div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 (h0 l))]
      refine ih _ ?_ _ hind rfl
      rw [← hn]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨m, Finset.mem_univ m, by simpa using hlt⟩
      by_cases him : i = m
      · subst him
        simpa using hlt.le
      · simp [him]

end Wronskian

end Polynomial
