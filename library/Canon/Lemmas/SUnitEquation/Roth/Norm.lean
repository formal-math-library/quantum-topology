import Canon.Lemmas.NumberTheory.Roth.Hasse
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The `ℓ¹`-norm of a polynomial with respect to a seminorm of the coefficients

For a ring seminorm `N` of the coefficient ring, the `ℓ¹`-norm of a polynomial is the sum of the
seminorms of its coefficients. It is subadditive and submultiplicative, which the height (the
largest seminorm of a coefficient) is not.

## Main definitions

* `Polynomial.lOneNorm N w`, `MvPolynomial.lOneNorm N P`: the sum of the `N (coefficient)`.

## Main results

* `MvPolynomial.lOneNorm_add_le`, `MvPolynomial.lOneNorm_mul_le`: subadditive and
  submultiplicative.
* `MvPolynomial.lOneNorm_det_hasseDeriv_le`: a determinant of order `k` of Hasse derivatives of a
  polynomial `P` of degree at most `r h` in the variable `h` has norm at most
  `k ! * (2 ^ (∑ h, r h) * ‖P‖) ^ k`.
* `MvPolynomial.lOneNorm_coeff_finSuccEquiv_le`: the coefficients of `P` as a polynomial in the
  variable `0` have norm at most that of `P`.
-/

open Finsupp

namespace Polynomial

/-- The `ℓ¹`-norm of a polynomial in one variable with respect to a seminorm of the
coefficients. -/
noncomputable def lOneNorm {R : Type*} [Ring R] (N : RingSeminorm R) (w : Polynomial R) : ℝ :=
  ∑ e ∈ w.support, N (w.coeff e)

end Polynomial

namespace MvPolynomial

section Norm

variable {σ R : Type*} [CommRing R]

/-- The `ℓ¹`-norm of a polynomial in several variables with respect to a seminorm of the
coefficients: the sum of the seminorms of the coefficients. -/
noncomputable def lOneNorm (N : RingSeminorm R) (P : MvPolynomial σ R) : ℝ :=
  ∑ I ∈ P.support, N (coeff I P)

/-- The norm is the sum of the seminorms of the coefficients over any finite set of exponents
that contains the support. -/
theorem lOneNorm_eq_sum_of_subset (N : RingSeminorm R) {P : MvPolynomial σ R}
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) : lOneNorm N P = ∑ I ∈ s, N (coeff I P) :=
  Finset.sum_subset h fun I _ hI => by rw [notMem_support_iff.1 hI, map_zero]

/-- The norm is not negative. -/
theorem lOneNorm_nonneg (N : RingSeminorm R) (P : MvPolynomial σ R) : 0 ≤ lOneNorm N P :=
  Finset.sum_nonneg fun _ _ => apply_nonneg N _

/-- The seminorm of a coefficient is at most the norm. -/
theorem apply_coeff_le_lOneNorm (N : RingSeminorm R) (P : MvPolynomial σ R) (I : σ →₀ ℕ) :
    N (coeff I P) ≤ lOneNorm N P := by
  by_cases h : I ∈ P.support
  · exact Finset.single_le_sum (f := fun I => N (coeff I P)) (fun _ _ => apply_nonneg N _) h
  · rw [notMem_support_iff.1 h, map_zero]
    exact lOneNorm_nonneg N P

/-- If the seminorm is at least `1` on the non-zero elements, the norm of a non-zero polynomial
is at least `1`. -/
theorem one_le_lOneNorm {N : RingSeminorm R} (hN : ∀ a, a ≠ 0 → 1 ≤ N a) {P : MvPolynomial σ R}
    (hP : P ≠ 0) : 1 ≤ lOneNorm N P := by
  obtain ⟨I, hI⟩ := ne_zero_iff.1 hP
  exact (hN _ hI).trans (apply_coeff_le_lOneNorm N P I)

/-- The norm of a monomial is the seminorm of its coefficient. -/
theorem lOneNorm_monomial (N : RingSeminorm R) (I : σ →₀ ℕ) (c : R) :
    lOneNorm N (monomial I c) = N c := by
  classical
  rw [lOneNorm_eq_sum_of_subset N (s := {I}) support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

/-- The norm of a constant is its seminorm. -/
theorem lOneNorm_C (N : RingSeminorm R) (a : R) : lOneNorm N (C a : MvPolynomial σ R) = N a :=
  lOneNorm_monomial N 0 a

/-- The norm is subadditive. -/
theorem lOneNorm_add_le (N : RingSeminorm R) (P Q : MvPolynomial σ R) :
    lOneNorm N (P + Q) ≤ lOneNorm N P + lOneNorm N Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support ∪ (P + Q).support :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support ∪ (P + Q).support :=
    Finset.subset_union_right.trans Finset.subset_union_left
  rw [lOneNorm_eq_sum_of_subset N hP, lOneNorm_eq_sum_of_subset N hQ,
    lOneNorm_eq_sum_of_subset N (P := P + Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun I _ => by rw [coeff_add]; exact map_add_le_add N _ _

/-- The `ℓ¹`-norm of the zero polynomial is `0`. -/
@[simp]
theorem lOneNorm_zero (N : RingSeminorm R) : lOneNorm N (0 : MvPolynomial σ R) = 0 := by
  simp [lOneNorm]

/-- The `ℓ¹`-norm of `-P` is the `ℓ¹`-norm of `P`. -/
@[simp]
theorem lOneNorm_neg (N : RingSeminorm R) (P : MvPolynomial σ R) :
    lOneNorm N (-P) = lOneNorm N P := by
  simp [lOneNorm, support_neg, map_neg_eq_map]

/-- The norm of a finite sum is at most the sum of the norms. -/
theorem lOneNorm_sum_le (N : RingSeminorm R) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) : lOneNorm N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, lOneNorm N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lOneNorm_add_le N _ _).trans (add_le_add le_rfl ih)

/-- The norm is submultiplicative. -/
theorem lOneNorm_mul_le (N : RingSeminorm R) (P Q : MvPolynomial σ R) :
    lOneNorm N (P * Q) ≤ lOneNorm N P * lOneNorm N Q := by
  classical
  rw [mul_def, Finsupp.sum]
  refine (lOneNorm_sum_le N _ _).trans ?_
  rw [lOneNorm, lOneNorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finsupp.sum]
  refine (lOneNorm_sum_le N _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [lOneNorm_monomial]
  exact map_mul_le_mul N _ _

/-- Multiplying by a sign does not change the norm. -/
theorem lOneNorm_units_smul (N : RingSeminorm R) (u : ℤˣ) (P : MvPolynomial σ R) :
    lOneNorm N (u • P) = lOneNorm N P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, lOneNorm_neg]

/-- The norm of a finite product is at most the product of the norms, if `N 1 ≤ 1`. -/
theorem lOneNorm_prod_le (N : RingSeminorm R) (hN1 : N 1 ≤ 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) : lOneNorm N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, lOneNorm N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, lOneNorm_C]
    exact hN1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (lOneNorm_mul_le N _ _).trans
      (mul_le_mul_of_nonneg_left ih (lOneNorm_nonneg N _))

/-- The norm of a determinant of order `k` whose entries have norm at most `B` is at most
`k ! * B ^ k`, if `N 1 ≤ 1`. -/
theorem lOneNorm_det_le (N : RingSeminorm R) (hN1 : N 1 ≤ 1) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial σ R)) (B : ℝ)
    (hM : ∀ i j, lOneNorm N (M i j) ≤ B) : lOneNorm N M.det ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply]
  refine (lOneNorm_sum_le N _ _).trans ?_
  calc ∑ τ : Equiv.Perm (Fin k), lOneNorm N (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
      ≤ ∑ _τ : Equiv.Perm (Fin k), B ^ k := Finset.sum_le_sum fun τ _ => by
        rw [lOneNorm_units_smul]
        refine (lOneNorm_prod_le N hN1 _ _).trans ?_
        calc ∏ i, lOneNorm N (M (τ i) i) ≤ ∏ _i : Fin k, B :=
              Finset.prod_le_prod (fun i _ => lOneNorm_nonneg N _) fun i _ => hM _ _
          _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by
        simp [Fintype.card_perm]

/-- The seminorm of a natural number is at most that number, if `N 1 ≤ 1`. -/
theorem apply_natCast_le (N : RingSeminorm R) (hN1 : N 1 ≤ 1) (n : ℕ) : N (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (map_add_le_add N _ _).trans (add_le_add ih hN1)

/-- A Hasse derivative of a polynomial `P` of degree at most `r h` in the variable `h` has norm
at most `2 ^ (∑ h, r h) * ‖P‖`: each coefficient is a coefficient of `P` times a product of
binomial coefficients, which is at most `2 ^ (∑ h, r h)`. -/
theorem lOneNorm_hasseDeriv_le [Fintype σ] (N : RingSeminorm R) (hN1 : N 1 ≤ 1) (r : σ → ℕ)
    (P : MvPolynomial σ R) (hdeg : ∀ h, degreeOf h P ≤ r h) (I : σ →₀ ℕ) :
    lOneNorm N (hasseDeriv I P) ≤ 2 ^ (∑ h, r h) * lOneNorm N P := by
  classical
  have hsupp : ∀ L, coeff L (hasseDeriv I P) ≠ 0 → L + I ∈ P.support := by
    intro L hL
    rw [coeff_hasseDeriv] at hL
    exact mem_support_iff.2 (right_ne_zero_of_mul hL)
  have hle : ∀ L, coeff L (hasseDeriv I P) ≠ 0 → ∀ h, L h + I h ≤ r h := fun L hL h =>
    (monomial_le_degreeOf h (hsupp L hL)).trans (hdeg h)
  have hone : ∀ s : Finset σ, ∏ h ∈ s, 2 ^ r h ≤ 2 ^ ∑ h, r h := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
      fun i _ _ => Nat.one_le_two_pow
  have hcoeff : ∀ L ∈ (hasseDeriv I P).support,
      N (coeff L (hasseDeriv I P)) ≤ 2 ^ (∑ h, r h) * N (coeff (L + I) P) := by
    intro L hL
    have hL' := mem_support_iff.1 hL
    rw [coeff_hasseDeriv]
    refine (map_mul_le_mul N _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (apply_nonneg N _))
    refine (apply_natCast_le N hN1 _).trans ?_
    have h2 : (I.prod fun h i => (L h + i).choose i) ≤ 2 ^ ∑ h, r h := by
      rw [Finsupp.prod]
      exact (Finset.prod_le_prod' fun h _ => (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (hle L hL' h))).trans (hone _)
    exact_mod_cast h2
  have hinj : Set.InjOn (fun L : σ →₀ ℕ => L + I) ((hasseDeriv I P).support : Set (σ →₀ ℕ)) :=
    fun L _ L' _ h => add_right_cancel h
  calc lOneNorm N (hasseDeriv I P)
      ≤ ∑ L ∈ (hasseDeriv I P).support, 2 ^ (∑ h, r h) * N (coeff (L + I) P) :=
        Finset.sum_le_sum hcoeff
    _ = 2 ^ (∑ h, r h) * ∑ L ∈ (hasseDeriv I P).support, N (coeff (L + I) P) := by
        rw [Finset.mul_sum]
    _ = 2 ^ (∑ h, r h) *
          ∑ J ∈ (hasseDeriv I P).support.image (fun L : σ →₀ ℕ => L + I), N (coeff J P) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 ^ (∑ h, r h) * lOneNorm N P := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => apply_nonneg N _
        intro J hJ
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hJ
        exact hsupp L (mem_support_iff.1 hL)

/-- A determinant of order `k` of Hasse derivatives of `P`. -/
theorem lOneNorm_det_hasseDeriv_le [Fintype σ] (N : RingSeminorm R) (hN1 : N 1 ≤ 1) (r : σ → ℕ)
    (P : MvPolynomial σ R) (hdeg : ∀ h, degreeOf h P ≤ r h) {k : ℕ}
    (J : Fin k → Fin k → (σ →₀ ℕ)) :
    lOneNorm N (Matrix.of fun i j => hasseDeriv (J i j) P).det
      ≤ k.factorial * (2 ^ (∑ h, r h) * lOneNorm N P) ^ k :=
  lOneNorm_det_le N hN1 _ _ fun i j => lOneNorm_hasseDeriv_le N hN1 r P hdeg (J i j)

/-- The coefficients of `P` as a polynomial in the variable `0` have at most the norm of `P`. -/
theorem lOneNorm_coeff_finSuccEquiv_le {n : ℕ} (N : RingSeminorm R)
    (W : MvPolynomial (Fin (n + 1)) R) (e : ℕ) :
    lOneNorm N ((finSuccEquiv R n W).coeff e) ≤ lOneNorm N W := by
  classical
  have hinj : Set.InjOn (fun s : Fin n →₀ ℕ => s.cons e)
      (((finSuccEquiv R n W).coeff e).support : Set (Fin n →₀ ℕ)) :=
    fun s _ s' _ h => (Finsupp.cons_injective2 h).2
  calc lOneNorm N ((finSuccEquiv R n W).coeff e)
      = ∑ s ∈ ((finSuccEquiv R n W).coeff e).support, N (coeff (s.cons e) W) :=
        Finset.sum_congr rfl fun s _ => by rw [finSuccEquiv_coeff_coeff]
    _ = ∑ J ∈ ((finSuccEquiv R n W).coeff e).support.image (fun s : Fin n →₀ ℕ => s.cons e),
          N (coeff J W) := by
        rw [Finset.sum_image hinj]
    _ ≤ lOneNorm N W := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => apply_nonneg N _
        intro J hJ
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hJ
        rw [mem_support_iff, ← finSuccEquiv_coeff_coeff]
        exact mem_support_iff.1 hs

end Norm

end MvPolynomial
