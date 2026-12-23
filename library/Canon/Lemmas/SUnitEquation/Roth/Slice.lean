import Canon.Lemmas.SUnitEquation.Roth.Norm
import Canon.Lemmas.NumberTheory.Roth.Product

/-!
# Roth's lemma with parameters: slices of a polynomial

For a polynomial `W` in the variables `X₀, …, Xₙ` and a monomial `s` in `X₁, …, Xₙ`, the slice
`MvPolynomial.slice s W` is the coefficient of `s` in `W`, a polynomial in `X₀`.  Its `ℓ¹`-norm
is at most that of `W`.  If `W` becomes a product `U(X₁, …, Xₙ) V(X₀)` over another ring, then
every coefficient of `W` in `X₀` becomes a multiple of `U` and every slice of `W` becomes a
multiple of `V`.
-/

open Finsupp

namespace MvPolynomial

section Slice

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The coefficient of the monomial `s` in the variables `1, …, n` of a polynomial in the
variables `0, …, n`, a polynomial in the variable `0`. -/
noncomputable def slice (s : Fin n →₀ ℕ) (W : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  ∑ e ∈ Finset.range (degreeOf 0 W + 1), Polynomial.monomial e (coeff (cons e s) W)

/-- The coefficient of `X ^ e` in the slice of `W` at `s` is the coefficient of `X₀ ^ e X ^ s` in
`W`. -/
theorem coeff_slice (s : Fin n →₀ ℕ) (W : MvPolynomial (Fin (n + 1)) R) (e : ℕ) :
    (slice s W).coeff e = coeff (cons e s) W := by
  classical
  unfold slice
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (degreeOf 0 W + 1)) e]
  split_ifs with he
  · rfl
  · symm
    by_contra hne
    have hmem : cons e s ∈ W.support := mem_support_iff.2 hne
    have hle := monomial_le_degreeOf (0 : Fin (n + 1)) hmem
    rw [cons_zero] at hle
    exact he (Finset.mem_range.2 (Nat.lt_succ_of_le hle))

/-- The degree of a slice of `W` is at most the degree of `W` in the variable `0`. -/
theorem natDegree_slice_le (s : Fin n →₀ ℕ) (W : MvPolynomial (Fin (n + 1)) R) :
    (slice s W).natDegree ≤ degreeOf 0 W := by
  unfold slice
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 he))

/-- The `ℓ¹`-norm of a slice of `W` is at most the `ℓ¹`-norm of `W`. -/
theorem lOneNorm_slice_le (N : RingSeminorm R) (s : Fin n →₀ ℕ)
    (W : MvPolynomial (Fin (n + 1)) R) : Polynomial.lOneNorm N (slice s W) ≤ lOneNorm N W := by
  classical
  unfold Polynomial.lOneNorm lOneNorm
  have hinj : Function.Injective fun e : ℕ => cons e s := fun e e' h => by
    have := congrArg (fun I : Fin (n + 1) →₀ ℕ => I 0) h
    simpa using this
  calc ∑ e ∈ (slice s W).support, N ((slice s W).coeff e)
      = ∑ e ∈ (slice s W).support, N (coeff (cons e s) W) :=
        Finset.sum_congr rfl fun e _ => by rw [coeff_slice]
    _ = ∑ I ∈ (slice s W).support.image fun e : ℕ => cons e s, N (coeff I W) :=
        (Finset.sum_image (f := fun I => N (coeff I W)) (g := fun e : ℕ => cons e s)
          fun e _ e' _ h => hinj h).symm
    _ ≤ ∑ I ∈ W.support, N (coeff I W) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ => apply_nonneg N _
        intro I hI
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hI
        rw [Polynomial.mem_support_iff, coeff_slice] at he
        exact mem_support_iff.2 he

/-- If `W` becomes a product `U(X_1..X_n) V(X_0)` over `S`, every coefficient of `W` in `X_0`
becomes a multiple of `U`. -/
theorem map_coeff_finSuccEquiv_eq_smul (f : R →+* S) (W : MvPolynomial (Fin (n + 1)) R)
    (U : MvPolynomial (Fin n) S) (V : Polynomial S)
    (hW : map f W = rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) S) V)
    (e : ℕ) : map f ((finSuccEquiv R n W).coeff e) = V.coeff e • U := by
  ext I
  rw [coeff_map, finSuccEquiv_coeff_coeff, ← coeff_map, hW, coeff_rename_succ_mul_aeval,
    coeff_smul, smul_eq_mul, mul_comm]

/-- If `W` becomes a product `U(X_1..X_n) V(X_0)` over `S`, every slice of `W` becomes a
multiple of `V`. -/
theorem map_slice_eq_smul (f : R →+* S) (W : MvPolynomial (Fin (n + 1)) R)
    (U : MvPolynomial (Fin n) S) (V : Polynomial S)
    (hW : map f W = rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) S) V)
    (s : Fin n →₀ ℕ) : (slice s W).map f = coeff s U • V := by
  ext e
  rw [Polynomial.coeff_map, coeff_slice, ← coeff_map, hW, coeff_rename_succ_mul_aeval,
    Polynomial.coeff_smul, smul_eq_mul]

end Slice

end MvPolynomial
