import Canon.Lemmas.SUnitEquation.Auxiliary
import Canon.Lemmas.NumberTheory.Roth.Hasse

/-!
# Taylor coefficients and the coordinates of the rows of a matrix

Polynomial identities for the vanishing step of the Subspace Theorem.

* `MvPolynomial.coeff_aeval_C_add_X`: Taylor's formula over every ring of coefficients: the
  coefficient of `X ^ I` in `P (ξ + X)` is the value at `ξ` of the Hasse derivative of order `I`.
* `SUnitEquation.hasseDeriv_eq_zero_of_lt`: a Hasse derivative of a multihomogeneous polynomial
  of order larger than the degree in some block vanishes.
* `SUnitEquation.IsMultiHomogeneous.inForms`: multihomogeneity is preserved by `inForms`.
* `SUnitEquation.aeval_inForms`: `P (u) = (inForms L P) (L u)`.
-/

open Finset

namespace MvPolynomial

variable {σ R A : Type*} [Fintype σ] [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The coefficient of `X ^ I` in a product of powers of the binomials `ξ i + X i`. -/
theorem coeff_prod_C_add_X_pow (ξ : σ → A) (γ I : σ →₀ ℕ) :
    coeff I (∏ i, (C (ξ i) + X i : MvPolynomial σ A) ^ γ i) =
      if I ≤ γ then ∏ i, ((γ i).choose (I i) : A) * ξ i ^ (γ i - I i) else 0 := by
  classical
  have h1 : ∀ i, (C (ξ i) + X i : MvPolynomial σ A) ^ γ i =
      ∑ k ∈ range (γ i + 1), X i ^ k * C (ξ i) ^ (γ i - k) * ((γ i).choose k : MvPolynomial σ A) :=
    fun i => by rw [add_comm, add_pow]
  have h2 : ∀ κ : σ → ℕ,
      ∏ i, (X i ^ κ i * C (ξ i) ^ (γ i - κ i) * ((γ i).choose (κ i) : MvPolynomial σ A)) =
        monomial (Finsupp.equivFunOnFinite.symm κ)
          (∏ i, ((γ i).choose (κ i) : A) * ξ i ^ (γ i - κ i)) := by
    intro κ
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_natCast, map_pow, Finsupp.coe_equivFunOnFinite_symm]
    ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp_rw [h2, coeff_monomial]
  by_cases hI : I ≤ γ
  · rw [if_pos hI, Finset.sum_eq_single (⇑I)]
    · rw [if_pos (Finsupp.equivFunOnFinite_symm_coe I)]
    · intro κ _ hκ
      rw [if_neg]
      intro h
      exact hκ (by rw [← h]; rfl)
    · intro h
      exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (hI i))) h
  · rw [if_neg hI]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [if_neg]
    intro h
    refine hI fun i => ?_
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hκ i)
    rw [← h]
    exact Nat.lt_succ_iff.1 this

/-- **Taylor's formula**, in the form of coefficients and over every ring of coefficients: the
coefficient of `X ^ I` in `P (ξ + X)` is the value at `ξ` of the Hasse derivative of order `I`
of `P`. -/
theorem coeff_aeval_C_add_X (ξ : σ → A) (P : MvPolynomial σ R) (I : σ →₀ ℕ) :
    coeff I (aeval (fun i => C (ξ i) + X i : σ → MvPolynomial σ A) P) =
      aeval ξ (hasseDeriv I P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial γ c =>
    rw [aeval_monomial, algebraMap_apply, coeff_C_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, coeff_prod_C_add_X_pow, hasseDeriv_monomial,
      aeval_monomial, map_mul, map_natCast]
    by_cases hI : I ≤ γ
    · rw [if_pos hI, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib,
        Finsupp.prod_fintype _ _ fun _ => Nat.choose_zero_right _, Nat.cast_prod, mul_assoc]
      rfl
    · rw [if_neg hI]
      obtain ⟨h, hh⟩ : ∃ h, γ h < I h := by
        by_contra hno
        exact hI fun h => not_lt.1 fun hlt => hno ⟨h, hlt⟩
      have h0 : (I.prod fun h i => (γ h).choose i) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hh))
          (Nat.choose_eq_zero_of_lt hh)
      rw [h0, Nat.cast_zero, mul_zero, zero_mul]
  | add P Q hP hQ => rw [map_add, coeff_add, hP, hQ, map_add, map_add]

end MvPolynomial

namespace SUnitEquation

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The Hasse derivative of a multihomogeneous polynomial vanishes when its order exceeds the
degree in some block. -/
theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial (Fin m × ι) R}
    {d : Fin m → ℕ} (hP : IsMultiHomogeneous P d) (I : Fin m × ι →₀ ℕ) (h : Fin m)
    (hI : d h < ∑ j, I (h, j)) : MvPolynomial.hasseDeriv I P = 0 := by
  ext γ
  rw [MvPolynomial.coeff_hasseDeriv, MvPolynomial.coeff_zero]
  have h0 : MvPolynomial.coeff (γ + I) P = 0 := by
    by_contra hne
    have h1 := hP (γ + I) (MvPolynomial.mem_support_iff.2 hne) h
    have h2 : ∑ j, I (h, j) ≤ ∑ j, (γ + I) (h, j) :=
      Finset.sum_le_sum fun j _ => by rw [Finsupp.add_apply]; exact Nat.le_add_left _ _
    omega
  rw [h0, mul_zero]

variable [DecidableEq ι]

/-- A multihomogeneous polynomial stays multihomogeneous, of the same multidegree, in the
coordinates of the rows of a matrix. -/
theorem IsMultiHomogeneous.inForms {P : MvPolynomial (Fin m × ι) ℤ} {d : Fin m → ℕ}
    (hP : IsMultiHomogeneous P d) (L : Matrix ι ι ℤ) : IsMultiHomogeneous (inForms L P) d := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  rw [SUnitEquation.inForms, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun γ hγ => ?_
  have h1 : ∑ p ∈ γ.support, γ p • blockWeight m ι p = d := by
    rw [← hP (MvPolynomial.mem_support_iff.1 hγ), Finsupp.weight_apply]
    rfl
  rw [← zero_add d, ← h1]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_
    (MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun p _ =>
      MvPolynomial.IsWeightedHomogeneous.pow ?_ _)
  · rw [MvPolynomial.algebraMap_apply]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ (blockWeight m ι) (p.1, i)).C_mul
      ((L.map (Int.cast : ℤ → ℚ))⁻¹ p.2 i)

/-- A polynomial is recovered from its form in the coordinates of the rows of an invertible
integer matrix by substituting the rows. -/
theorem aeval_inForms {A : Type*} [CommRing A] [Algebra ℚ A] (L : Matrix ι ι ℤ)
    (hL : L.det ≠ 0) (P : MvPolynomial (Fin m × ι) ℤ) (u : Fin m × ι → A) :
    MvPolynomial.aeval (fun p : Fin m × ι => ∑ j, (L p.2 j : A) * u (p.1, j)) (inForms L P) =
      MvPolynomial.aeval u P := by
  classical
  have hdet : IsUnit (L.map (Int.cast : ℤ → ℚ)).det := by
    rw [← Int.cast_det]
    exact (Int.cast_ne_zero.2 hL).isUnit
  have hinv : ∀ i j : ι, ∑ k, (L.map (Int.cast : ℤ → ℚ))⁻¹ i k * (L k j : ℚ) =
      if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have key : ((MvPolynomial.aeval (fun p : Fin m × ι => ∑ j, (L p.2 j : A) * u (p.1, j)) :
      MvPolynomial (Fin m × ι) ℚ →ₐ[ℚ] A).restrictScalars ℤ).comp
      (MvPolynomial.aeval fun p : Fin m × ι =>
        ∑ i, MvPolynomial.C ((L.map (Int.cast : ℤ → ℚ))⁻¹ p.2 i) * MvPolynomial.X (p.1, i)) =
      MvPolynomial.aeval u := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext p
    simp only [AlgHom.coe_restrictScalars', map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h3 : ∀ j : ι, ∑ i, algebraMap ℚ A ((L.map (Int.cast : ℤ → ℚ))⁻¹ p.2 i) * (L i j : A) =
        if p.2 = j then 1 else 0 := by
      intro j
      have h4 : ∀ i : ι, (L i j : A) = algebraMap ℚ A (L i j : ℚ) := fun i => by
        rw [map_intCast]
      simp_rw [h4, ← map_mul, ← map_sum, hinv]
      split_ifs <;> simp
    simp_rw [h3]
    simp
  exact AlgHom.congr_fun key P

end SUnitEquation
