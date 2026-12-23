import Canon.Other.Proofs.Lemmas.Algebra.QuadraticPochhammer
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.GaussDivisibility

/-!
# Gauss sums of the even binomials

A quadratic exponent `ε (μ | μ) / 2 + ∑ dᵢ bᵢ μᵢ + c` on the root lattice satisfies the hypotheses
of the divisibility of quadratic exponents, so the sum of `q` to that exponent over the
coefficients of a product of even binomials has square divisible by the product of the `(qᵢ; qᵢ)`
of their degrees.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
proof of Lemma 6.4.

## Main results

* `Canon.CartanDatum.isExponent_halfNorm_add`: the quadratic exponents.
* `Canon.FormalQuantumGroup.prod_qPochhammer_dvd_sq_sum_evenCoefficient`: the divisibility.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon

/-- A translate of an exponent is an exponent. -/
theorem QuadraticPochhammer.IsExponent.comp_sub {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : σ → ℕ} {Q : (σ → ℤ) → ℤ} (hQ : QuadraticPochhammer.IsExponent d Q) (a : σ → ℤ) :
    QuadraticPochhammer.IsExponent d fun x ↦ Q (x - a) := by
  refine ⟨?_, fun x i c ↦ by simpa [add_sub_right_comm] using hQ.dvd_shift (x - a) i c⟩
  obtain ⟨P, hP, he⟩ := hQ.exists_polynomial
  refine ⟨MvPolynomial.aeval
    (fun i ↦ MvPolynomial.C (1 : ℂ) * MvPolynomial.X i + MvPolynomial.C (-(a i : ℂ))) P,
    (QuadraticPochhammer.totalDegree_aeval_affine_le _ _ P).trans hP, fun x ↦ ?_⟩
  rw [← he, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc]
  congr 2
  funext i
  simp [sub_eq_add_neg]

/-- Integral quadratic exponents with the form of a Cartan datum as leading term. -/
theorem CartanDatum.isExponent_halfNorm_add {I : Type*} [Fintype I] [DecidableEq I]
    (D : CartanDatum I) (ε : ℤ) (b : I → ℤ) (c : ℤ) :
    QuadraticPochhammer.IsExponent D.d fun x ↦ ε * D.halfNorm (Finsupp.equivFunOnFinite.symm x) +
      D.weightPairing b (Finsupp.equivFunOnFinite.symm x) + c := by
  have hadd : ∀ (x : I → ℤ) i e, Finsupp.equivFunOnFinite.symm (x + Pi.single i e) =
      Finsupp.equivFunOnFinite.symm x + e • Finsupp.single i (1 : ℤ) := fun x i e ↦ by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Finsupp.single_eq_of_ne hj, hj]
  refine ⟨⟨MvPolynomial.C ((ε : ℂ) / 2) * ∑ i, ∑ j,
      MvPolynomial.C (D.dot i j : ℂ) * (MvPolynomial.X i * MvPolynomial.X j) +
      ∑ i, MvPolynomial.C ((D.d i : ℂ) * b i) * MvPolynomial.X i + MvPolynomial.C (c : ℂ),
    ?_, fun x ↦ ?_⟩, fun x i e ↦ ?_⟩
  · have h1 : ∀ i, (MvPolynomial.X i : MvPolynomial I ℂ).totalDegree ≤ 1 := fun i ↦
      (MvPolynomial.totalDegree_X i).le
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
      ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
        (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_))
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h1 i) (h1 j))
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (h1 i).trans one_le_two
  · have hform : (D.form (Finsupp.equivFunOnFinite.symm x) (Finsupp.equivFunOnFinite.symm x) : ℂ) =
        ∑ i, ∑ j, (D.dot i j : ℂ) * ((x i : ℂ) * (x j : ℂ)) := by
      rw [CartanDatum.form, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finsupp.linearCombination_apply, Int.cast_sum, Int.cast_mul,
        Finsupp.coe_equivFunOnFinite_symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (by simp), Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Int.cast_mul, Finsupp.coe_equivFunOnFinite_symm]
      ring
    have hweight : (D.weightPairing b (Finsupp.equivFunOnFinite.symm x) : ℂ) =
        ∑ i, (D.d i : ℂ) * b i * x i := by
      rw [CartanDatum.weightPairing, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (by simp)]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
    have h2 := congrArg (fun z : ℤ ↦ (z : ℂ))
      (D.two_mul_halfNorm (Finsupp.equivFunOnFinite.symm x))
    push_cast at h2
    rw [hform] at h2
    push_cast
    rw [hweight]
    simp only [map_add, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← h2]
    ring
  · have hd : (D.d i : ℤ) ∣ D.form (Finsupp.equivFunOnFinite.symm x) (Finsupp.single i 1) := by
      rw [D.form_comm, D.form_single_one_left]
      exact dvd_mul_right _ _
    obtain ⟨q, hq⟩ := hd
    have hn : D.halfNorm (Finsupp.single i 1) = D.d i := by
      have h := D.two_mul_halfNorm (Finsupp.single i 1)
      rw [D.form_single, D.dot_self] at h
      linarith
    refine ⟨ε * (e + q) + b i, ?_⟩
    simp only [hadd, D.halfNorm_add_zsmul, map_add, map_smul, smul_eq_mul,
      D.weightPairing_single, hq, hn]
    ring

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I)

/-- The Gauss sum of an even binomial. -/
theorem prod_qPochhammer_dvd_sq_sum_evenCoefficient {Q : (I → ℤ) → ℤ}
    (hQ : QuadraticPochhammer.IsExponent D.d Q) (κ : I → ℕ) :
    ∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i) ∣
      (∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
        evenCoefficient D.d κ f * T (2 * Q (evenExponent κ f))) ^ 2 := by
  obtain ⟨q, hq⟩ : IsUnit (T 2 : ℤ[T;T⁻¹]) := LaurentPolynomial.isUnit_T 2
  have hpow : ∀ e : ℤ, ((q ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * e) := fun e ↦ by
    induction e using Int.induction_on with
    | zero => simp
    | succ e ih => rw [zpow_add_one, Units.val_mul, ih, hq, ← LaurentPolynomial.T_add, mul_add,
        mul_one]
    | pred e ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul, hq,
        ← LaurentPolynomial.T_add]
      congr 1
      ring
  have hexp : ∏ i, ∏ j ∈ Finset.range (κ i), (1 - MvPolynomial.C
      ((q ^ ((D.d i : ℤ) * (-(((κ i - 1) / 2 : ℕ) : ℤ) + (j : ℤ))) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        MvPolynomial.X i) =
      ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (evenCoefficient D.d κ f) := by
    have hi : ∀ i, ∏ j ∈ Finset.range (κ i), (1 - MvPolynomial.C
        ((q ^ ((D.d i : ℤ) * (-(((κ i - 1) / 2 : ℕ) : ℤ) + (j : ℤ))) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          MvPolynomial.X i) = ∑ b ∈ Finset.range (κ i + 1),
        MvPolynomial.C ((binomialPoly (D.d i) (κ i)).coeff b) * MvPolynomial.X i ^ b := fun i ↦ by
      rw [← Polynomial.eval₂_eq_sum_range' MvPolynomial.C
        (Nat.lt_succ_of_le (natDegree_binomialPoly_le _ _)), binomialPoly,
        Polynomial.eval₂_finsetProd]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, hpow, ← mul_assoc, neg_add_eq_sub]
    simp only [hi, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [MvPolynomial.monomial_eq, evenCoefficient, Finset.prod_mul_distrib, map_prod,
      Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp
  set a : I → ℤ := fun i ↦ ((κ i / 2 : ℕ) : ℤ) with ha
  have hdvd := QuadraticPochhammer.halfProduct_dvd_functional q (hQ.comp_sub a) κ
    (fun i ↦ -(((κ i - 1) / 2 : ℕ) : ℤ)) 1
  rw [mul_one, hexp, map_sum] at hdvd
  simp only [QuadraticPochhammer.functional_monomial, hpow] at hdvd
  have hsum : ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1), evenCoefficient D.d κ f *
      T (2 * Q ((fun i ↦ ((Finsupp.equivFunOnFinite.symm f : I →₀ ℕ) i : ℤ)) - a)) =
      ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
        evenCoefficient D.d κ f * T (2 * Q (evenExponent κ f)) := rfl
  rw [hsum] at hdvd
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd hdvd 2)
  rw [QuadraticPochhammer.halfProduct_sq _ _ _ D.d_pos]
  refine dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_) _
  rw [qPochhammer, show Finset.Icc 1 (κ i) = Finset.Ico (0 + 1) (κ i + 1) from rfl,
    ← Finset.prod_Ico_add', Nat.Ico_zero_eq_range]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ ⟨-1, ?_⟩
  rw [hq, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  push_cast
  ring_nf

end FormalQuantumGroup

end Canon

end
