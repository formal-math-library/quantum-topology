import Canon.Lemmas.NumberTheory.Roth.Defs

/-!
# Roth's lemma: a polynomial as a shortest sum of products

A polynomial `P` in the variables `X₀, …, Xₘ` over a field is a sum of at most `deg_{X₀} P + 1`
products `φ_l(X₁, …, Xₘ) ψ_l(X₀)` in which the `φ_l` are linearly independent and the `ψ_l` are
linearly independent: take for the `φ_l` a basis of the span of the coefficients of `P` as a
polynomial in `X₀`.

## Main statement

* `MvPolynomial.exists_sum_rename_succ_mul_aeval`: the decomposition of `P`.
-/

open Finsupp

/-- A finite family `c` of vectors has coordinates `c j = ∑ l, a l j • φ l` in a linearly
independent family `φ`, no longer than `c`, such that the rows `a l` of the matrix of coordinates
are linearly independent: take for `φ` a basis of the span of `c`. -/
private theorem exists_linearIndependent_coords {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] (c : ι → V) :
    ∃ (k : ℕ) (φ : Fin k → V) (a : Fin k → ι → K), k ≤ Fintype.card ι ∧
      LinearIndependent K φ ∧ LinearIndependent K a ∧ ∀ j, c j = ∑ l, a l j • φ l := by
  classical
  set W : Submodule K V := Submodule.span K (Set.range c) with hW
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K W
  have hc : ∀ j, c j ∈ W := fun j => Submodule.subset_span (Set.mem_range_self j)
  refine ⟨Module.finrank K W, fun l => (B l : V), fun l j => B.repr ⟨c j, hc j⟩ l,
    finrank_range_le_card c, ?_, ?_, fun j => ?_⟩
  · exact B.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · rw [Fintype.linearIndependent_iff]
    intro b hb l
    have hf : B.constr K b = (0 : W →ₗ[K] K) := by
      refine LinearMap.ext_on (Submodule.span_span_coe_preimage (R := K) (s := Set.range c)) ?_
      rintro ⟨w, hw⟩ ⟨j, rfl⟩
      have h1 := congrFun hb j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Module.Basis.constr_apply_fintype, LinearMap.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 := B.constr_basis K b l
    rw [hf, LinearMap.zero_apply] at h2
    exact h2.symm
  · have h := congrArg (Subtype.val) (B.sum_repr ⟨c j, hc j⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm

namespace MvPolynomial

section Decompose

variable {K : Type*} [Field K] {m : ℕ}

/-- A polynomial in the last `m` variables is a constant polynomial in the first variable. -/
private theorem finSuccEquiv_rename_succ (u : MvPolynomial (Fin m) K) :
    finSuccEquiv K m (rename Fin.succ u) = Polynomial.C u := by
  induction u using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C]
    exact (((finSuccEquiv K m).symm_apply_eq).1
      (congrFun (congrArg DFunLike.coe (finSuccEquiv_comp_C_eq_C (R := K) m)) a)).symm
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]

/-- A polynomial in the first variable, as a polynomial in one variable over the polynomials in the
last `m` variables, has constant coefficients. -/
private theorem finSuccEquiv_aeval_X_zero (V : Polynomial K) :
    finSuccEquiv K m (Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) V) =
      V.map (C : K →+* MvPolynomial (Fin m) K) := by
  have h := Polynomial.aeval_algHom_apply (finSuccEquiv K m).toAlgHom
    (X 0 : MvPolynomial (Fin (m + 1)) K) V
  change Polynomial.aeval (finSuccEquiv K m (X 0)) V = finSuccEquiv K m _ at h
  rw [← h, finSuccEquiv_X_zero, Polynomial.aeval_X_left_eq_map]
  rfl

/-- Over a field a polynomial `P` in `m + 1` variables is a sum of `k` products, each of a
polynomial `φ l` in the last `m` variables and a polynomial `ψ l` in `X₀`, where `k` is at most the
degree of `P` in `X₀` plus one, the `φ l` are linearly independent and the `ψ l` are linearly
independent. -/
theorem exists_sum_rename_succ_mul_aeval (P : MvPolynomial (Fin (m + 1)) K) :
    ∃ (k : ℕ) (φ : Fin k → MvPolynomial (Fin m) K) (ψ : Fin k → Polynomial K),
      k ≤ P.degreeOf 0 + 1 ∧ LinearIndependent K φ ∧ LinearIndependent K ψ ∧
        P = ∑ l, rename Fin.succ (φ l) *
          Polynomial.aeval (X 0 : MvPolynomial (Fin (m + 1)) K) (ψ l) := by
  classical
  set Q := finSuccEquiv K m P with hQ
  set d := P.degreeOf 0 with hd
  have hdeg : Q.natDegree = d := natDegree_finSuccEquiv P
  obtain ⟨k, φ, a, hk, hφ, ha, hsum⟩ :=
    exists_linearIndependent_coords (K := K) (fun j : Fin (d + 1) => Q.coeff j)
  let L : (Fin (d + 1) → K) →ₗ[K] Polynomial K :=
    ∑ j : Fin (d + 1), (Polynomial.monomial (j : ℕ)).comp (LinearMap.proj j)
  have hLcoeff : ∀ (g : Fin (d + 1) → K) (i : Fin (d + 1)), (L g).coeff i = g i := by
    intro g i
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hLcoeff' : ∀ (g : Fin (d + 1) → K) (i : ℕ), d + 1 ≤ i → (L g).coeff i = 0 := by
    intro g i hi
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    have := j.isLt
    omega
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext i
    rw [← hLcoeff g i, hg]
    rfl
  refine ⟨k, φ, fun l => L (a l), by simpa using hk, hφ, ha.map' L hL, ?_⟩
  apply (finSuccEquiv K m).injective
  rw [map_sum]
  simp_rw [map_mul, finSuccEquiv_rename_succ, finSuccEquiv_aeval_X_zero]
  ext1 i
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hi : i < d + 1
  · have h1 := hsum ⟨i, hi⟩
    simp only at h1
    rw [← hQ, h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 := hLcoeff (a l) ⟨i, hi⟩
    simp only at h2
    rw [h2, MvPolynomial.smul_eq_C_mul, mul_comm]
  · have hi' : d + 1 ≤ i := Nat.le_of_not_lt hi
    rw [← hQ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hLcoeff' (a l) i hi', map_zero, mul_zero]

end Decompose

end MvPolynomial
