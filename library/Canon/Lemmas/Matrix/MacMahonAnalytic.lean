import Canon.Lemmas.Matrix.MacMahon
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# MacMahon's master theorem: the analytic form

Over a complete normed field, the formal identity of `Canon.Lemmas.Matrix.MacMahon` becomes an
identity of convergent sums: if the coefficients `symCoeff B a` of a square matrix `B` are
absolutely summable, their sum is the inverse of `det (1 - B)`
(`Matrix.tsum_symCoeff_mul_det`).

Absolute summability is obtained from a majorant.  If the entries of `B` are bounded in norm
by those of a real matrix `P`, the row forms of `P` dominate those of `B`
(`Matrix.coeffDominated_toMvPolynomial`, `Matrix.CoeffDominated.prod`), and if `P` contracts a
vector `v` with positive entries by a factor `r < 1`, in the sense that `P v ≤ r v` entrywise,
then `symCoeff P a ≤ r ^ |a|` (`Matrix.symCoeff_le_pow`), and `r ^ |a|` is summable over the
exponents (`Finsupp.summable_pow_degree`).  The bound does not depend on `B`, which makes it a
dominating family for limits of such sums.
-/

open Filter Topology

/-- `r ^ |a|` is summable over the exponents `a : Fin n →₀ ℕ`, for `0 ≤ r < 1`. -/
theorem Finsupp.summable_pow_degree_fin {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∀ n : ℕ, Summable fun a : Fin n →₀ ℕ => r ^ Finsupp.degree a := by
  intro n
  induction n with
  | zero => exact (hasSum_unique _).summable
  | succ n ih =>
    let e : (Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ) :=
      { toFun := fun p => p.1.cons p.2
        invFun := fun a => (a.tail, a 0)
        left_inv := fun p => by simp [Finsupp.tail_cons, Finsupp.cons_zero]
        right_inv := fun a => Finsupp.cons_tail a }
    rw [← Equiv.summable_iff e]
    have h := Summable.mul_of_nonneg ih (summable_geometric_of_lt_one h0 h1)
      (fun a => pow_nonneg h0 _) (fun k => pow_nonneg h0 _)
    refine h.congr fun p => ?_
    change r ^ Finsupp.degree p.1 * r ^ p.2 = r ^ Finsupp.degree (p.1.cons p.2)
    rw [← pow_add, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ,
      Finsupp.cons_zero, add_comm]
    simp [Finsupp.cons_succ]

/-- `r ^ |a|` is summable over the exponents `a : n →₀ ℕ` on a finite type, for `0 ≤ r < 1`. -/
theorem Finsupp.summable_pow_degree {n : Type*} [Fintype n] {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun a : n →₀ ℕ => r ^ Finsupp.degree a := by
  have h := Finsupp.summable_pow_degree_fin h0 h1 (Fintype.card n)
  rw [← Equiv.summable_iff (Finsupp.domCongr (Fintype.equivFin n)).toEquiv] at h
  refine h.congr fun a => ?_
  change r ^ Finsupp.degree (Finsupp.equivMapDomain (Fintype.equivFin n) a) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The sums over the exponents of degree `< K` of a summable family converge to its sum. -/
theorem Finsupp.tendsto_sum_degree_lt {n : Type*} [Fintype n] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] {f : (n →₀ ℕ) → E} (hf : Summable f) :
    Tendsto (fun K : ℕ => ∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, f a) atTop
      (𝓝 (∑' a, f a)) := by
  refine hf.hasSum.comp (tendsto_atTop_finset_of_monotone ?_ ?_)
  · intro K K' hK a ha
    rw [Set.Finite.mem_toFinset] at ha ⊢
    exact lt_of_lt_of_le ha hK
  · intro a
    refine ⟨Finsupp.degree a + 1, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact Nat.lt_succ_self _

namespace Matrix

open MvPolynomial

/-! ### Majorants -/

section Dominated

variable {𝕜 : Type*} [NormedField 𝕜] {n : Type*}

/-- A polynomial `q` with real coefficients dominates a polynomial `p` over a normed field when
every coefficient of `p` has norm at most the corresponding coefficient of `q`. -/
def CoeffDominated (p : MvPolynomial n 𝕜) (q : MvPolynomial n ℝ) : Prop :=
  ∀ d, ‖coeff d p‖ ≤ coeff d q

/-- The constant polynomial `1` dominates itself. -/
theorem CoeffDominated.one : CoeffDominated (1 : MvPolynomial n 𝕜) 1 := by
  intro d
  classical
  rw [coeff_one, coeff_one]
  split_ifs <;> simp

/-- Domination is compatible with products. -/
theorem CoeffDominated.mul {p₁ p₂ : MvPolynomial n 𝕜} {q₁ q₂ : MvPolynomial n ℝ}
    (h₁ : CoeffDominated p₁ q₁) (h₂ : CoeffDominated p₂ q₂) :
    CoeffDominated (p₁ * p₂) (q₁ * q₂) := by
  intro d
  classical
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) ((norm_nonneg _).trans (h₁ _))

/-- Domination is compatible with powers. -/
theorem CoeffDominated.pow {p : MvPolynomial n 𝕜} {q : MvPolynomial n ℝ}
    (h : CoeffDominated p q) (k : ℕ) : CoeffDominated (p ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using CoeffDominated.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Domination is compatible with finite products. -/
theorem CoeffDominated.prod {ι : Type*} (s : Finset ι) {p : ι → MvPolynomial n 𝕜}
    {q : ι → MvPolynomial n ℝ} (h : ∀ i ∈ s, CoeffDominated (p i) (q i)) :
    CoeffDominated (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffDominated.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype n]

/-- Entrywise domination of matrices gives domination of their row forms. -/
theorem coeffDominated_toMvPolynomial {m : Type*} (B : Matrix m n 𝕜) (P : Matrix m n ℝ)
    (h : ∀ i j, ‖B i j‖ ≤ P i j) (i : m) :
    CoeffDominated (B.toMvPolynomial i) (P.toMvPolynomial i) := by
  intro d
  classical
  rw [toMvPolynomial, toMvPolynomial, coeff_sum, coeff_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [coeff_monomial, coeff_monomial]
  split_ifs
  · exact h i j
  · simp

/-- For a matrix with non-negative entries the products of powers of the row forms have
non-negative coefficients. -/
theorem coeff_prod_toMvPolynomial_pow_nonneg (P : Matrix n n ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (a d : n →₀ ℕ) : 0 ≤ coeff d (∏ i, P.toMvPolynomial i ^ a i) := by
  have h : CoeffDominated (∏ i, P.toMvPolynomial i ^ a i) (∏ i, P.toMvPolynomial i ^ a i) :=
    CoeffDominated.prod _ fun i _ => (coeffDominated_toMvPolynomial P P
      (fun i j => by rw [Real.norm_of_nonneg (hP i j)]) i).pow _
  exact (norm_nonneg _).trans (h d)

/-- If a non-negative matrix `P` contracts a vector `v` with positive entries by the factor
`r` (`P v ≤ r v` entrywise), then `symCoeff P a ≤ r ^ |a|`. -/
theorem symCoeff_le_pow (P : Matrix n n ℝ) (hP : ∀ i j, 0 ≤ P i j) (v : n → ℝ)
    (hv : ∀ i, 0 < v i) (r : ℝ) (hPv : ∀ i, ∑ j, P i j * v j ≤ r * v i) (a : n →₀ ℕ) :
    symCoeff P a ≤ r ^ Finsupp.degree a := by
  set F : MvPolynomial n ℝ := ∏ i, P.toMvPolynomial i ^ a i with hF
  have hnonneg : ∀ d, 0 ≤ coeff d F := coeff_prod_toMvPolynomial_pow_nonneg P hP a
  have hva : 0 < ∏ i, v i ^ a i := Finset.prod_pos fun i _ => pow_pos (hv i) _
  -- the value of `F` at `v` is at most `r ^ |a| * v ^ a`
  have hrow : ∀ i, eval v (P.toMvPolynomial i) = ∑ j, P i j * v j := by
    intro i
    rw [toMvPolynomial_eval_eq_apply]
    rfl
  have hupper : eval v F ≤ r ^ Finsupp.degree a * ∏ i, v i ^ a i := by
    rw [hF, map_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
    · rw [map_pow, hrow]
      exact pow_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hv j).le) _
    · rw [map_pow, hrow, ← mul_pow]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hv j).le)
        (hPv i) _
  -- and at least the term of `x ^ a`
  have hlower : coeff a F * ∏ i, v i ^ a i ≤ eval v F := by
    rw [eval_eq']
    by_cases ha : a ∈ F.support
    · exact Finset.single_le_sum (f := fun d => coeff d F * ∏ i, v i ^ d i)
        (fun d _ => mul_nonneg (hnonneg d) (Finset.prod_nonneg fun i _ => pow_nonneg (hv i).le _))
        ha
    · rw [notMem_support_iff.mp ha, zero_mul]
      exact Finset.sum_nonneg fun d _ =>
        mul_nonneg (hnonneg d) (Finset.prod_nonneg fun i _ => pow_nonneg (hv i).le _)
  exact le_of_mul_le_mul_right (hlower.trans hupper) hva

end Dominated

/-! ### The sum of the diagonal coefficients -/

section Sum

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [NormedField 𝕜]

/-- If the family `symCoeff B a` is absolutely summable, so is the sequence `symTrace B k`. -/
theorem summable_norm_symTrace (B : Matrix n n 𝕜) (hB : Summable fun a => ‖symCoeff B a‖) :
    Summable fun k => ‖symTrace B k‖ := by
  refine summable_of_sum_range_le (c := ∑' a, ‖symCoeff B a‖) (fun k => norm_nonneg _) fun K => ?_
  calc ∑ k ∈ Finset.range K, ‖symTrace B k‖
      ≤ ∑ k ∈ Finset.range K, ∑ a ∈ (Finset.univ : Finset n).finsuppAntidiag k, ‖symCoeff B a‖ :=
        Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ = ∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, ‖symCoeff B a‖ :=
        (sum_degree_lt_eq_sum_range _ K).symm
    _ ≤ ∑' a, ‖symCoeff B a‖ := hB.sum_le_tsum _ fun a _ => norm_nonneg _

variable [CompleteSpace 𝕜]

/-- **MacMahon's master theorem**, analytic form: over a complete normed field, if the
coefficients `symCoeff B a` are absolutely summable, then their sum is the inverse of
`det (1 - B)`. -/
theorem tsum_symCoeff_mul_det (B : Matrix n n 𝕜) (hB : Summable fun a => ‖symCoeff B a‖) :
    (∑' a, symCoeff B a) * det (1 - B) = 1 := by
  have hh := summable_norm_symTrace B hB
  -- the sum over the exponents is the sum of the traces
  have h1 : ∑' a, symCoeff B a = ∑' k, symTrace B k := by
    have ht := Finsupp.tendsto_sum_degree_lt hB.of_norm
    simp_rw [sum_symCoeff_eq_sum_symTrace] at ht
    exact tendsto_nhds_unique ht hh.of_norm.hasSum.tendsto_sum_nat
  -- the determinant is the sum of the coefficients of `det (1 - X B)`
  have hc0 : ∀ j, j ∉ Finset.range (B.charpolyRev.natDegree + 1) → B.charpolyRev.coeff j = 0 :=
    fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Finset.mem_range] at hj; omega)
  have hc : Summable fun j => ‖B.charpolyRev.coeff j‖ :=
    summable_of_ne_finset_zero (s := Finset.range (B.charpolyRev.natDegree + 1)) fun j hj => by
      rw [hc0 j hj, norm_zero]
  have h2 : ∑' j, B.charpolyRev.coeff j = det (1 - B) := by
    rw [tsum_eq_sum hc0, ← eval_one_charpolyRev, Polynomial.eval_eq_sum_range]
    simp
  rw [h1, ← h2, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hh hc]
  simp_rw [sum_antidiagonal_symTrace_mul_coeff_charpolyRev]
  exact tsum_ite_eq 0 (fun _ => (1 : 𝕜))

/-- If the coefficients `symCoeff B a` are absolutely summable, then `det (1 - B)` is not
zero. -/
theorem det_one_sub_ne_zero_of_summable (B : Matrix n n 𝕜)
    (hB : Summable fun a => ‖symCoeff B a‖) : det (1 - B) ≠ 0 := by
  intro h
  have := tsum_symCoeff_mul_det B hB
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- MacMahon's master theorem, analytic form, as a formula for the sum. -/
theorem tsum_symCoeff_eq_inv_det (B : Matrix n n 𝕜) (hB : Summable fun a => ‖symCoeff B a‖) :
    ∑' a, symCoeff B a = (det (1 - B))⁻¹ :=
  eq_inv_of_mul_eq_one_left (tsum_symCoeff_mul_det B hB)

end Sum

end Matrix
