import Canon.Lemmas.NumberTheory.Roth.Hasse
import Canon.Lemmas.NumberTheory.Roth.Wronskian

/-!
# Generalised Wronskians of linearly independent polynomials in several variables

For polynomials `φ 0, …, φ (k - 1)` in `p` variables over a field of characteristic zero which
are linearly independent over the field there are multi-indices `I 0, …, I (k - 1)`, with `I i` of
degree at most `i`, such that the determinant of the matrix of the Hasse derivatives
`hasseDeriv (I i) (φ l)` is not zero.

The proof is the classical one.  The Kronecker substitution `X h ↦ t ^ d ^ h` is injective on the
polynomials of partial degrees less than `d`, so that the images of the `φ l` are linearly
independent polynomials in `t`, whose Wronskian is not zero.  By the chain rule the `j`-th
derivative of the image of `φ` is a combination, with coefficients that do not depend on `φ`, of
the images of the Hasse derivatives of `φ` of the multi-indices of degree at most `j`.  As the
determinant is multilinear in the rows, one of the determinants formed with such multi-indices
is not zero.

## Main results

* `Matrix.exists_det_ne_zero_of_mem_span`: if every row of a matrix with nonzero determinant lies
  in the span of a set of rows, the rows can be replaced by rows from these sets so that the
  determinant is still not zero.
* `MvPolynomial.kroneckerSubst`: the Kronecker substitution;
  `MvPolynomial.eq_zero_of_kroneckerSubst`: it is injective on polynomials of small partial
  degrees.
* `MvPolynomial.derivative_aeval`: the chain rule for a substitution of polynomials in one variable.
* `MvPolynomial.exists_det_hasseDeriv_ne_zero`: the generalised Wronskian.
-/

open Finset Finsupp

/-- Let `M` be a square matrix with nonzero determinant, and for every row index `i` let `T i` be
a set of rows such that the row `M i` lies in the span of `T i`.  Then there is a matrix with
nonzero determinant whose row `i` lies in `T i`, for every `i`. -/
theorem Matrix.exists_det_ne_zero_of_mem_span {A : Type*} [CommRing A] {n : Type*} [Fintype n]
    [DecidableEq n] (T : n → Set (n → A)) (M : Matrix n n A)
    (hM : ∀ i, M i ∈ Submodule.span A (T i)) (hdet : M.det ≠ 0) :
    ∃ M' : Matrix n n A, (∀ i, M' i ∈ T i) ∧ M'.det ≠ 0 := by
  by_contra hcon
  have hcon' : ∀ M' : Matrix n n A, (∀ i, M' i ∈ T i) → M'.det = 0 :=
    fun M' h => by_contra fun hd => hcon ⟨M', h, hd⟩
  have key : ∀ s : Finset n, ∀ N : Matrix n n A, (∀ i ∈ s, N i ∈ Submodule.span A (T i)) →
      (∀ i ∉ s, N i ∈ T i) → N.det = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun N _ hN => hcon' N fun i => hN i (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro N hN hN'
      have hupd : ∀ x ∈ Submodule.span A (T a), (N.updateRow a x).det = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ (fun i hi => ?_) fun i hi => ?_
          · have hia : i ≠ a := fun h => ha (h ▸ hi)
            rw [Matrix.updateRow_ne hia]
            exact hN i (Finset.mem_insert_of_mem hi)
          · by_cases hia : i = a
            · subst hia
              rwa [Matrix.updateRow_self]
            · rw [Matrix.updateRow_ne hia]
              exact hN' i fun h => (Finset.mem_insert.1 h).elim hia hi
        | zero => exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp
        | add x y _ _ hx hy => rw [Matrix.det_updateRow_add, hx, hy, add_zero]
        | smul c x _ hx => rw [Matrix.det_updateRow_smul, hx, mul_zero]
      have := hupd (N a) (hN a (Finset.mem_insert_self a s))
      rwa [Matrix.updateRow_eq_self] at this
  exact hdet (key Finset.univ M (fun i _ => hM i) fun i hi => absurd (Finset.mem_univ i) hi)

namespace MvPolynomial

section Kronecker

variable {R : Type*} [CommRing R] {p : ℕ}

/-- The Kronecker substitution `X h ↦ t ^ d ^ h`, from polynomials in the variables
`X 0, …, X (p - 1)` to polynomials in one variable `t`. -/
noncomputable def kroneckerSubst (R : Type*) [CommRing R] (p d : ℕ) :
    MvPolynomial (Fin p) R →ₐ[R] Polynomial R :=
  aeval fun h : Fin p => (Polynomial.X : Polynomial R) ^ d ^ (h : ℕ)

/-- The Kronecker substitution sends the monomial `X ^ I` to `t ^ ∑ h, I h * d ^ h`. -/
theorem kroneckerSubst_monomial (d : ℕ) (I : Fin p →₀ ℕ) (c : R) :
    kroneckerSubst R p d (monomial I c) = Polynomial.monomial (∑ h, I h * d ^ (h : ℕ)) c := by
  rw [kroneckerSubst, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_eq]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun h _ => by rw [← pow_mul, mul_comm]

/-- The exponent `∑ h, I h * d ^ h` determines a multi-index `I` with entries less than `d`. -/
theorem eq_of_sum_mul_pow_eq {d : ℕ} {I J : Fin p →₀ ℕ} (hI : ∀ h, I h < d) (hJ : ∀ h, J h < d)
    (h : ∑ h, I h * d ^ (h : ℕ) = ∑ h, J h * d ^ (h : ℕ)) : I = J := by
  have hfin : finFunctionFinEquiv (fun h => (⟨I h, hI h⟩ : Fin d)) =
      finFunctionFinEquiv fun h => (⟨J h, hJ h⟩ : Fin d) := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact h
  ext i
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective hfin) i)

/-- The Kronecker substitution `X h ↦ t ^ (m + 1) ^ h` is injective on the polynomials all of
whose partial degrees are at most `m`. -/
theorem eq_zero_of_kroneckerSubst {m : ℕ} {P : MvPolynomial (Fin p) R}
    (hP : P ∈ restrictDegree (Fin p) R m) (h : kroneckerSubst R p (m + 1) P = 0) : P = 0 := by
  classical
  rw [mem_restrictDegree] at hP
  by_contra hne
  obtain ⟨I₀, hI₀⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hne)
  have hcoeff : (kroneckerSubst R p (m + 1) P).coeff (∑ h, I₀ h * (m + 1) ^ (h : ℕ)) =
      coeff I₀ P := by
    conv_lhs => rw [as_sum P]
    rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single I₀]
    · rw [kroneckerSubst_monomial, Polynomial.coeff_monomial, if_pos rfl]
    · intro I hI hne'
      rw [kroneckerSubst_monomial, Polynomial.coeff_monomial, if_neg]
      exact fun heq => hne' (eq_of_sum_mul_pow_eq (fun h => Nat.lt_succ_of_le (hP I hI h))
        (fun h => Nat.lt_succ_of_le (hP I₀ hI₀ h)) heq)
    · exact fun h' => absurd hI₀ h'
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (mem_support_iff.1 hI₀) hcoeff.symm

end Kronecker

section ChainRule

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-- The chain rule for the substitution of polynomials `f h` in one variable into a polynomial
`P` in several variables: the derivative of `P (f)` is the sum of the `(∂ P / ∂ X h) (f)` times
the derivatives of the `f h`. -/
theorem derivative_aeval (f : σ → Polynomial R) (P : MvPolynomial σ R) :
    Polynomial.derivative (aeval f P) =
      ∑ h, aeval f (pderiv h P) * Polynomial.derivative (f h) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P n hP =>
    have hterm : ∀ h, aeval f (pderiv h (P * X n)) * Polynomial.derivative (f h) =
        aeval f (pderiv h P) * Polynomial.derivative (f h) * f n +
          if h = n then aeval f P * Polynomial.derivative (f n) else 0 := by
      intro h
      rw [Derivation.leibniz, pderiv_X]
      by_cases hn : h = n
      · subst hn
        simp only [Pi.single_eq_same, smul_eq_mul, map_add, map_mul, aeval_X, map_one, if_true]
        ring
      · simp only [Pi.single_eq_of_ne' hn, smul_eq_mul, map_add, map_mul, aeval_X, map_zero,
          if_neg hn]
        ring
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hP, Finset.sum_congr rfl fun h _ => hterm h,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq' Finset.univ n,
      if_pos (Finset.mem_univ n)]

end ChainRule

section GeneralWronskian

variable {K : Type*} [Field K] [CharZero K] {p k : ℕ}

/-- The rows `l ↦ (hasseDeriv I (φ l)) (t ^ d ^ h)` for the multi-indices `I` of degree at most
`n`: the rows from which the generalised Wronskians of the family `φ` are formed. -/
private def wronskianRows (d : ℕ) (φ : Fin k → MvPolynomial (Fin p) K) (n : ℕ) :
    Set (Fin k → Polynomial K) :=
  {x | ∃ I : Fin p →₀ ℕ, I.degree ≤ n ∧ x = fun l => kroneckerSubst K p d (hasseDeriv I (φ l))}

omit [CharZero K] in
/-- The rows of multi-indices of degree at most `n` are among those of degree at most `n'`, for
`n ≤ n'`. -/
private theorem wronskianRows_mono (d : ℕ) (φ : Fin k → MvPolynomial (Fin p) K) {n n' : ℕ}
    (h : n ≤ n') : wronskianRows d φ n ⊆ wronskianRows d φ n' :=
  fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [CharZero K] in
/-- The derivative of a combination of rows of multi-indices of degree at most `n` is a
combination of rows of multi-indices of degree at most `n + 1`. -/
private theorem derivative_mem_span_wronskianRows (d : ℕ) (φ : Fin k → MvPolynomial (Fin p) K)
    (n : ℕ) {x : Fin k → Polynomial K}
    (hx : x ∈ Submodule.span (Polynomial K) (wronskianRows d φ n)) :
    (fun l => Polynomial.derivative (x l)) ∈
      Submodule.span (Polynomial K) (wronskianRows d φ (n + 1)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    have hrow : (fun l => Polynomial.derivative (kroneckerSubst K p d (hasseDeriv I (φ l)))) =
        ∑ h : Fin p, (((I h + 1 : ℕ) : Polynomial K) *
          Polynomial.derivative ((Polynomial.X : Polynomial K) ^ d ^ (h : ℕ))) •
            fun l => kroneckerSubst K p d (hasseDeriv (I + single h 1) (φ l)) := by
      ext1 l
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [kroneckerSubst, derivative_aeval]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [pderiv_hasseDeriv, map_nsmul, nsmul_eq_mul]
      ring
    rw [hrow]
    refine Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨I + single h 1, ?_, rfl⟩
    rw [map_add, degree_single]
    exact Nat.add_le_add_right hI 1
  | zero =>
    have : (fun l => Polynomial.derivative ((0 : Fin k → Polynomial K) l)) = 0 := by
      ext1 l
      simp
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun l => Polynomial.derivative ((x + y) l)) =
        (fun l => Polynomial.derivative (x l)) + fun l => Polynomial.derivative (y l) := by
      ext1 l
      simp
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul c x hx ih =>
    have : (fun l => Polynomial.derivative ((c • x) l)) =
        Polynomial.derivative c • x + c • fun l => Polynomial.derivative (x l) := by
      ext1 l
      simp [Polynomial.derivative_mul, mul_comm]
    rw [this]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.span_mono (wronskianRows_mono d φ n.le_succ) hx))
      (Submodule.smul_mem _ _ ih)

/-- The `n`-th Hasse derivatives of the Kronecker substitutions of the `φ l` form a combination
of rows of multi-indices of degree at most `n`. -/
private theorem hasseDeriv_mem_span_wronskianRows (d : ℕ) (φ : Fin k → MvPolynomial (Fin p) K)
    (n : ℕ) :
    (fun l => Polynomial.hasseDeriv n (kroneckerSubst K p d (φ l))) ∈
      Submodule.span (Polynomial K) (wronskianRows d φ n) := by
  have hiter : ∀ n : ℕ, (fun l => Polynomial.derivative^[n] (kroneckerSubst K p d (φ l))) ∈
      Submodule.span (Polynomial K) (wronskianRows d φ n) := by
    intro n
    induction n with
    | zero =>
      refine Submodule.subset_span ⟨0, by simp, ?_⟩
      ext1 l
      simp
    | succ n ih =>
      have := derivative_mem_span_wronskianRows d φ n ih
      simpa only [Function.iterate_succ_apply'] using this
  have hn : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hrow : (fun l => Polynomial.hasseDeriv n (kroneckerSubst K p d (φ l))) =
      Polynomial.C ((n.factorial : K)⁻¹) •
        fun l => Polynomial.derivative^[n] (kroneckerSubst K p d (φ l)) := by
    ext1 l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul,
      ← mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, inv_mul_cancel₀ hn,
      Polynomial.C_1, one_mul]
  rw [hrow]
  exact Submodule.smul_mem _ _ (hiter n)

/-- **Generalised Wronskians.**  Let `φ 0, …, φ (k - 1)` be polynomials in `p` variables over a
field `K` of characteristic zero that are linearly independent over `K`.  Then there are
multi-indices `I 0, …, I (k - 1)`, with `I i` of degree at most `i`, such that the determinant of
the matrix of the Hasse derivatives `hasseDeriv (I i) (φ l)` is not zero. -/
theorem exists_det_hasseDeriv_ne_zero (φ : Fin k → MvPolynomial (Fin p) K)
    (hφ : LinearIndependent K φ) :
    ∃ I : Fin k → (Fin p →₀ ℕ), (∀ i, (I i).degree ≤ i) ∧
      (Matrix.of fun i l : Fin k => hasseDeriv (I i) (φ l)).det ≠ 0 := by
  classical
  set m : ℕ := Finset.univ.sup fun l => (φ l).totalDegree with hm
  set s := kroneckerSubst K p (m + 1) with hs
  -- the substitution is injective on the span of the family
  have hspan : Submodule.span K (Set.range φ) ≤ restrictDegree (Fin p) K m := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, mem_restrictDegree]
    intro J hJ i
    calc J i ≤ J.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          exact Finset.single_le_sum (f := fun i => J i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
      _ ≤ (φ l).totalDegree := le_totalDegree hJ
      _ ≤ m := Finset.le_sup (f := fun l => (φ l).totalDegree) (Finset.mem_univ l)
  have hinj : Set.InjOn s.toLinearMap (Submodule.span K (Set.range φ)) := by
    intro x hx y hy hxy
    have h0 : s (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (eq_zero_of_kroneckerSubst (hspan (Submodule.sub_mem _ hx hy)) h0)
  have hlin : LinearIndependent K fun l => s (φ l) := hφ.map_injOn s.toLinearMap hinj
  -- the Wronskian of the substituted family
  have hW := Polynomial.det_hasseDeriv_ne_zero (fun l => s (φ l)) hlin
  rw [← Matrix.det_transpose] at hW
  obtain ⟨M', hM', hdet⟩ := Matrix.exists_det_ne_zero_of_mem_span
    (fun j : Fin k => wronskianRows (m + 1) φ (j : ℕ)) _
    (fun j => hasseDeriv_mem_span_wronskianRows (m + 1) φ (j : ℕ)) hW
  choose I hI hrow using hM'
  refine ⟨I, hI, fun h0 => hdet ?_⟩
  have hmap : M' = s.toRingHom.mapMatrix (Matrix.of fun i l : Fin k => hasseDeriv (I i) (φ l)) := by
    ext i l
    rw [hrow i]
    rfl
  rw [hmap, ← RingHom.map_det, h0, map_zero]

end GeneralWronskian

end MvPolynomial
