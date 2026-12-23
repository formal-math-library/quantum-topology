/-
Lemmas on the quantum representation of the four-punctured sphere: matrices of words, change of
the root of unity, and the homological representation at the primitive eighth roots of unity.
-/
import Canon.QuantumRep.SphereFour
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Lemmas on the quantum representation of the four-punctured sphere

The matrix of a word in the half-twists is the value at the parameter `A` of a matrix over the
integer Laurent polynomials.  The first part of this file does not mention quantum
representations:

* `LaurentPolynomial.eval₂_eq_zero_of_isPrimitiveRoot`: an integer Laurent polynomial vanishing
  at one primitive `m`-th root of unity of `ℂ` vanishes at all of them.
* `LaurentPolynomial.continuous_eval₂`: evaluation of a Laurent polynomial is continuous on `ℂˣ`.
* `Units.exists_pos_forall_lt_norm_of_continuous`: a strict lower bound for the norm of a
  continuous function on `ℂˣ` persists near a point.
* `Matrix.norm_trace_sq_le_of_pow_eq_smul`: a two-by-two complex matrix with a scalar positive
  power has `‖tr ^ 2‖ ≤ 4 ‖det‖`.
* `Nat.exists_coprime_two_mul_near_quarter`: there is `k` prime to `2 p` with `4 k` within `8` of
  `p` or of `3 p`.
* `Complex.exists_isPrimitiveRoot_near_eighth`: there is a primitive `2 p`-th root of unity
  within `2 π / p` of `exp (π i / 4)` or of `exp (3 π i / 4)`.

The second part proves

* the values of the representation on words (`QuantumRep.SphereFour.rep_mk`,
  `QuantumRep.SphereFour.rep_halfTwist`);
* that the bracket form is non-degenerate at the primitive `2p`-th roots of unity with `p ≥ 7`
  (`QuantumRep.SphereFour.radical_eq_bot_of_isPrimitiveRoot`);
* that a word of finite order in the representation has a matrix with a scalar power, and that
  this passes from one primitive root of unity to another of the same order
  (`QuantumRep.SphereFour.exists_wordMatrix_pow_eq_smul`,
  `QuantumRep.SphereFour.exists_wordMatrix_pow_eq_smul_of_isPrimitiveRoot`);
* that at a primitive eighth root of unity the matrix of a word is, up to a scalar, conjugate
  to its matrix in `SL₂(ℤ)` (`QuantumRep.SphereFour.wordMatrix_eq_smul_homologyMatrix`), so that
  the Laurent polynomial `tr² / det` of the word takes the value `tr²` of that matrix
  (`QuantumRep.SphereFour.eval₂_traceSqDivDet_of_pow_four`).
-/

/-! ### Roots of unity, Laurent polynomials and matrices with a scalar power -/

/-- An integer Laurent polynomial that vanishes at one primitive `m`-th root of unity of `ℂ`
vanishes at all of them. -/
theorem LaurentPolynomial.eval₂_eq_zero_of_isPrimitiveRoot {m : ℕ} (hm : 0 < m) {A A' : ℂˣ}
    (hA : IsPrimitiveRoot A m) (hA' : IsPrimitiveRoot A' m) (f : LaurentPolynomial ℤ)
    (h : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A f = 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A' f = 0 := by
  obtain ⟨n, g, hg⟩ := f.exists_T_pow
  have hAc : IsPrimitiveRoot (A : ℂ) m := IsPrimitiveRoot.coe_units_iff.mpr hA
  have hAc' : IsPrimitiveRoot (A' : ℂ) m := IsPrimitiveRoot.coe_units_iff.mpr hA'
  have h1 : Polynomial.aeval (A : ℂ) g = 0 := by
    have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A) hg
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, h, zero_mul] at this
    rw [Polynomial.aeval_def]
    exact this
  have h2 : minpoly ℤ (A : ℂ) ∣ g := minpoly.isIntegrallyClosed_dvd (hAc.isIntegral hm) h1
  rw [← Polynomial.cyclotomic_eq_minpoly hAc hm, Polynomial.cyclotomic_eq_minpoly hAc' hm] at h2
  obtain ⟨q, rfl⟩ := h2
  have h3 : Polynomial.eval₂ (Int.castRingHom ℂ) (A' : ℂ) (minpoly ℤ (A' : ℂ) * q) = 0 := by
    have h4 : Polynomial.aeval (A' : ℂ) (minpoly ℤ (A' : ℂ) * q) = 0 := by
      rw [map_mul, minpoly.aeval, zero_mul]
    rw [Polynomial.aeval_def] at h4
    exact h4
  have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A') hg
  rw [LaurentPolynomial.eval₂_toLaurent, map_mul, h3, LaurentPolynomial.eval₂_T] at this
  exact (mul_eq_zero.mp this.symm).resolve_right (Units.ne_zero _)

/-- Evaluation of an integer Laurent polynomial is continuous on the units of `ℂ`. -/
theorem LaurentPolynomial.continuous_eval₂ (f : LaurentPolynomial ℤ) :
    Continuous fun A : ℂˣ => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [LaurentPolynomial.eval₂_C_mul_T]
    exact continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))

/-- If a positive power of a complex two-by-two matrix is a scalar matrix, the square of its
trace is at most four times its determinant, in norm. -/
theorem Matrix.norm_trace_sq_le_of_pow_eq_smul (M : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (h : M ^ n = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖M.trace ^ 2‖ ≤ 4 * ‖M.det‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace ^ 2 - 4 * M.det) (n := 2) (by norm_num)
  -- the two eigenvalues
  have key : ∀ l : ℂ, l ^ 2 - M.trace * l + M.det = 0 → l ^ n = c := by
    intro l hl
    have hdet : (M - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [Matrix.det_fin_two]
      rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hl
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
        sub_zero]
      linear_combination hl
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv' : M.mulVec v = l • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
      exact hMv
    have hpow : ∀ k : ℕ, (M ^ k).mulVec v = l ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hMv', Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have h2 := hpow n
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have h3 : (c - l ^ n) • v = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact (sub_eq_zero.mp h4).symm
    · exact absurd h4 hv
  have h1 := key ((M.trace + s) / 2) (by linear_combination (1 / 4 : ℂ) * hs)
  have h2 := key ((M.trace - s) / 2) (by linear_combination (1 / 4 : ℂ) * hs)
  have hnorm : ‖(M.trace + s) / 2‖ = ‖(M.trace - s) / 2‖ := by
    have : ‖(M.trace + s) / 2‖ ^ n = ‖(M.trace - s) / 2‖ ^ n := by
      rw [← norm_pow, ← norm_pow, h1, h2]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp this
  have htr : M.trace = (M.trace + s) / 2 + (M.trace - s) / 2 := by ring
  have hdet : M.det = (M.trace + s) / 2 * ((M.trace - s) / 2) := by
    linear_combination (1 / 4 : ℂ) * hs
  rw [norm_pow, hdet, norm_mul, ← hnorm]
  have hle : ‖M.trace‖ ≤ 2 * ‖(M.trace + s) / 2‖ := by
    calc ‖M.trace‖ = ‖(M.trace + s) / 2 + (M.trace - s) / 2‖ := by rw [← htr]
      _ ≤ ‖(M.trace + s) / 2‖ + ‖(M.trace - s) / 2‖ := norm_add_le _ _
      _ = 2 * ‖(M.trace + s) / 2‖ := by rw [← hnorm]; ring
  nlinarith [norm_nonneg M.trace, norm_nonneg ((M.trace + s) / 2)]

/-- A continuous function on the units of `ℂ` whose value at `B` has norm above `c` keeps norm
above `c` at all units close to `B` in `ℂ`. -/
theorem Units.exists_pos_forall_lt_norm_of_continuous {F : ℂˣ → ℂ} (hF : Continuous F) (B : ℂˣ)
    {c : ℝ} (h : c < ‖F B‖) : ∃ ε > 0, ∀ A : ℂˣ, ‖(A : ℂ) - B‖ < ε → c < ‖F A‖ := by
  have hopen : IsOpen {A : ℂˣ | c < ‖F A‖} := isOpen_lt continuous_const hF.norm
  obtain ⟨V, hV, hVU⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp hopen
  have hB : (B : ℂ) ∈ V := by
    have : B ∈ Units.val ⁻¹' V := by rw [hVU]; exact h
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hB
  refine ⟨ε, hε, fun A hA => ?_⟩
  have : A ∈ Units.val ⁻¹' V := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [hVU] at this
  exact this

/-- Two natural numbers with `a * k = b * p + 1` are coprime. -/
theorem Nat.coprime_of_mul_eq_mul_add_one {k p a b : ℕ} (h : a * k = b * p + 1) :
    Nat.Coprime k p := by
  apply Nat.coprime_of_dvd'
  intro d _ hdk hdp
  have h1 : d ∣ b * p + 1 := h ▸ hdk.mul_left a
  exact (Nat.dvd_add_right (hdp.mul_left b)).mp h1

/-- Two natural numbers with `a * k + 1 = b * p` are coprime. -/
theorem Nat.coprime_of_mul_add_one_eq_mul {k p a b : ℕ} (h : a * k + 1 = b * p) :
    Nat.Coprime k p := by
  apply Nat.coprime_of_dvd'
  intro d _ hdk hdp
  have h1 : d ∣ a * k + 1 := h ▸ hdp.mul_left b
  exact (Nat.dvd_add_right (hdk.mul_left a)).mp h1

/-- For every positive `p` there is `k` prime to `2 * p` with `4 * k` within `8` of `p` or of
`3 * p`. -/
theorem Nat.exists_coprime_two_mul_near_quarter (p : ℕ) (hp : 0 < p) :
    ∃ k : ℕ, Nat.Coprime k (2 * p) ∧
      ((4 * k ≤ p + 8 ∧ p ≤ 4 * k + 8) ∨ (4 * k ≤ 3 * p + 8 ∧ 3 * p ≤ 4 * k + 8)) := by
  have odd_mul : ∀ {k q : ℕ}, Odd k → Nat.Coprime k q → Nat.Coprime k (2 * q) :=
    fun hk hq => Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hk) hq
  obtain ⟨m, s, hs, rfl⟩ : ∃ m s, s < 4 ∧ p = 4 * m + s :=
    ⟨p / 4, p % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 4).symm⟩
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · interval_cases s
    · -- p = 8 j, k = 2 j + 1
      refine ⟨j + j + 1, ?_, Or.inl ⟨by omega, by omega⟩⟩
      have h8 : 2 * (4 * (j + j) + 0) = 2 ^ 4 * j := by ring
      rw [h8]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right 4 (Nat.coprime_two_right.mpr ⟨j, by ring⟩))
        (Nat.coprime_of_mul_eq_mul_add_one (a := 1) (b := 2) (by ring))
    · -- p = 8 j + 1, k = 6 j + 1
      refine ⟨3 * (j + j) + 1, odd_mul ⟨3 * j, by ring⟩
        (Nat.coprime_of_mul_eq_mul_add_one (a := 4) (b := 3) (by ring)),
        Or.inr ⟨by omega, by omega⟩⟩
    · -- p = 8 j + 2, k = 2 j + 1
      refine ⟨j + j + 1, ?_, Or.inl ⟨by omega, by omega⟩⟩
      have h8 : 2 * (4 * (j + j) + 2) = 2 ^ 2 * (2 * (j + j) + 1) := by ring
      rw [h8]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr ⟨j, by ring⟩))
        (Nat.coprime_of_mul_eq_mul_add_one (a := 2) (b := 1) (by ring))
    · -- p = 8 j + 3, k = 2 j + 1
      refine ⟨j + j + 1, odd_mul ⟨j, by ring⟩
        (Nat.coprime_of_mul_eq_mul_add_one (a := 4) (b := 1) (by ring)),
        Or.inl ⟨by omega, by omega⟩⟩
  · interval_cases s
    · -- p = 8 j + 4, k = 2 j + 3
      refine ⟨2 * j + 1 + 2, ?_, Or.inl ⟨by omega, by omega⟩⟩
      have h8 : 2 * (4 * (2 * j + 1) + 0) = 2 ^ 3 * (2 * j + 1) := by ring
      rw [h8]
      exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right 3 (Nat.coprime_two_right.mpr ⟨j + 1, by ring⟩))
        (Nat.coprime_of_mul_eq_mul_add_one (a := j + 1) (b := j + 2) (by ring))
    · -- p = 8 j + 5, k = 2 j + 1
      refine ⟨2 * j + 1, odd_mul ⟨j, by ring⟩
        (Nat.coprime_of_mul_add_one_eq_mul (a := 4) (b := 1) (by ring)),
        Or.inl ⟨by omega, by omega⟩⟩
    · -- p = 8 j + 6, k = 2 j + 1
      refine ⟨2 * j + 1, ?_, Or.inl ⟨by omega, by omega⟩⟩
      have h8 : 2 * (4 * (2 * j + 1) + 2) = 2 ^ 2 * (2 * (2 * j + 1) + 1) := by ring
      rw [h8]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr ⟨j, by ring⟩))
        (Nat.coprime_of_mul_add_one_eq_mul (a := 2) (b := 1) (by ring))
    · -- p = 8 j + 7, k = 6 j + 5
      refine ⟨3 * (2 * j + 1) + 2, odd_mul ⟨3 * j + 2, by ring⟩
        (Nat.coprime_of_mul_add_one_eq_mul (a := 4) (b := 3) (by ring)),
        Or.inr ⟨by omega, by omega⟩⟩

/-- The distance between two points of the unit circle is at most the difference of their
arguments. -/
theorem Complex.norm_exp_mul_I_sub_exp_mul_I_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- For every positive `p` there is a primitive `2 * p`-th root of unity at distance at most
`2 * π / p` from `exp (π i / 4)` or from `exp (3 π i / 4)`. -/
theorem Complex.exists_isPrimitiveRoot_near_eighth (p : ℕ) (hp : 0 < p) :
    ∃ A : ℂˣ, IsPrimitiveRoot A (2 * p) ∧
      (‖(A : ℂ) - Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)‖ ≤ 2 * Real.pi / p ∨
        ‖(A : ℂ) - Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I)‖ ≤ 2 * Real.pi / p) := by
  obtain ⟨k, hk, hwin⟩ := Nat.exists_coprime_two_mul_near_quarter p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hprim := Complex.isPrimitiveRoot_exp_of_coprime k (2 * p) (by omega) hk
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k / (2 * p : ℕ))) =
      Complex.exp ((Real.pi * k / p : ℝ) * Complex.I) := by
    congr 1
    push_cast
    field_simp
  rw [hexp] at hprim
  refine ⟨Units.mk0 _ (Complex.exp_ne_zero _), IsPrimitiveRoot.coe_units_iff.mp hprim, ?_⟩
  rw [Units.val_mk0]
  have hpi := Real.pi_pos
  rcases hwin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine (Complex.norm_exp_mul_I_sub_exp_mul_I_le _ _).trans ?_
    have h1' : (4 * k : ℝ) ≤ p + 8 := by exact_mod_cast h1
    have h2' : (p : ℝ) ≤ 4 * k + 8 := by exact_mod_cast h2
    have heq : Real.pi * k / p - Real.pi / 4 = Real.pi * (4 * k - p) / (4 * p) := by
      field_simp
    rw [heq, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < 4 * p),
      div_le_div_iff₀ (by positivity) hp']
    have habs : |(4 * k - p : ℝ)| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left habs hpi.le]
  · right
    refine (Complex.norm_exp_mul_I_sub_exp_mul_I_le _ _).trans ?_
    have h1' : (4 * k : ℝ) ≤ 3 * p + 8 := by exact_mod_cast h1
    have h2' : (3 * p : ℝ) ≤ 4 * k + 8 := by exact_mod_cast h2
    have heq : Real.pi * k / p - 3 * Real.pi / 4 = Real.pi * (4 * k - 3 * p) / (4 * p) := by
      field_simp
    rw [heq, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < 4 * p),
      div_le_div_iff₀ (by positivity) hp']
    have habs : |(4 * k - 3 * p : ℝ)| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left habs hpi.le]

open LaurentPolynomial

namespace QuantumRep

namespace SphereFour

variable {K : Type*} [Field K]

/-! ### Words and their matrices -/

/-- The matrix of the half-twists `σ₁` and `σ₃` with the parameter of the bracket as an
indeterminate, as an invertible matrix over the integer Laurent polynomials. -/
noncomputable def laurentOuter : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ where
  val := !![-T (-3), T (-1); 0, T 1]
  inv := !![-T 3, T 1; 0, T (-1)]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, zero_add, add_zero, ← T_add]
    norm_num
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, zero_add, add_zero, ← T_add]
    norm_num

/-- The matrix of the half-twist `σ₂` with the parameter of the bracket as an indeterminate, as
an invertible matrix over the integer Laurent polynomials. -/
noncomputable def laurentInner : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ where
  val := !![T 1, 0; T (-1), -T (-3)]
  inv := !![T (-1), 0; T 1, -T 3]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, zero_add, add_zero, ← T_add]
    norm_num
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, zero_add, add_zero, ← T_add]
    norm_num

/-- The matrix of a word in the half-twists over the integer Laurent polynomials, as a
homomorphism to the invertible matrices. -/
noncomputable def laurentWord : FreeGroup (Fin 3) →* (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ :=
  FreeGroup.lift fun i => if i = 1 then laurentInner else laurentOuter

/-- The matrix of a word in the half-twists at the parameter `A`: the value at `A` of its matrix
over the Laurent polynomials. -/
noncomputable def wordMatrix (A : Kˣ) : FreeGroup (Fin 3) →* (Matrix (Fin 2) (Fin 2) K)ˣ :=
  (Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom K) A).mapMatrix (m := Fin 2) :
    Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] →* Matrix (Fin 2) (Fin 2) K)).comp laurentWord

theorem wordMatrix_apply (A : Kˣ) (w : FreeGroup (Fin 3)) :
    ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
      ((laurentWord w : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).map
        (LaurentPolynomial.eval₂ (Int.castRingHom K) A) :=
  rfl

/-- The matrix of a one-letter word is the matrix of the half-twist. -/
theorem wordMatrix_of (A : Kˣ) (i : Fin 3) :
    ((wordMatrix A (FreeGroup.of i) : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
      halfTwistMatrix (A : K) i := by
  have hA : (A : K) ≠ 0 := A.ne_zero
  rw [wordMatrix_apply, laurentWord, FreeGroup.lift_apply_of]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [laurentInner, laurentOuter, halfTwistMatrix, cupCap, peripheralValue] <;>
    field_simp <;> ring

/-! ### The representation on words -/

/-- The automorphism of the state space given by a word in the half-twists. -/
noncomputable def wordAut (A : Kˣ) :
    FreeGroup (Fin 3) →* (StateSpace A ≃ₗ[K] StateSpace A) :=
  FreeGroup.lift (halfTwistAut A)

/-- The representation sends the class of a word to the class of its automorphism. -/
theorem rep_mk (A : Kˣ) (w : FreeGroup (Fin 3)) :
    rep A (Surface.SphereFour.Mod.mk w) = QuotientGroup.mk (wordAut A w) := by
  have h : (rep A).comp Surface.SphereFour.Mod.mk =
      (QuotientGroup.mk' (Subgroup.center (StateSpace A ≃ₗ[K] StateSpace A))).comp
        (wordAut A) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, wordAut, FreeGroup.lift_apply_of, QuotientGroup.mk'_apply]
    exact PresentedGroup.toGroup.of (lift_halfTwistAut_eq_one A)
  exact DFunLike.congr_fun h w

/-- The representation sends a half-twist to the class of its automorphism. -/
theorem rep_halfTwist (A : Kˣ) (i : Fin 3) :
    rep A (Surface.SphereFour.halfTwist i) = QuotientGroup.mk (halfTwistAut A i) := by
  rw [Surface.SphereFour.halfTwist, rep_mk, wordAut, FreeGroup.lift_apply_of]

/-- The automorphism of a word acts on classes of vectors through the matrix of the word. -/
theorem wordAut_mk (A : Kˣ) (w : FreeGroup (Fin 3)) (x : Fin 2 → K) :
    wordAut A w (StateSpace.mk A x) =
      StateSpace.mk A
        (((wordMatrix A w : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).mulVec x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of i => rw [wordAut, FreeGroup.lift_apply_of, halfTwistAut_mk, wordMatrix_of]
  | inv_of i ih =>
    apply (wordAut A (FreeGroup.of i)).injective
    rw [ih, Matrix.mulVec_mulVec, map_inv (wordMatrix A), Units.mul_inv, Matrix.one_mulVec,
      map_inv (wordAut A), ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl
  | mul v w hv hw =>
    rw [map_mul, map_mul, LinearEquiv.mul_apply, hw, hv, Matrix.mulVec_mulVec, Units.val_mul]

/-! ### Non-degenerate parameters -/

/-- The bracket form is non-degenerate when the value `δ` of a closed curve is neither `0` nor a
square root of `1`. -/
theorem radical_eq_bot {A : K} (h0 : peripheralValue A 0 ≠ 0)
    (h1 : peripheralValue A 0 ^ 2 ≠ 1) : radical A = ⊥ := by
  rw [radical, Matrix.ker_toLin'_eq_bot_iff]
  intro v hv
  by_contra hne
  have hdet : (gram A).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩
  rw [gram, Matrix.det_fin_two_of] at hdet
  have h : peripheralValue A 0 ^ 2 * (peripheralValue A 0 ^ 2 - 1) = 0 := by
    linear_combination hdet
  rcases mul_eq_zero.mp h with h | h
  · exact h0 (pow_eq_zero_iff two_ne_zero |>.mp h)
  · exact h1 (sub_eq_zero.mp h)

/-- When the bracket form is non-degenerate, distinct vectors have distinct classes. -/
theorem StateSpace.mk_injective {A : Kˣ} (h : radical (A : K) = ⊥) :
    Function.Injective (StateSpace.mk A) := by
  intro x y hxy
  have h1 : x - y ∈ radical (A : K) := (Submodule.Quotient.eq (radical (A : K))).mp hxy
  rw [h, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1

/-- At a primitive `2p`-th root of unity with `p ≥ 7` the bracket form is non-degenerate. -/
theorem radical_eq_bot_of_isPrimitiveRoot {A : K} {p : ℕ} (hp : 7 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) : radical A = ⊥ := by
  have hA0 : A ≠ 0 := hA.ne_zero (by omega)
  have hne : ∀ l : ℕ, 0 < l → l < 14 → A ^ l ≠ 1 := by
    intro l hl hl' h
    have := Nat.le_of_dvd hl ((hA.pow_eq_one_iff_dvd l).mp h)
    omega
  have hval : peripheralValue A 0 = -(A ^ 2 + A⁻¹ ^ 2) := by simp [peripheralValue]
  apply radical_eq_bot
  · intro h
    rw [hval] at h
    apply hne 8 (by norm_num) (by norm_num)
    have h4 : A ^ 4 = -1 := by
      field_simp at h
      linear_combination -h
    calc A ^ 8 = (A ^ 4) ^ 2 := by ring
      _ = 1 := by rw [h4]; norm_num
  · intro h
    rw [hval] at h
    apply hne 12 (by norm_num) (by norm_num)
    have h8 : A ^ 8 + A ^ 4 + 1 = 0 := by
      field_simp at h
      linear_combination h
    linear_combination (A ^ 4 - 1) * h8

/-- If the bracket form is non-degenerate and the `n`-th power of the image of a word under the
representation is trivial, then the `n`-th power of the matrix of the word is a scalar matrix. -/
theorem exists_wordMatrix_pow_eq_smul {A : Kˣ} (hrad : radical (A : K) = ⊥)
    (w : FreeGroup (Fin 3)) (n : ℕ) (h : rep A (Surface.SphereFour.Mod.mk w) ^ n = 1) :
    ∃ c : K, ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) ^ n =
      c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [← map_pow, ← map_pow, rep_mk, QuotientGroup.eq_one_iff, LinearEquiv.mem_center_iff] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← map_pow]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  apply StateSpace.mk_injective hrad
  have := ha (StateSpace.mk A x)
  rw [wordAut_mk] at this
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  exact this

/-! ### Change of the root of unity -/

/-- Whether a power of the matrix of a word is a scalar matrix does not depend on the choice of
the primitive `m`-th root of unity. -/
theorem exists_wordMatrix_pow_eq_smul_of_isPrimitiveRoot {m : ℕ} (hm : 0 < m) {A A' : ℂˣ}
    (hA : IsPrimitiveRoot A m) (hA' : IsPrimitiveRoot A' m) (w : FreeGroup (Fin 3)) (n : ℕ)
    {c : ℂ} (h : ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ c' : ℂ, ((wordMatrix A' w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
      c' • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set L : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
    ((laurentWord (w ^ n) : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) with hL
  have hpow : ∀ B : ℂˣ,
      ((wordMatrix B w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
        L.map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) B) := by
    intro B
    rw [← Units.val_pow_eq_pow_val, ← map_pow, wordMatrix_apply]
  rw [hpow] at h
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e00 := congrFun (congrFun h 0) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero]
    at e01 e10 e00 e11
  have t01 := LaurentPolynomial.eval₂_eq_zero_of_isPrimitiveRoot hm hA hA' _ e01
  have t10 := LaurentPolynomial.eval₂_eq_zero_of_isPrimitiveRoot hm hA hA' _ e10
  have t00 := LaurentPolynomial.eval₂_eq_zero_of_isPrimitiveRoot hm hA hA' (L 0 0 - L 1 1)
    (by rw [map_sub, e00, e11, sub_self])
  rw [map_sub, sub_eq_zero] at t00
  refine ⟨LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A' (L 0 0), ?_⟩
  rw [hpow]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [t01, t10, t00]

/-! ### The quotient of the squared trace by the determinant -/

/-- The Laurent polynomial `tr² / det` of the matrix of a word. -/
noncomputable def traceSqDivDet (w : FreeGroup (Fin 3)) : ℤ[T;T⁻¹] :=
  ((laurentWord w : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).trace ^ 2 *
    (((laurentWord w)⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]).det

/-- The value of `tr² / det` at `A` is computed from the matrix of the word at `A`. -/
theorem eval₂_traceSqDivDet (A : Kˣ) (w : FreeGroup (Fin 3)) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) A (traceSqDivDet w) =
      ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).trace ^ 2 *
        (((wordMatrix A w)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).det := by
  rw [traceSqDivDet, map_mul, map_pow, AddMonoidHom.map_trace, RingHom.map_det, ← map_inv,
    ← map_inv (wordMatrix A), wordMatrix_apply]
  rfl

/-- If a positive power of the matrix of a word at `A` is a scalar matrix, then `tr² / det` has
norm at most four at `A`. -/
theorem norm_eval₂_traceSqDivDet_le {A : ℂˣ} (w : FreeGroup (Fin 3)) {n : ℕ} (hn : 0 < n) {c : ℂ}
    (h : ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (traceSqDivDet w)‖ ≤ 4 := by
  rw [eval₂_traceSqDivDet, norm_mul]
  have h1 := Matrix.norm_trace_sq_le_of_pow_eq_smul _ hn h
  have hdet : ((wordMatrix A w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det *
      (((wordMatrix A w)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hn1 := congrArg norm hdet
  rw [norm_mul, norm_one] at hn1
  have hpos : 0 ≤ ‖(((wordMatrix A w)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ).det‖ := norm_nonneg _
  calc _ ≤ 4 * ‖((wordMatrix A w : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det‖ *
        ‖(((wordMatrix A w)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det‖ :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = 4 := by rw [mul_assoc, hn1, mul_one]

/-! ### Eighth roots of unity: the homological representation -/

/-- The scalar of a word at the parameter `B`: the product of one factor `B` for each letter
and one factor `B⁻¹` for each inverse letter. -/
noncomputable def wordScalar (B : Kˣ) : FreeGroup (Fin 3) →* Kˣ :=
  FreeGroup.lift fun _ => B

/-- The diagonal matrix with entries `1` and `B ^ 2`. -/
noncomputable def diagSq (B : Kˣ) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := !![1, 0; 0, ((B ^ 2 : Kˣ) : K)]
  inv := !![1, 0; 0, (((B ^ 2)⁻¹ : Kˣ) : K)]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp

/-- At a primitive eighth root of unity `B` the matrix of a word is, up to the scalar of the
word, conjugate to its matrix in `SL₂(ℤ)`: the representation is the homological
representation of the double cover torus. -/
theorem wordMatrix_eq_smul_homologyMatrix {B : Kˣ} (hB : (B : K) ^ 4 = -1)
    (w : FreeGroup (Fin 3)) :
    ((wordMatrix B w : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
      ((wordScalar B w : Kˣ) : K) •
        ((diagSq B : Matrix (Fin 2) (Fin 2) K) *
          (Surface.SphereFour.homologyMatrix w).1.map (Int.castRingHom K) *
          ((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)) := by
  have hgen : ∀ i : Fin 3,
      ((wordMatrix B (FreeGroup.of i) : (Matrix (Fin 2) (Fin 2) K)ˣ) :
        Matrix (Fin 2) (Fin 2) K) =
      ((wordScalar B (FreeGroup.of i) : Kˣ) : K) •
        ((diagSq B : Matrix (Fin 2) (Fin 2) K) *
          (Surface.SphereFour.homologyMatrix (FreeGroup.of i)).1.map (Int.castRingHom K) *
          ((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)) := by
    intro i
    have hB0 : (B : K) ≠ 0 := B.ne_zero
    rw [wordMatrix_of, wordScalar, FreeGroup.lift_apply_of, Surface.SphereFour.homologyMatrix,
      FreeGroup.lift_apply_of]
    have h2 : (B : K)⁻¹ ^ 2 = -(B : K) ^ 2 := by
      field_simp
      linear_combination hB
    have h1 : (B : K)⁻¹ = -(B : K) ^ 3 := by
      field_simp
      linear_combination hB
    have hval : peripheralValue (B : K) 0 = -((B : K) ^ 2 + (B : K)⁻¹ ^ 2) := by
      simp [peripheralValue]
    have hd : ((diagSq B : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; 0, (B : K) ^ 2] := by
      simp [diagSq]
    have hd' : (((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; 0, -(B : K) ^ 2] := by
      rw [← h2, inv_pow, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val]
      rfl
    have e1 : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) =
        !![1, 0; -1, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have e2 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) =
        !![1, 1; 0, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [hd, hd', halfTwistMatrix, cupCap, hval, h2, h1]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, e2, Matrix.mul_fin_two,
        Matrix.one_fin_two]
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> first | ring1 | linear_combination (B : K) * hB
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, e1, Matrix.mul_fin_two, Matrix.one_fin_two]
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> first | ring1 | linear_combination (B : K) * hB
    · have h21 : ((⟨2, by decide⟩ : Fin 3) = 1) = False := by decide
      simp only [h21, ↓reduceIte, e2, Matrix.mul_fin_two, Matrix.one_fin_two]
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> first | ring1 | linear_combination (B : K) * hB
  have hconj : ∀ X Y : Matrix (Fin 2) (Fin 2) K,
      (diagSq B : Matrix (Fin 2) (Fin 2) K) * X * ((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) *
        ((diagSq B : Matrix (Fin 2) (Fin 2) K) * Y *
          ((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)) =
      (diagSq B : Matrix (Fin 2) (Fin 2) K) * (X * Y) *
        ((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) := by
    intro X Y
    simp only [mul_assoc]
    rw [← mul_assoc (((diagSq B)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K),
      Units.inv_mul, one_mul]
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact hgen i
  | inv_of i ih =>
    rw [map_inv (wordMatrix B)]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [ih, map_inv, map_inv, smul_mul_smul_comm, hconj, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
      mul_one, Units.mul_inv]
  | mul v w hv hw =>
    rw [map_mul, Units.val_mul, hv, hw, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm,
      hconj, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]

/-- At a primitive eighth root of unity `B` the value of `tr² / det` on a word is the square of
the trace of its matrix in `SL₂(ℤ)`. -/
theorem eval₂_traceSqDivDet_of_pow_four {B : Kˣ} (hB : (B : K) ^ 4 = -1)
    (w : FreeGroup (Fin 3)) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) B (traceSqDivDet w) =
      ((Surface.SphereFour.homologyMatrix w).1.trace : K) ^ 2 := by
  have hdet : ∀ v : FreeGroup (Fin 3),
      ((wordMatrix B v : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K).det =
        ((wordScalar B v : Kˣ) : K) ^ 2 := by
    intro v
    rw [wordMatrix_eq_smul_homologyMatrix hB, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_units_conj, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      (Surface.SphereFour.homologyMatrix v).2, map_one, mul_one]
  rw [eval₂_traceSqDivDet, ← map_inv (wordMatrix B), hdet, wordMatrix_eq_smul_homologyMatrix hB,
    Matrix.trace_smul, Matrix.trace_units_conj, ← AddMonoidHom.map_trace, map_inv,
    Units.val_inv_eq_inv_val, smul_eq_mul]
  have h0 : ((wordScalar B w : Kˣ) : K) ≠ 0 := (wordScalar B w).ne_zero
  simp only [eq_intCast]
  field_simp

end SphereFour

end QuantumRep
