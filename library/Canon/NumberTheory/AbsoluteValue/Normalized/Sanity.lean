import Canon.NumberTheory.AbsoluteValue.Normalized
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.RootsOfUnity.Complex

open Polynomial Complex NumberField

/-- `X² - 2` is irreducible over `ℚ`, because `2` is not a rational square. -/
theorem irreducible_X_sq_sub_two : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have h : (√2 : ℝ) = ((|b| : ℚ) : ℝ) := by
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hb.symm
  exact irrational_sqrt_two.ne_rat _ h

instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨irreducible_X_sq_sub_two⟩

/-- A complex number whose square is `2` is real. -/
theorem conj_eq_self_of_sq_eq_two {z : ℂ} (hz : z ^ 2 = 2) : (starRingEnd ℂ) z = z := by
  rw [Complex.conj_eq_iff_im]
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im] at hre him
  norm_num at hre him
  rcases mul_self_eq_zero.mp (by nlinarith : z.im * z.im = 0) with h
  exact h

/-- The trivial absolute value on `ℚ` takes the value `1` at `1/2` and `0` at `0`.
Catalogue: nt-def-trivial-absolute-value. -/
theorem trivial_rat_values :
    (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) (1 / 2) = 1 ∧
      (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) 0 = 0 :=
  ⟨AbsoluteValue.trivial_apply (by norm_num), map_zero _⟩

/-- The absolute value attached to the embedding `ℚ → ℂ` is the usual absolute value `|·|_∞`.
Catalogue: nt-con-archimedean-absolute-value-from-an-embedding. -/
theorem place_ratCast_eq_real : NumberField.place (Rat.castHom ℂ) = Rat.AbsoluteValue.real := by
  ext x
  simp [NumberField.place_apply, Complex.norm_ratCast]

/-- Complex conjugate embeddings define the same absolute value.
Catalogue: nt-con-archimedean-absolute-value-from-an-embedding. -/
theorem place_conj_eq_place_id :
    NumberField.place (starRingEnd ℂ) = NumberField.place (RingHom.id ℂ) := by
  ext x
  simp [NumberField.place_apply]

/-- `|-3/2|_∞ = 3/2` and `|2|_2 = 1/2`: the normalized archimedean and `2`-adic absolute values.
Catalogue: nt-def-normalized-absolute-values-on. -/
theorem real_padic_values :
    Rat.AbsoluteValue.real (-3 / 2) = 3 / 2 ∧ Rat.AbsoluteValue.padic 2 2 = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [Rat.AbsoluteValue.real_eq_abs]
    norm_num
  · rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    push_cast at this
    rw [this]
    norm_num

/-- The Gauss norm of `3X + 6` over `ℚ` for `|·|_∞` is `6`: the largest coefficient, not the sum
`9` and not the leading coefficient `3`.
Catalogue: nt-def-gauss-norm. -/
theorem gaussNorm_three_X_add_six :
    (C 3 * X + C 6 : ℚ[X]).gaussNorm Rat.AbsoluteValue.real 1 = 6 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm Rat.AbsoluteValue.real 1 (C 3 * X + C 6 : ℚ[X])
    rw [hi, one_pow, mul_one, coeff_add, coeff_C_mul_X, coeff_C]
    rcases eq_or_ne i 1 with rfl | h1
    · norm_num
    · rcases eq_or_ne i 0 with rfl | h0
      · norm_num
      · simp [h1, h0]
  · have := le_gaussNorm Rat.AbsoluteValue.real (C 3 * X + C 6 : ℚ[X]) zero_le_one 0
    simpa using this

/-- `ℚ` is totally real.
Catalogue: nt-def-totally-real-field. -/
theorem isTotallyReal_rat : IsTotallyReal ℚ := inferInstance

/-- The real quadratic field `ℚ(√2) = ℚ[X]/(X² - 2)` is totally real.
Catalogue: nt-def-totally-real-field. -/
theorem isTotallyReal_adjoinRoot_X_sq_sub_two :
    IsTotallyReal (AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  set φ := v.embedding
  have hcast : ∀ ψ : ℚ →+* ℂ, ψ = Rat.castHom ℂ := fun ψ => Subsingleton.elim _ _
  have hroot : φ (AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])) ^ 2 = 2 := by
    have h := congrArg φ (AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X]))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, map_sub, map_pow, map_zero] at h
    have h2 : φ (AdjoinRoot.of (X ^ 2 - C 2 : ℚ[X]) 2) = 2 := by
      rw [← RingHom.comp_apply, hcast (φ.comp _)]
      simp
    rw [h2] at h
    exact sub_eq_zero.mp h
  refine RingHom.ext fun x => ?_
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [ComplexEmbedding.conjugate_coe_eq, ← AdjoinRoot.aeval_eq, aeval_def, hom_eval₂,
      hom_eval₂, conj_eq_self_of_sq_eq_two hroot, hcast ((starRingEnd ℂ).comp _),
      hcast (φ.comp _)]

/-- `ℚ(ζ₈)⁺ = ℚ(√2)`: for the primitive `8`-th root of unity `ζ₈ = e^{2πi/8}`,
`ζ₈ + ζ₈⁻¹ = 2 cos(π/4) = √2`.
Catalogue: nt-def-maximal-real-subfield-of-a-cyclotomic-field. -/
theorem cyclotomicRealSubfield_zeta_eight :
    IsPrimitiveRoot (exp (2 * Real.pi * I / (8 : ℕ))) 8 ∧
      cyclotomicRealSubfield (exp (2 * Real.pi * I / (8 : ℕ))) =
        IntermediateField.adjoin ℚ {((√2 : ℝ) : ℂ)} := by
  refine ⟨isPrimitiveRoot_exp 8 (by norm_num), ?_⟩
  have h : exp (2 * Real.pi * I / (8 : ℕ)) + (exp (2 * Real.pi * I / (8 : ℕ)))⁻¹ =
      ((√2 : ℝ) : ℂ) := by
    have e : 2 * (Real.pi : ℂ) * I / (8 : ℕ) = ((Real.pi / 4 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [← Complex.exp_neg, e, ← neg_mul, ← two_cos, ← ofReal_cos, Real.cos_pi_div_four]
    push_cast
    ring
  rw [cyclotomicRealSubfield, h]

/-- `ℚ(i)⁺ = ℚ`: for `ζ = i`, a primitive `4`-th root of unity, `ζ + ζ⁻¹ = 0`.
Catalogue: nt-def-maximal-real-subfield-of-a-cyclotomic-field. -/
theorem cyclotomicRealSubfield_I : cyclotomicRealSubfield I = ⊥ := by
  rw [cyclotomicRealSubfield, inv_I, add_neg_cancel, IntermediateField.adjoin_simple_eq_bot_iff]
  exact zero_mem _

/-- Non-instance: `i` does not lie in `ℚ(i)⁺`.
Catalogue: nt-def-maximal-real-subfield-of-a-cyclotomic-field. -/
theorem I_not_mem_cyclotomicRealSubfield_I : I ∉ cyclotomicRealSubfield I := by
  rw [cyclotomicRealSubfield_I, IntermediateField.mem_bot]
  rintro ⟨q, hq⟩
  have := congrArg Complex.im hq
  simp at this

/-- The degenerate cases: for `n = 1, 2` (`ζ = 1`, `ζ = -1`) and for `ζ = 0`, the field
`ℚ⟮ζ + ζ⁻¹⟯` is `ℚ`, in any field `K` of characteristic zero.
Catalogue: nt-def-maximal-real-subfield-of-a-cyclotomic-field. -/
theorem cyclotomicRealSubfield_degenerate (K : Type*) [Field K] [CharZero K] :
    cyclotomicRealSubfield (1 : K) = ⊥ ∧ cyclotomicRealSubfield (-1 : K) = ⊥ ∧
      cyclotomicRealSubfield (0 : K) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [cyclotomicRealSubfield, IntermediateField.adjoin_simple_eq_bot_iff]
  · rw [inv_one, one_add_one_eq_two]
    exact ofNat_mem _ 2
  · rw [inv_neg, inv_one]
    exact add_mem (neg_mem (one_mem _)) (neg_mem (one_mem _))
  · rw [inv_zero, add_zero]
    exact zero_mem _

