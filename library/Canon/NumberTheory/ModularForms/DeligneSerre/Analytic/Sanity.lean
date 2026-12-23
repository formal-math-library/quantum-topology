import Canon.NumberTheory.ModularForms.DeligneSerre.Analytic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open scoped MatrixGroups NumberField ModularForm

open UpperHalfPlane CongruenceSubgroup IsDedekindDomain PowerSeries

noncomputable section

/-- The prime `2`. -/
def sanityPrimeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The trivial character mod `1` is `1` everywhere (`ZMod 1` is a field of one element). -/
private theorem one_apply_levelOne (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton a)

namespace PowerSeries

/-- In weight `12` at level `1`, the `q²`-coefficient of `T₂ q` is `a₄ + 2¹¹ a₁ = 2¹¹`.
Catalogue: nt-def-hecke-operator-2. -/
theorem heckeT_levelOne_twelve_X_coeff_two :
    (heckeT (1 : DirichletCharacter ℂ 1) 12 sanityPrimeTwo X).coeff 2 = 2 ^ 11 := by
  simp [heckeT, sanityPrimeTwo, coeff_X, one_apply_levelOne]

/-- For `p ∣ N`, `ε(p) = 0` and `T_p = U_p`.
Catalogue: nt-def-hecke-operator-2. -/
theorem heckeT_eq_heckeU_of_dvd {N : ℕ} (ε : DirichletCharacter ℂ N) (k : ℤ) (p : Nat.Primes)
    (h : (p : ℕ) ∣ N) : heckeT ε k p = heckeU p := by
  have hε : ε (p : ZMod N) = 0 :=
    ε.map_nonunit (by rw [ZMod.isUnit_prime_iff_not_dvd p.2, not_not]; exact h)
  refine LinearMap.ext fun F ↦ PowerSeries.ext fun n ↦ ?_
  simp [heckeT, heckeU, hε]

/-- At level `1`, `T_p c = (1 + p^{k-1}) c` for a constant `c` (the constant term of an
Eisenstein series).
Catalogue: nt-def-hecke-operator-2. -/
theorem heckeT_levelOne_C (k : ℤ) (p : Nat.Primes) (c : ℂ) :
    heckeT (1 : DirichletCharacter ℂ 1) k p (C c) = C ((1 + (p : ℂ) ^ (k - 1)) * c) := by
  have hp := p.2.pos
  refine PowerSeries.ext fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [heckeT, coeff_C, one_apply_levelOne, hp]
    try ring
  · by_cases hd : (p : ℕ) ∣ n
    · simp [heckeT, coeff_C, one_apply_levelOne, hn.ne', hp.ne', hd,
        not_lt.2 (Nat.le_of_dvd hn hd)]
    · simp [heckeT, coeff_C, one_apply_levelOne, hn.ne', hp.ne', hd]

/-- `U_p qᵖ = q`.
Catalogue: nt-def-hecke-operator-2. -/
theorem heckeU_X_pow (p : Nat.Primes) : heckeU p ((X : PowerSeries ℂ) ^ (p : ℕ)) = X := by
  refine PowerSeries.ext fun n ↦ ?_
  by_cases h : n = 1
  · simp [heckeU, coeff_X_pow, coeff_X, h]
  · have hne : n * p ≠ p := fun h' ↦ h (Nat.eq_of_mul_eq_mul_right p.2.pos (by rw [h', one_mul]))
    simp [heckeU, coeff_X_pow, coeff_X, h, hne]

/-- `U_p` fixes the constants.
Catalogue: nt-def-hecke-operator-2. -/
theorem heckeU_C (p : Nat.Primes) (c : ℂ) : heckeU p (C c) = C c := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [heckeU, coeff_C, p.2.ne_zero]

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))

/-- The series `1` is `λ`-integral.
Catalogue: nt-def-p-integral-integral-modular-form. -/
theorem isIntegralAt_one : IsIntegralAt σ v 1 := by
  intro n
  by_cases hn : n = 0
  · exact ⟨1, one_mem _, by simp [coeff_one, hn]⟩
  · exact ⟨0, zero_mem _, by simp [coeff_one, hn]⟩

/-- The inverse of a uniformiser is not in `O_λ`, so the constant `σ(π⁻¹)` is not `λ`-integral.
Catalogue: nt-def-p-integral-integral-modular-form. -/
theorem exists_not_isIntegralAt_C :
    ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧ ¬ IsIntegralAt σ v (C (σ π⁻¹)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  refine ⟨π, hπ, fun h ↦ ?_⟩
  obtain ⟨x, hx, hσ⟩ := h 0
  rw [coeff_zero_C] at hσ
  rw [σ.injective hσ, Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg,
    neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  exact absurd hx (by norm_num)

/-- `1 ≢ 0 (mod λ)`.
Catalogue: nt-def-p-integral-integral-modular-form. -/
theorem not_isZeroModAt_one : ¬ IsZeroModAt σ v 1 := by
  intro h
  obtain ⟨x, hx, hσ⟩ := h 0
  have : x = 1 := σ.injective (by rw [hσ, σ.map_one]; simp)
  subst this
  simp at hx

/-- A uniformiser `π` of `λ` gives a constant `σ(π) ≡ 0 (mod λ)`, which is not `0`.
Catalogue: nt-def-p-integral-integral-modular-form. -/
theorem exists_isZeroModAt_C :
    ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧ IsZeroModAt σ v (C (σ π)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  refine ⟨π, hπ, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · refine ⟨π, ?_, by simp [coeff_C, hn]⟩
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · exact ⟨0, by simp, by simp [coeff_C, hn]⟩

end PowerSeries

namespace ModularForm

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))

/-- The constant `1` lies in `M₀(N, 1)`. -/
private theorem one_mem_withCharacter_levelOne (N : ℕ) :
    (1 : ModularForm (Gamma1 N) 0) ∈ withCharacter N 0 1 := by
  show HasCharacter _ _
  intro γ hγ
  have hu : IsUnit ((γ 1 1 : ℤ) : ZMod N) := by
    rw [Gamma0_mem] at hγ
    have hdet := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    rw [hγ, mul_zero, sub_zero, mul_comm] at hdet
    exact IsUnit.of_mul_eq_one _ hdet
  rw [DirichletCharacter.onSL2, MulChar.one_apply hu, one_smul]
  simpa using is_invariant_one γ

/-- `1` is a period of `Γ₁(N)`. -/
private theorem one_mem_strictPeriods_Gamma1 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem ((Gamma1_mem N _).2 (by
    simp only [ModularGroup.T, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
      Int.cast_zero, and_self]))]
  exact AddSubgroup.mem_zmultiples 1

/-- The `q`-expansion of `c · 1` in weight `0` on `Γ₁(N)` is the constant `c`. -/
private theorem qExpansion_smul_one (N : ℕ) (c : ℂ) :
    qExpansion 1 ⇑(c • (1 : ModularForm (Gamma1 N) 0)) = C c := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1 N),
    ModularForm.qExpansion_one, smul_eq_C_mul, mul_one]

/-- At level `p` with trivial character, `T_p = U_p` fixes `q`-expansions of constants. -/
private theorem heckeT_smul_one (p : Nat.Primes) (c : ℂ) :
    heckeT (1 : DirichletCharacter ℂ p) 0 p (qExpansion 1 ⇑(c • (1 : ModularForm (Gamma1 p) 0)))
      = C c := by
  rw [heckeT_eq_heckeU_of_dvd _ _ _ dvd_rfl, qExpansion_smul_one, heckeU_C]

/-- The zero form is an eigenform of `T_p` mod `λ` for every eigenvalue, as (6.6.1) says.
Catalogue: nt-def-mod-eigenform-hecke-eigenform-modulo-a-prime. -/
theorem isEigenformModAt_zero {N : ℕ} {k : ℤ} (ε : DirichletCharacter ℂ N) (p : Nat.Primes)
    (a : IsLocalRing.ResidueField (v.valuation K).valuationSubring) :
    IsEigenformModAt σ v ε p (0 : ModularForm (Gamma1 N) k) a := by
  obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective a
  have h0 : qExpansion 1 ⇑(0 : ModularForm (Gamma1 N) k) = 0 := by
    rw [FunLike.coe_zero]
    exact qExpansion_zero 1
  refine ⟨zero_mem _, ?_, b, hb, ?_⟩ <;> rw [h0]
  · exact fun n ↦ ⟨0, zero_mem _, by simp⟩
  · rw [map_zero, smul_zero, sub_zero]
    exact fun n ↦ ⟨0, by simp, by simp⟩

/-- At level `p`, the constant `1` is an eigenform of `U_p` mod `λ` with eigenvalue `1`.
Catalogue: nt-def-mod-eigenform-hecke-eigenform-modulo-a-prime. -/
theorem one_isEigenformModAt_one (p : Nat.Primes) :
    IsEigenformModAt σ v (1 : DirichletCharacter ℂ p) p (1 : ModularForm (Gamma1 p) 0) 1 := by
  have h := heckeT_smul_one p 1
  rw [one_smul] at h
  refine ⟨one_mem_withCharacter_levelOne p, ?_, 1, map_one _, ?_⟩
  · rw [ModularForm.qExpansion_one]
    exact isIntegralAt_one σ v
  · have h0 : IsZeroModAt σ v (0 : PowerSeries ℂ) := fun n ↦ ⟨0, by simp, by simp⟩
    rw [h, ModularForm.qExpansion_one]
    simpa using h0

/-- At level `p`, the constant `1` is not an eigenform of `U_p` mod `λ` with eigenvalue `0`.
Catalogue: nt-def-mod-eigenform-hecke-eigenform-modulo-a-prime. -/
theorem one_not_isEigenformModAt_zero (p : Nat.Primes) :
    ¬ IsEigenformModAt σ v (1 : DirichletCharacter ℂ p) p (1 : ModularForm (Gamma1 p) 0) 0 := by
  rintro ⟨-, -, b, hb, h⟩
  have hT := heckeT_smul_one p 1
  rw [one_smul] at hT
  rw [hT, ModularForm.qExpansion_one] at h
  obtain ⟨x, hx, hσ⟩ := h 0
  have hxb : x = 1 - b := σ.injective (by rw [hσ]; simp)
  have hb' : v.valuation K b < 1 :=
    (Valuation.mem_maximalIdeal_iff (v := v.valuation K)).1
      ((IsLocalRing.residue_eq_zero_iff _).1 hb)
  have h1 : v.valuation K 1 < 1 :=
    calc v.valuation K 1 = v.valuation K (x + b) := by rw [hxb, sub_add_cancel]
      _ ≤ max (v.valuation K x) (v.valuation K b) := Valuation.map_add _ _ _
      _ < 1 := max_lt hx hb'
  simp at h1

/-- At level `p`, `σ(π⁻¹) · 1` (`π` a uniformiser) satisfies the congruence of (6.6.1) for
`U_p` and eigenvalue `1`, but is not an eigenform mod `λ`: it is not `λ`-integral.
Catalogue: nt-def-mod-eigenform-hecke-eigenform-modulo-a-prime. -/
theorem exists_not_isEigenformModAt_of_not_integral (p : Nat.Primes) :
    ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧ ¬ IsEigenformModAt σ v
      (1 : DirichletCharacter ℂ p) p (σ π⁻¹ • (1 : ModularForm (Gamma1 p) 0)) 1 := by
  obtain ⟨π, hπ, hn⟩ := PowerSeries.exists_not_isIntegralAt_C σ v
  refine ⟨π, hπ, fun ⟨_, hI, _⟩ ↦ hn ?_⟩
  rwa [qExpansion_smul_one] at hI

end ModularForm
