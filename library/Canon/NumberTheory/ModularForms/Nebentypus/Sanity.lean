import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

open scoped MatrixGroups ModularForm

open UpperHalfPlane CongruenceSubgroup ModularForm

noncomputable section

/-- The matrix `(1 2; 1 3) ∈ SL(2, ℤ)`, whose entries `a = 1`, `c = 1`, `d = 3` have distinct
`χ₄`-values from `d`. -/
def sl2OneTwoOneThree : SL(2, ℤ) :=
  ⟨!![1, 2; 1, 3], by norm_num [Matrix.det_fin_two_of]⟩

/-- `χ₄((1 2; 1 3)) = χ₄(3) = -1`: the value is read on the lower-right entry.
Catalogue: nt-not-epsilon-gamma-for-a-matrix-gamma-via-a-dirichlet-character. -/
theorem DirichletCharacter.chi4_onSL2_example :
    DirichletCharacter.onSL2 (N := 4) ZMod.χ₄ sl2OneTwoOneThree = -1 := by
  simp only [DirichletCharacter.onSL2, sl2OneTwoOneThree]
  rfl

/-- `ε(γγ') = ε(γ) ε(γ')` for `γ, γ' ∈ Γ₀(N)`.
Catalogue: nt-not-epsilon-gamma-for-a-matrix-gamma-via-a-dirichlet-character. -/
theorem DirichletCharacter.onSL2_mul_of_mem_Gamma0 {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (ε : DirichletCharacter R N) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ε.onSL2 (γ * γ') = ε.onSL2 γ * ε.onSL2 γ' := by
  rw [Gamma0_mem] at hγ
  simp only [DirichletCharacter.onSL2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  push_cast
  rw [hγ, zero_mul, zero_add, map_mul]

/-- The trivial character mod `N` is `1` on `Γ₀(N)` (there `d` is a unit mod `N`).
Catalogue: nt-not-epsilon-gamma-for-a-matrix-gamma-via-a-dirichlet-character. -/
theorem DirichletCharacter.one_onSL2_of_mem_Gamma0 {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : (1 : DirichletCharacter R N).onSL2 γ = 1 := by
  refine MulChar.one_apply ?_
  rw [Gamma0_mem] at hγ
  have hdet := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  rw [hγ, mul_zero, sub_zero, mul_comm] at hdet
  exact IsUnit.of_mul_eq_one _ hdet

/-- Character `1` (trivial mod `N`) is exactly `Γ₀(N)`-invariance.
Catalogue: nt-def-nebentypus-character. -/
theorem ModularForm.hasCharacter_one_iff {N : ℕ} {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    f.HasCharacter 1 ↔ ∀ γ ∈ Gamma0 N, ⇑f ∣[k] γ = ⇑f := by
  unfold HasCharacter
  refine forall₂_congr fun γ hγ ↦ ?_
  rw [DirichletCharacter.one_onSL2_of_mem_Gamma0 hγ, one_smul]

/-- If `ε(-1) ≠ (-1)^k`, a form with character `ε` is `0` (apply the law to `γ = -1`).
Catalogue: nt-def-nebentypus-character. -/
theorem ModularForm.HasCharacter.eq_zero_of_parity {N : ℕ} {k : ℤ} {f : ModularForm (Gamma1 N) k}
    {ε : DirichletCharacter ℂ N} (hf : f.HasCharacter ε) (hε : ε (-1) ≠ (-1) ^ k) : f = 0 := by
  have hm : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by simp [Gamma0_mem]
  ext τ
  have h := congr_fun (hf _ hm) τ
  have hs : ((-1 : ℂ)) ^ (-k) = (-1) ^ k := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  simp only [SL_slash_apply, DirichletCharacter.onSL2, Pi.smul_apply, smul_eq_mul] at h
  simp [denom, hs] at h
  have h2 : (ε (-1) - (-1) ^ k) * f τ = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hε)

/-- The constant `1` lies in `M₀(N, 1)`.
Catalogue: nt-def-modular-form-with-nebentypus-character. -/
theorem ModularForm.one_mem_withCharacter_one (N : ℕ) :
    (1 : ModularForm (Gamma1 N) 0) ∈ withCharacter N 0 1 := by
  show HasCharacter _ _
  rw [hasCharacter_one_iff]
  intro γ _
  simpa using is_invariant_one γ

/-- `χ₄` with values in `ℂ`. -/
def nebentypusChi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- `M_k(N, ε) = 0` when `ε(-1) ≠ (-1)^k`.
Catalogue: nt-def-modular-form-with-nebentypus-character. -/
theorem ModularForm.withCharacter_eq_bot_of_parity {N : ℕ} {k : ℤ} {ε : DirichletCharacter ℂ N}
    (hε : ε (-1) ≠ (-1) ^ k) : withCharacter N k ε = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf ↦ HasCharacter.eq_zero_of_parity hf hε

/-- The constant `1` is not in `M₀(4, χ₄)` (`χ₄` is odd, the weight even).
Catalogue: nt-def-modular-form-with-nebentypus-character. -/
theorem ModularForm.one_not_mem_withCharacter_chi4 :
    (1 : ModularForm (Gamma1 4) 0) ∉ withCharacter 4 0 nebentypusChi4 := by
  rw [withCharacter_eq_bot_of_parity (by simp [nebentypusChi4, MulChar.ringHomComp_apply]; decide)]
  intro h
  have := congrArg (fun f : ModularForm _ 0 ↦ f UpperHalfPlane.I) ((Submodule.mem_bot ℂ).1 h)
  simp at this

/-- The constant `1 ∈ M₀(N, 1)` is not a cusp form: `1 ∉ S₀(N, 1)`.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.one_not_mem_cuspFormsWithCharacter (N : ℕ) :
    (1 : ModularForm (Gamma1 N) 0) ∉ cuspFormsWithCharacter N 0 1 := by
  rintro ⟨-, g, hg⟩
  have h1 : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have h0 := CuspFormClass.qExpansion_coeff_zero g one_pos h1
  have hg' : ⇑g = (1 : ℍ → ℂ) := by
    ext τ
    simpa using congrArg (fun f : ModularForm _ 0 ↦ f τ) hg
  rw [hg', qExpansion_one] at h0
  simp at h0

/-- `S_k(N, ε) = 0` when `ε(-1) ≠ (-1)^k`.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.cuspFormsWithCharacter_eq_bot_of_parity {N : ℕ} {k : ℤ}
    {ε : DirichletCharacter ℂ N} (hε : ε (-1) ≠ (-1) ^ k) : cuspFormsWithCharacter N k ε = ⊥ :=
  eq_bot_iff.2 (inf_le_left.trans (withCharacter_eq_bot_of_parity hε).le)

/-- With the trivial character mod `1`, `Tₙ` is the level-one Hecke operator.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.heckeOperatorChar_one_level_one (k : ℤ) (n : ℕ) (f : ℍ → ℂ) :
    heckeOperatorChar (1 : DirichletCharacter ℂ 1) k n f = heckeOperator k n f := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_smul]

/-- At level `2` with trivial character, `T₂ f = Σ_{b < 2} f ∣[k] (1 b; 0 2)` is `U₂`: the term
`f ∣[k] (2 0; 0 1)` carries `ε(2) = 0`.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.heckeOperatorChar_two_level_two (k : ℤ) (f : ℍ → ℂ) :
    heckeOperatorChar (1 : DirichletCharacter ℂ 2) k 2 f =
      ∑ b ∈ Finset.range 2, f ∣[k] heckeMatrix 1 2 b := by
  have h2 : Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} := by decide
  have hz : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [heckeOperatorChar, h2, Finset.sum_pair (by decide), hz, MulChar.map_zero, zero_smul,
    add_zero, Nat.cast_one, map_one, one_smul]

/-- Every Hecke-stable complement `W` of `S_k(N, ε)` in `M_k(N, ε)` lies in `E_k(N, ε)`.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.le_eisensteinWithCharacter {N : ℕ} {k : ℤ} {ε : DirichletCharacter ℂ N}
    {W : Submodule ℂ (ModularForm (Gamma1 N) k)} (h1 : W ⊓ cuspFormsWithCharacter N k ε = ⊥)
    (h2 : W ⊔ cuspFormsWithCharacter N k ε = withCharacter N k ε)
    (h3 : ∀ n : ℕ, ∀ f ∈ W, ∃ g ∈ W, ⇑g = heckeOperatorChar ε k n ⇑f) :
    W ≤ eisensteinWithCharacter N k ε :=
  le_sSup ⟨h1, h2, h3⟩

/-- `E_k(N, ε) ⊆ M_k(N, ε)`; in particular `E_k(N, ε) = 0` when `ε(-1) ≠ (-1)^k`.
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.eisensteinWithCharacter_le {N : ℕ} {k : ℤ} (ε : DirichletCharacter ℂ N) :
    eisensteinWithCharacter N k ε ≤ withCharacter N k ε :=
  sSup_le fun _ hW ↦ hW.2.1 ▸ le_sup_left

/-- `1 ∈ E₀(N, 1)` for `N ≥ 1`, so `E_k(N, ε)` is not always `0`: weight-`0` forms are constant,
so `S₀(N, 1) = 0` and `M₀(N, 1) = ℂ · 1` is a Hecke-stable complement of it (`Tₙ` of a constant
is a constant).
Catalogue: nt-def-cusp-forms-and-eisenstein-series-with-a-given-nebentypus-cha. -/
theorem ModularForm.one_mem_eisensteinWithCharacter_one (N : ℕ) [NeZero N] :
    (1 : ModularForm (Gamma1 N) 0) ∈ eisensteinWithCharacter N 0 1 := by
  have hconst (f : ModularForm (Gamma1 N) 0) : ∃ c : ℂ, f = c • 1 := by
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero f
    refine ⟨c, ?_⟩
    ext τ
    rw [hc, FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, Function.const_apply]
  have hS : cuspFormsWithCharacter N 0 (1 : DirichletCharacter ℂ N) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
    obtain ⟨c, rfl⟩ := hconst f
    by_contra hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc (zero_smul ℂ _)
    refine one_not_mem_cuspFormsWithCharacter N ?_
    have := Submodule.smul_mem _ c⁻¹ hf
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  refine le_eisensteinWithCharacter (W := withCharacter N 0 1) ?_ ?_ ?_
    (one_mem_withCharacter_one N)
  · rw [hS, inf_bot_eq]
  · rw [hS, sup_bot_eq]
  · intro n f hf
    obtain ⟨c, rfl⟩ := hconst f
    set F := heckeOperatorChar (1 : DirichletCharacter ℂ N) 0 n ⇑(c • 1 : ModularForm (Gamma1 N) 0)
    have hT (τ : ℍ) : F τ = F I := by
      simp only [F, heckeOperatorChar, Finset.sum_apply, Pi.smul_apply, slash_apply,
        FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.one_apply, neg_zero, zpow_zero, mul_one]
    refine ⟨F I • 1, Submodule.smul_mem _ _ (one_mem_withCharacter_one N), ?_⟩
    ext τ
    rw [FunLike.coe_smul, ModularForm.one_coe_eq_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one, hT τ]

/-- `𝕋(1) = 𝕋`: every `n` is prime to `1`.
Catalogue: nt-def-hecke-algebra-17. -/
theorem ModularForm.HeckeAlgebra.anemic_one : HeckeAlgebra.anemic 1 = ⊤ := by
  rw [HeckeAlgebra.anemic, show {n : ℕ+ | Nat.Coprime n 1} = Set.univ from
    Set.eq_univ_of_forall fun n ↦ Nat.coprime_one_right n, Set.image_univ]
  exact MvPolynomial.adjoin_range_X

/-- `T₃ ∈ 𝕋(2)` and `T₂ ∉ 𝕋(2)`.
Catalogue: nt-def-hecke-algebra-17. -/
theorem ModularForm.HeckeAlgebra.T_mem_anemic_two :
    HeckeAlgebra.T 3 ∈ HeckeAlgebra.anemic 2 ∧ HeckeAlgebra.T 2 ∉ HeckeAlgebra.anemic 2 := by
  refine ⟨Algebra.subset_adjoin ⟨3, by decide, rfl⟩, ?_⟩
  show MvPolynomial.X 2 ∉ Algebra.adjoin ℤ (MvPolynomial.X '' {n : ℕ+ | Nat.Coprime n 2})
  rw [← MvPolynomial.supported_eq_adjoin_X, MvPolynomial.mem_supported, MvPolynomial.vars_X,
    Finset.coe_singleton, Set.singleton_subset_iff]
  decide

/-- `𝕋` is generated as a ring by the `Tₙ`, `n ≥ 1`.
Catalogue: nt-def-hecke-algebra-17. -/
theorem ModularForm.HeckeAlgebra.adjoin_T : Algebra.adjoin ℤ (Set.range HeckeAlgebra.T) = ⊤ :=
  MvPolynomial.adjoin_range_X

/-- `ord_q(0) = +∞` for series in `q^{1/N}`.
Catalogue: nt-def-order-of-vanishing-2. -/
theorem PowerSeries.qOrder_zero_eq_top (N : ℕ+) : (0 : PowerSeries ℚ).qOrder N = ⊤ := by
  simp [PowerSeries.qOrder]

/-- `q^{1/2}`, as a series in `q^{1/2}`, has order `1/2` in `q`.
Catalogue: nt-def-order-of-vanishing-2. -/
theorem PowerSeries.qOrder_X_two :
    (PowerSeries.X : PowerSeries ℚ).qOrder 2 = ((1 / 2 : ℚ) : WithTop ℚ) := by
  simp [PowerSeries.qOrder, PowerSeries.order_X]

/-- `q = (q^{1/2})^2`. -/
lemma nebentypus_qParam_one_eq_sq (τ : ℍ) :
    Function.Periodic.qParam 1 τ = Function.Periodic.qParam 2 τ ^ 2 := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The expansion of `Δ` in `q^{1/2}`: `Δ = Σ aₘ (q^{1/2})^{2m}`. -/
lemma nebentypus_qExpansion_two_discriminant_coeff (j : ℕ) :
    (qExpansion 2 ModularForm.discriminant).coeff j =
      if Even j then (qExpansion 1 ModularForm.discriminant).coeff (j / 2) else 0 := by
  have h2 : (2 : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨2, by norm_num⟩
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by simpa using h
  refine (ModularFormClass.qExpansion_coeff_unique two_pos h2 (f := CuspForm.discriminant)
    (c := fun j ↦ if Even j then (qExpansion 1 ModularForm.discriminant).coeff (j / 2) else 0)
    (fun τ ↦ ?_) j).symm
  have hs := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL τ
  refine (hinj.hasSum_iff fun x hx ↦ ?_).1 ?_
  · have : ¬ Even x := fun ⟨r, hr⟩ ↦ hx ⟨r, by simp only; omega⟩
    simp [this]
  · convert hs using 1
    funext m
    simp [nebentypus_qParam_one_eq_sq, pow_mul]

/-- `ord_q(Δ) = 1`, computed in `q` (width `1`) and in `q^{1/2}` (width `2`) alike.
Catalogue: nt-def-order-of-vanishing-2. -/
theorem UpperHalfPlane.ordInfty_discriminant :
    ordInfty 1 ModularForm.discriminant = 1 ∧ ordInfty 2 ModularForm.discriminant = 1 := by
  have hord : (qExpansion 2 ModularForm.discriminant).order = 2 := by
    refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi ↦ ?_⟩
    · rw [nebentypus_qExpansion_two_discriminant_coeff]
      simp [ModularForm.discriminant_qExpansion_coeff_one]
    · rw [nebentypus_qExpansion_two_discriminant_coeff]
      interval_cases i
      · simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL
      · simp
  refine ⟨?_, ?_⟩
  · simp [ordInfty, PowerSeries.qOrder, ModularForm.discriminant_qExpansion_order]
  · simp [ordInfty, PowerSeries.qOrder, hord]

/-- `ord_q(0) = +∞`.
Catalogue: nt-def-order-of-vanishing-2. -/
theorem UpperHalfPlane.ordInfty_zero (N : ℕ+) : ordInfty N 0 = ⊤ := by
  simp [ordInfty, PowerSeries.qOrder, qExpansion_zero]

/-- `a₁(Δ) = 1` read in `q` and in `q^{1/2}`, and `a_{3/2}(Δ) = 0`.
Catalogue: nt-def-order-of-vanishing-2. -/
theorem UpperHalfPlane.qCoeff_discriminant :
    qCoeff 1 ModularForm.discriminant 1 = 1 ∧ qCoeff 2 ModularForm.discriminant 1 = 1 ∧
      qCoeff 1 ModularForm.discriminant (3 / 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [qCoeff, ModularForm.discriminant_qExpansion_coeff_one]
  · simp [qCoeff, nebentypus_qExpansion_two_discriminant_coeff,
      ModularForm.discriminant_qExpansion_coeff_one]
  · rw [qCoeff, if_neg]
    rintro ⟨h, -⟩
    have hq := Rat.coe_int_num_of_den_eq_one h
    have h3 : ((2 * ((3 / 2 : ℚ) * ((1 : ℕ+) : ℕ)).num : ℤ) : ℚ) = 3 := by
      rw [Int.cast_mul, hq]
      norm_num
    have h4 : 2 * ((3 / 2 : ℚ) * ((1 : ℕ+) : ℕ)).num = 3 := by exact_mod_cast h3
    omega

/-- `ord_2(2 + q) = 1` although `ord_q(2 + q) = 0`.
Catalogue: nt-def-order-of-vanishing-mod-m. -/
theorem PowerSeries.qOrderMod_two_add_X :
    (PowerSeries.C (2 : ℤ) + PowerSeries.X).qOrderMod (Ideal.span {2}) 1 = 1 ∧
      (PowerSeries.C (2 : ℤ) + PowerSeries.X).qOrder 1 = 0 := by
  have h2 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 2)
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ne, Ideal.span_singleton_eq_top]
    norm_num [Int.isUnit_iff])
  have ho : (PowerSeries.C (2 : ℤ) + PowerSeries.X).order = ((0 : ℕ) : ℕ∞) :=
    (PowerSeries.order_eq_nat (n := 0)).2 ⟨by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X]
      norm_num, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.qOrderMod, map_add, PowerSeries.map_C, PowerSeries.map_X, h2, map_zero,
      zero_add, PowerSeries.qOrder, PowerSeries.order_X]
    simp
  · simp only [PowerSeries.qOrder, ho]
    simp

/-- `ord_𝔪(pF) = +∞` when `p ∈ 𝔪`.
Catalogue: nt-def-order-of-vanishing-mod-m. -/
theorem PowerSeries.qOrderMod_C_mul_eq_top {R : Type*} [CommRing R] (m : Ideal R) (N : ℕ+)
    {p : R} (hp : p ∈ m) (F : PowerSeries R) : (PowerSeries.C p * F).qOrderMod m N = ⊤ := by
  simp [PowerSeries.qOrderMod, PowerSeries.qOrder, Ideal.Quotient.eq_zero_iff_mem.2 hp]

/-- `iΔ ∉ S₁₂(SL(2, ℤ); ℚ)`: its first coefficient is `i`.
Catalogue: nt-def-sk-gamma-q-cusp-forms-with-rational-q-expansion. -/
theorem CuspForm.I_smul_discriminant_not_mem_rationalSubspace :
    (Complex.I • ModularForm.discriminant) ∉ CuspForm.rationalSubspace (N := 1) ⊤ le_top 12 := by
  rintro ⟨-, -, h⟩
  obtain ⟨r, hr⟩ := h 1
  rw [← CuspForm.coe_discriminant, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, CuspForm.coe_discriminant,
    ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at hr
  simpa using congrArg Complex.im hr

/-- `E₄ ∉ S₄(SL(2, ℤ); ℚ)` although its coefficients are rational: it is not a cusp form.
Catalogue: nt-def-sk-gamma-q-cusp-forms-with-rational-q-expansion. -/
theorem CuspForm.E4_not_mem_rationalSubspace :
    ⇑ModularForm.E₄ ∉ CuspForm.rationalSubspace (N := 1) ⊤ le_top 4 := by
  rintro ⟨g, hg, -⟩
  have h1 : (1 : ℝ) ∈ ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (Subgroup.mem_top _)]
    exact AddSubgroup.mem_zmultiples 1
  have h0 := CuspFormClass.qExpansion_coeff_zero g one_pos h1
  rw [hg, EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩] at h0
  exact one_ne_zero h0

