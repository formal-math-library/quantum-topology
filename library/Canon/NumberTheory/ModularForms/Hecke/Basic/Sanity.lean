import Canon.NumberTheory.ModularForms.Hecke.Basic

open scoped MatrixGroups ModularForm

open UpperHalfPlane CongruenceSubgroup

noncomputable section

namespace ModularForm

/-- The Hermite normal form `(1 0; 0 1)` is the identity. -/
lemma heckeMatrix_one_one_zero : heckeMatrix 1 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [heckeMatrix, mul_one, one_ne_zero, ↓reduceDIte, Nat.cast_one, Int.cast_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_one, Nat.reduceAdd, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_eq, Matrix.one_apply_ne]

/-- The weight-`k` slash of the constant `1` by `(a b; 0 d)` is the constant `(ad)^{k-1} d^{-k}`. -/
lemma one_slash_heckeMatrix (k : ℤ) (a d : ℕ) (b : ℤ) (h : a * d ≠ 0) (τ : ℍ) :
    ((1 : ℍ → ℂ) ∣[k] heckeMatrix a d b) τ = ((a : ℂ) * d) ^ (k - 1) * (d : ℂ) ^ (-k) := by
  rw [slash_apply]
  simp only [heckeMatrix, h, ↓reduceDIte, Pi.one_apply, map_one,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.det_fin_two_of, mul_zero, sub_zero, abs_mul, Nat.abs_cast, Complex.ofReal_mul,
    Complex.ofReal_natCast, one_mul, denom, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.ofReal_zero,
    zero_mul, zero_add, zpow_neg]

/-- `T₁` is the identity on all functions `ℍ → ℂ`. -/
theorem heckeOperator_one (k : ℤ) (f : ℍ → ℂ) : heckeOperator k 1 f = f := by
  simp only [heckeOperator, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, Finset.range_one,
    CharP.cast_eq_zero, heckeMatrix_one_one_zero, SlashAction.slash_one]

/-- `T₂ 1 = 2³ + 1 = σ₃(2) = 9` in weight `4`: the `T₂`-eigenvalue of the constant term of `E₄`. -/
theorem heckeOperator_two_one_weight_four (τ : ℍ) : heckeOperator 4 2 1 τ = 9 := by
  have h2 : Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} := by decide
  rw [heckeOperator, h2, Finset.sum_pair (by decide)]
  simp only [Pi.add_apply, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [one_slash_heckeMatrix 4 1 2 _ (by norm_num only),
    one_slash_heckeMatrix 4 1 2 _ (by norm_num only),
    one_slash_heckeMatrix 4 2 1 _ (by norm_num only)]
  norm_num only [Pi.zero_apply]

/-- `T₃ 1 = 3¹¹ + 1 = σ₁₁(3) = 177148` in weight `12`. -/
theorem heckeOperator_three_one_weight_twelve (τ : ℍ) : heckeOperator 12 3 1 τ = 177148 := by
  have h3 : Nat.divisorsAntidiagonal 3 = {(1, 3), (3, 1)} := by decide
  rw [heckeOperator, h3, Finset.sum_pair (by decide)]
  simp only [Pi.add_apply, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [one_slash_heckeMatrix 12 1 3 _ (by norm_num only),
    one_slash_heckeMatrix 12 1 3 _ (by norm_num only),
    one_slash_heckeMatrix 12 1 3 _ (by norm_num only),
    one_slash_heckeMatrix 12 3 1 _ (by norm_num only)]
  norm_num only [Pi.zero_apply]

/-- The zero form is not a normalised Hecke eigenform (its `a₁` is `0`). -/
theorem not_isNormalizedHeckeEigenform_zero (k : ℤ) :
    ¬ IsNormalizedHeckeEigenform (0 : ModularForm 𝒮ℒ k) := by
  rintro ⟨-, h⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, zero_ne_one] at h

/-- The constant `1 ∈ M₀(SL(2, ℤ))`, a Hecke eigenform with `a₀ = 1`, is not normalised:
its `a₁` is `0`. -/
theorem not_isNormalizedHeckeEigenform_one :
    ¬ IsNormalizedHeckeEigenform (1 : ModularForm 𝒮ℒ 0) := by
  rintro ⟨-, h⟩
  rw [ModularForm.qExpansion_one, PowerSeries.coeff_one] at h
  simp only [one_ne_zero, ↓reduceIte, zero_ne_one] at h

/-- There are no oldforms at level one. -/
theorem oldformSpace_one (k : ℤ) : oldformSpace 1 k = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [mem_oldformSpace, Submodule.span_eq_bot.mpr ?_, Submodule.mem_bot] at hf
  · rw [Submodule.mem_bot]
    ext z
    exact congrFun hf z
  · rintro g ⟨M, d, f', hM, hMN, -⟩
    exact absurd (by simpa only [PNat.val_ofNat, Nat.dvd_one] using hM) hMN

/-- A form of level two whose function is that of a form for `Γ₀(1) = SL(2, ℤ)` is an oldform. -/
theorem mem_oldformSpace_two_of_levelOne {k : ℤ} (f : ModularForm (Gamma0 ((2 : ℕ+) : ℕ)) k)
    (g : ModularForm (Gamma0 1) k) (h : ⇑f = ⇑g) : f ∈ oldformSpace 2 k := by
  rw [mem_oldformSpace]
  refine Submodule.subset_span
    ⟨1, 1, g, one_dvd _, by norm_num only [PNat.val_ofNat], one_dvd _, ?_⟩
  rw [h, heckeMatrix_one_one_zero]
  funext z
  simp only [one_smul]

/-- At level one every nonzero simultaneous eigenform of the `Tₘ` is a newform. -/
theorem mem_newformSpace_one {k : ℤ} (f : ModularForm (Gamma0 ((1 : ℕ+) : ℕ)) k) (hf : f ≠ 0)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, heckeOperator k m f = c m • ⇑f) : f ∈ newformSpace 1 k :=
  Submodule.subset_span
    ⟨hf, c, fun m _ ↦ hc m, fun g hg _ ↦ by rwa [oldformSpace_one, Submodule.mem_bot] at hg⟩

end ModularForm
