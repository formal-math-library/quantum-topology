import Canon.NumberTheory.ModularForms.LevelOne.MillerBasis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic.NormNum.Prime

open scoped Real MatrixGroups UpperHalfPlane
open UpperHalfPlane (qExpansion)

noncomputable section

namespace EisensteinSeries

/-- For `k ≥ 3`, `G_k = 2 ζ(k) E_k`. -/
private theorem nonnormalizedG_eq_two_mul_zeta_mul_E {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    nonnormalizedG k z = 2 * riemannZeta k * ModularForm.E hk z := by
  have h0 : eisSummand k 0 z = 0 := by
    simp only [eisSummand, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    exact zero_zpow _ (by omega)
  have hsupp : Function.support (fun v : Fin 2 → ℤ => eisSummand k v z) ⊆ ({0}ᶜ : Set _) := by
    intro v hv hv0
    exact hv ((Set.mem_singleton_iff.mp hv0) ▸ h0)
  rw [nonnormalizedG, tsum_subtype_eq_of_support_subset hsupp,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z,
    show ModularForm.E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

end EisensteinSeries

/-- `B₆ = 1/42`. -/
private theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    exact bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  norm_num [Finset.sum_range_succ, h5, c2, c3, c4, c5]

/-- `ζ(6) = π⁶/945`. -/
private theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at h
  linear_combination h

/-- `invFun g (g a) = a` for injective `g`. -/
private theorem invFun_eq_of_injective {α β : Type*} [Nonempty α] {g : α → β}
    (hg : Function.Injective g) {a : α} {b : β} (h : g a = b) : Function.invFun g b = a := by
  subst h
  exact Function.leftInverse_invFun hg a

/-- Helper (Sturm bound): on `M_k`, `f ↦ (a₀(f), …, a_n(f))` is injective once `n ≥ ⌊k/12⌋`. -/
private theorem coeffs_injective {k : ℤ} (n : ℕ) (hn : k.toNat / 12 ≤ n) :
    Function.Injective fun f : ModularForm 𝒮ℒ k ↦
      fun j : Fin (n + 1) ↦ (qExpansion 1 f).coeff (j : ℕ) := by
  intro f g hfg
  rw [← sub_eq_zero]
  refine ModularForm.sturm_bound_levelOne
    (lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ (n + 1) fun i hi ↦ ?_))
  · exact_mod_cast Nat.lt_succ_of_le hn
  · have h : (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i := congrFun hfg ⟨i, hi⟩
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
      h, sub_self]

namespace ModularForm

open EisensteinSeries

/-- Stein's normalisation: `D = (2π)¹² Δ`, with `Δ = η²⁴` Mathlib's discriminant.
Catalogue: nt-def-modular-discriminant-unnormalized. -/
theorem unnormalizedDiscriminant_eq_two_pi_pow_mul_discriminant (z : ℍ) :
    unnormalizedDiscriminant z = (2 * (π : ℂ)) ^ 12 * discriminant z := by
  have h4 : nonnormalizedG 4 z = 2 * riemannZeta 4 * E₄ z := by
    exact_mod_cast nonnormalizedG_eq_two_mul_zeta_mul_E (k := 4) (by norm_num) z
  have h6 : nonnormalizedG 6 z = 2 * riemannZeta 6 * E₆ z := by
    exact_mod_cast nonnormalizedG_eq_two_mul_zeta_mul_E (k := 6) (by norm_num) z
  rw [unnormalizedDiscriminant, h4, h6, riemannZeta_four, riemannZeta_six,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- `D` vanishes at `i∞`: its constant term is `0`.
Catalogue: nt-def-modular-discriminant-unnormalized. -/
theorem unnormalizedDiscriminant_isZeroAtImInfty :
    UpperHalfPlane.IsZeroAtImInfty unnormalizedDiscriminant := by
  have hΔ : Filter.Tendsto discriminant UpperHalfPlane.atImInfty (nhds 0) :=
    discriminant_isZeroAtImInfty
  have h := hΔ.const_mul ((2 * (π : ℂ)) ^ 12)
  rw [mul_zero] at h
  exact h.congr fun z ↦ (unnormalizedDiscriminant_eq_two_pi_pow_mul_discriminant z).symm

/-- In weight `4` (`d = 0`), `f₀ = E₄`, the Eisenstein series with constant term `1`.
Catalogue: nt-con-miller-basis-extended-to-m-k. -/
theorem millerBasis_four_zero : millerBasis 4 0 = E₄ := by
  have hd : Module.finrank ℂ (CuspForm 𝒮ℒ 4) = 0 := Module.finrank_eq_of_rank_eq (by
    rw [CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num), Nat.cast_zero])
  unfold millerBasis
  rw [hd]
  refine invFun_eq_of_injective (coeffs_injective 0 (by decide)) ?_
  funext j
  fin_cases j
  simpa using EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩

/-- In weight `12` (`d = 1`), `f₀ = E₄³ - 720 Δ = 1 + 0·q + ⋯`.
Catalogue: nt-con-miller-basis-extended-to-m-k. -/
theorem millerBasis_twelve_zero (z : ℍ) :
    millerBasis 12 0 z = E₄ z ^ 3 - 720 * discriminant z := by
  have hd : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 := Module.finrank_eq_of_rank_eq (by
    rw [CuspForm.rank_eq_one_of_weight_eq_twelve, Nat.cast_one])
  have hE0 : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hΔ0 : (qExpansion 1 discriminant).coeff 0 = 0 :=
    PowerSeries.coeff_of_lt_order 0 (by rw [discriminant_qExpansion_order]; norm_num)
  have hΔ : ⇑(CuspForm.toModularFormₗ CuspForm.discriminant) = discriminant :=
    funext fun z ↦ by rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]
  set f : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3) -
    (720 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant with hf
  have hq : qExpansion 1 f = qExpansion 1 E₄ ^ 3 - (720 : ℂ) • qExpansion 1 discriminant := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hΔ]
  have hm : millerBasis 12 0 = f := by
    unfold millerBasis
    rw [hd]
    refine invFun_eq_of_injective (coeffs_injective 1 (by decide)) ?_
    funext j
    fin_cases j <;>
      simp [hq, pow_three, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hE0, hΔ0,
        E₄_qExpansion_coeff_one, discriminant_qExpansion_coeff_one,
        -PowerSeries.coeff_zero_eq_constantCoeff]
    norm_num
  rw [hm, hf]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ModularForm.coe_mcast, CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]
  rw [congrFun (ModularForm.coe_pow E₄ 3) z, Pi.pow_apply]

/-- In weight `12`, `f₁ = Δ = q + ⋯`, the Miller basis of `S₁₂` (indices start at `f₀`).
Catalogue: nt-con-miller-basis-extended-to-m-k. -/
theorem millerBasis_twelve_one :
    millerBasis 12 1 = CuspForm.toModularFormₗ CuspForm.discriminant := by
  have hd : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 := Module.finrank_eq_of_rank_eq (by
    rw [CuspForm.rank_eq_one_of_weight_eq_twelve, Nat.cast_one])
  have hΔ0 : (qExpansion 1 discriminant).coeff 0 = 0 :=
    PowerSeries.coeff_of_lt_order 0 (by rw [discriminant_qExpansion_order]; norm_num)
  have hΔ : ⇑(CuspForm.toModularFormₗ CuspForm.discriminant) = discriminant :=
    funext fun z ↦ by rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]
  unfold millerBasis
  rw [hd]
  refine invFun_eq_of_injective (coeffs_injective 1 (by decide)) ?_
  funext j
  fin_cases j <;> simp only [hΔ] <;> simp [hΔ0, discriminant_qExpansion_coeff_one]

end ModularForm

/-- Step (1) uses Mathlib's convention `B₁ = -1/2`.
Catalogue: nt-con-algorithm-to-compute-the-bernoulli-number-bn-exactly. -/
theorem bernoulliByZetaApprox_one : bernoulliByZetaApprox 1 = bernoulli 1 := by
  rw [bernoulli_one, bernoulliByZetaApprox, if_neg one_ne_zero, if_pos rfl]

/-- The algorithm returns `B₂ = 1/6` (`d = 6`, `M = 1`, `z = 1`, `a = ⌈6/π²⌉ = 1`).
Catalogue: nt-con-algorithm-to-compute-the-bernoulli-number-bn-exactly. -/
theorem bernoulliByZetaApprox_two : bernoulliByZetaApprox 2 = bernoulli 2 := by
  have hπ : (6 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : (6 / π ^ 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact hπ
  have h0 : (0 : ℝ) < 6 / π ^ 2 := by positivity
  have hd : (∏ p ∈ (Finset.range (2 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2), p) = 6 := by
    rw [Finset.prod_filter]; norm_num [Finset.prod_range_succ]
  have hK : 2 * ((Nat.factorial 2 : ℕ) : ℝ) / (2 * π) ^ 2 * ((6 : ℕ) : ℝ) = 6 / π ^ 2 := by
    rw [show Nat.factorial 2 = 2 from rfl, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]
    push_cast; ring
  have hK' : ((6 : ℕ) : ℝ) * (2 * ((Nat.factorial 2 : ℕ) : ℝ) / (2 * π) ^ 2) = 6 / π ^ 2 := by
    rw [mul_comm, hK]
  have hM : ⌈(6 / π ^ 2 : ℝ) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1))⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff one_ne_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    exact ⟨by positivity, Real.rpow_le_one h0.le h1.le (by norm_num)⟩
  have hz : (∏ p ∈ (Finset.range (1 + 1)).filter Nat.Prime, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) = 1 := by
    rw [Finset.prod_filter]; norm_num [Finset.prod_range_succ]
  have ha : ⌈(6 / π ^ 2 : ℝ) * 1⌉ = 1 := by
    rw [mul_one, Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith, h1.le⟩
  rw [bernoulli_two, bernoulliByZetaApprox, if_neg (show (2 : ℕ) ≠ 0 by norm_num),
    if_neg (show (2 : ℕ) ≠ 1 by norm_num), if_neg (show ¬Odd (2 : ℕ) by decide)]
  show ((((-1) ^ (2 / 2 + 1) * ⌈((∏ p ∈ (Finset.range (2 + 2)).filter
      (fun p ↦ p.Prime ∧ (p - 1) ∣ 2), p : ℕ) : ℝ) * (2 * ((Nat.factorial 2 : ℕ) : ℝ) /
      (2 * π) ^ 2) * ∏ p ∈ (Finset.range (⌈(2 * ((Nat.factorial 2 : ℕ) : ℝ) / (2 * π) ^ 2 *
        ((∏ p ∈ (Finset.range (2 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2), p : ℕ) : ℝ)) ^
          ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1))⌉₊ + 1)).filter Nat.Prime,
        (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹⌉ : ℤ) : ℚ) /
      ((∏ p ∈ (Finset.range (2 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2), p : ℕ) : ℚ)) = 6⁻¹
  rw [hd, hK, hK', hM, hz, ha]
  norm_num

/-- The algorithm returns `B₄ = -1/30` (`d = 30`, `M = 1`, `z = 1`, `a = -⌈90/π⁴⌉ = -1`).
Catalogue: nt-con-algorithm-to-compute-the-bernoulli-number-bn-exactly. -/
theorem bernoulliByZetaApprox_four : bernoulliByZetaApprox 4 = bernoulli 4 := by
  have h2 : (9.8 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hπ : (90 : ℝ) < π ^ 4 := by nlinarith [h2]
  have h1 : (90 / π ^ 4 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact hπ
  have h0 : (0 : ℝ) < 90 / π ^ 4 := by positivity
  have hd : (∏ p ∈ (Finset.range (4 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 4), p) = 30 := by
    rw [Finset.prod_filter]; norm_num [Finset.prod_range_succ]
  have hK : 2 * ((Nat.factorial 4 : ℕ) : ℝ) / (2 * π) ^ 4 * ((30 : ℕ) : ℝ) = 90 / π ^ 4 := by
    rw [show Nat.factorial 4 = 24 from rfl, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]
    push_cast; ring
  have hK' : ((30 : ℕ) : ℝ) * (2 * ((Nat.factorial 4 : ℕ) : ℝ) / (2 * π) ^ 4) = 90 / π ^ 4 := by
    rw [mul_comm, hK]
  have hM : ⌈(90 / π ^ 4 : ℝ) ^ ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1))⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff one_ne_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    exact ⟨by positivity, Real.rpow_le_one h0.le h1.le (by norm_num)⟩
  have hz : (∏ p ∈ (Finset.range (1 + 1)).filter Nat.Prime, (1 - ((p : ℝ) ^ 4)⁻¹)⁻¹) = 1 := by
    rw [Finset.prod_filter]; norm_num [Finset.prod_range_succ]
  have ha : ⌈(90 / π ^ 4 : ℝ) * 1⌉ = 1 := by
    rw [mul_one, Int.ceil_eq_iff]; push_cast
    exact ⟨by linarith, h1.le⟩
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four, bernoulliByZetaApprox,
    if_neg (show (4 : ℕ) ≠ 0 by norm_num), if_neg (show (4 : ℕ) ≠ 1 by norm_num),
    if_neg (show ¬Odd (4 : ℕ) by decide)]
  show ((((-1) ^ (4 / 2 + 1) * ⌈((∏ p ∈ (Finset.range (4 + 2)).filter
      (fun p ↦ p.Prime ∧ (p - 1) ∣ 4), p : ℕ) : ℝ) * (2 * ((Nat.factorial 4 : ℕ) : ℝ) /
      (2 * π) ^ 4) * ∏ p ∈ (Finset.range (⌈(2 * ((Nat.factorial 4 : ℕ) : ℝ) / (2 * π) ^ 4 *
        ((∏ p ∈ (Finset.range (4 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 4), p : ℕ) : ℝ)) ^
          ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1))⌉₊ + 1)).filter Nat.Prime,
        (1 - ((p : ℝ) ^ 4)⁻¹)⁻¹⌉ : ℤ) : ℚ) /
      ((∏ p ∈ (Finset.range (4 + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 4), p : ℕ) : ℚ)) =
      -1 / 30
  rw [hd, hK, hK', hM, hz, ha]
  norm_num
