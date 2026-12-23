import Canon.NumberTheory.ModularForms.LevelOne.Discriminant
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

noncomputable section

/-- A level-one modular form satisfies `f(γ z) (cz + d)^{-k} = f(z)` for `γ ∈ SL(2, ℤ)`. -/
lemma ModularForm.apply_smul_mul_denom_zpow {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ))
    (z : ℍ) : f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congr_fun (SlashInvariantForm.slash_action_eqn f (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  rwa [← ModularForm.SL_slash, ModularForm.SL_slash_apply] at h

namespace EisensteinSeries

/-- Zagier's Proposition 6 for the lattice-normalised `G₂`:
`G₂(γz)(cz + d)^{-2} = G₂(z) - πic/(cz + d)`. -/
theorem latticeG2_slash (γ : SL(2, ℤ)) :
    latticeG2 ∣[(2 : ℤ)] γ = fun z ↦ latticeG2 z - π * Complex.I * γ 1 0 / denom γ z := by
  funext z
  have h := congr_fun (G2_slash_action γ) z
  rw [ModularForm.SL_slash_apply] at h ⊢
  simp only [Pi.sub_apply, D2] at h
  simp only [latticeG2]
  linear_combination h / 2

/-- The two normalisations of the weight-2 Eisenstein series: `G₂ = -4π² 𝔾₂`. -/
theorem latticeG2_eq_neg_four_pi_sq_mul_rationalG2 (z : ℍ) :
    latticeG2 z = -4 * π ^ 2 * rationalG2 z := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [latticeG2, rationalG2, E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  field_simp
  ring

/-- Zagier's Proposition 6 for `𝔾₂ = -1/24 + Σ σ₁(n) qⁿ`:
`𝔾₂(γz)(cz + d)^{-2} = 𝔾₂(z) - c/(4πi(cz + d)) = 𝔾₂(z) + ic/(4π(cz + d))`. -/
theorem rationalG2_slash (γ : SL(2, ℤ)) :
    rationalG2 ∣[(2 : ℤ)] γ =
      fun z ↦ rationalG2 z + Complex.I * γ 1 0 / (4 * π * denom γ z) := by
  funext z
  have h := congr_fun (E2_slash_action γ) z
  rw [ModularForm.SL_slash_apply] at h ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two] at h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  simp only [rationalG2]
  rw [show -E2 (γ • z) / 24 * denom γ z ^ (-2 : ℤ) = -(E2 (γ • z) * denom γ z ^ (-2 : ℤ)) / 24
    by ring, h]
  field_simp
  ring

/-- `E₂*` is invariant under the weight-2 slash action of `SL(2, ℤ)`. -/
theorem E2Star_slash (γ : SL(2, ℤ)) : E2Star ∣[(2 : ℤ)] γ = E2Star := by
  funext z
  have h := congr_fun (E2_slash_action γ) z
  rw [ModularForm.SL_slash_apply] at h ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two] at h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  have hw : (starRingEnd ℂ) (z : ℂ) = z - 2 * z.im * Complex.I := by
    apply Complex.ext <;> simp
    ring
  have hconj : (starRingEnd ℂ) (denom γ z) = denom γ z - 2 * (γ 1 0 : ℂ) * z.im * Complex.I := by
    simp only [ModularGroup.denom_apply, map_add, map_mul, map_intCast, hw]
    ring
  have hc : denom γ z - 2 * (γ 1 0 : ℂ) * z.im * Complex.I ≠ 0 := by
    rw [← hconj]
    exact (map_ne_zero _).mpr hd
  have him : (((γ • z).im : ℝ) : ℂ) =
      z.im / (denom γ z * (denom γ z - 2 * (γ 1 0 : ℂ) * z.im * Complex.I)) := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, ← Complex.mul_conj, hconj]
  simp only [E2Star, him]
  rw [sub_mul, h, zpow_neg, zpow_two]
  field_simp
  ring

/-- `E₂*(i) = E₂(i) - 3/π`: the correction term is present. -/
theorem E2Star_I : E2Star UpperHalfPlane.I = E2 UpperHalfPlane.I - 3 / π := by
  simp [E2Star, UpperHalfPlane.I_im]

/-- `G₂* = (π²/6) E₂*`. -/
theorem latticeG2Star_eq : latticeG2Star = (π ^ 2 / 6 : ℂ) • E2Star := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [latticeG2Star, latticeG2, E2Star, E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  field_simp
  ring

/-- `G₂*` is invariant under the weight-2 slash action of `SL(2, ℤ)`. -/
theorem latticeG2Star_slash (γ : SL(2, ℤ)) : latticeG2Star ∣[(2 : ℤ)] γ = latticeG2Star := by
  rw [latticeG2Star_eq, ModularForm.SL_smul_slash, E2Star_slash]

/-- `𝔾₂* = -E₂*/24`. -/
theorem rationalG2Star_eq : rationalG2Star = (-1 / 24 : ℂ) • E2Star := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [rationalG2Star, rationalG2, E2Star, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- `𝔾₂*` is invariant under the weight-2 slash action of `SL(2, ℤ)`. -/
theorem rationalG2Star_slash (γ : SL(2, ℤ)) :
    rationalG2Star ∣[(2 : ℤ)] γ = rationalG2Star := by
  rw [rationalG2Star_eq, ModularForm.SL_smul_slash, E2Star_slash]

end EisensteinSeries

namespace ModularForm

/-- The exponent data of `θ_M(z) = η(z)²/η(2z)`. -/
def thetaMExponents : ℕ+ →₀ ℤ := Finsupp.single 1 2 + Finsupp.single 2 (-1)

/-- The exponent data of `θ_M(2z) = η(2z)²/η(4z)`, a rescaling of `θ_M`. -/
def thetaMRescaledExponents : ℕ+ →₀ ℤ := Finsupp.single 2 2 + Finsupp.single 4 (-1)

/-- The exponent data of `η(2z)η(3z)`: levels `2, 3`, neither equal to `1`. -/
def etaTwoThreeExponents : ℕ+ →₀ ℤ := Finsupp.single 2 1 + Finsupp.single 3 1

/-- The eta-quotient of `θ_M` is `η(z)²/η(2z)`. -/
theorem etaQuotient_thetaM (z : ℍ) :
    etaQuotient thetaMExponents z = eta z ^ 2 / eta (2 * z) := by
  have hd : Disjoint (Finsupp.single (1 : ℕ+) (2 : ℤ)).support
      (Finsupp.single (2 : ℕ+) (-1 : ℤ)).support :=
    (Finsupp.support_single_disjoint (by norm_num) (by norm_num)).mpr (by decide)
  rw [etaQuotient, thetaMExponents, Finsupp.prod_add_index_of_disjoint hd,
    Finsupp.prod_single_index, Finsupp.prod_single_index] <;> simp [div_eq_mul_inv]

/-- The eta-quotient `η(z)²⁴` is the discriminant `Δ`. -/
theorem etaQuotient_single_one_24 : etaQuotient (Finsupp.single 1 24) = discriminant := by
  funext z
  rw [etaQuotient, Finsupp.prod_single_index] <;> simp [discriminant]

/-- `θ_M = η(z)²/η(2z)` is primitive. -/
theorem isPrimitiveEtaQuotient_thetaM : IsPrimitiveEtaQuotient thetaMExponents := by
  intro d hd
  have h1 := hd 1 (by simp [thetaMExponents])
  simpa using h1

/-- `θ_M(2z) = η(2z)²/η(4z)` is not primitive: `2` divides both levels. -/
theorem not_isPrimitiveEtaQuotient_thetaMRescaled :
    ¬ IsPrimitiveEtaQuotient thetaMRescaledExponents := by
  intro h
  have h2 := h 2 (fun n hn ↦ by
    rw [Finsupp.mem_support_iff] at hn
    by_cases h2 : n = 2
    · subst h2; norm_num
    by_cases h4 : n = 4
    · subst h4; norm_num
    · exact absurd (by simp [thetaMRescaledExponents, Ne.symm h2, Ne.symm h4]) hn)
  omega

/-- `η(2z)η(3z)` is primitive although no level is `1`. -/
theorem isPrimitiveEtaQuotient_etaTwoThree : IsPrimitiveEtaQuotient etaTwoThreeExponents := by
  intro d hd
  have h2 := hd 2 (by simp [etaTwoThreeExponents])
  have h3 := hd 3 (by simp [etaTwoThreeExponents])
  simp only [PNat.val_ofNat] at h2 h3
  have := Nat.dvd_sub h3 h2
  simpa using this

/-- The empty eta-quotient (the constant `1`) is not primitive. -/
theorem not_isPrimitiveEtaQuotient_zero : ¬ IsPrimitiveEtaQuotient 0 := by
  intro h
  have := h 2 (by simp)
  omega

/-- Test for `η`: `η²⁴ = Δ = q + O(q²)`. -/
theorem eta_pow_24_qExpansion_coeff_one :
    (qExpansion 1 (fun z : ℍ ↦ eta z ^ 24)).coeff 1 = 1 :=
  discriminant_qExpansion_coeff_one

/-- `S` fixes `i`. -/
lemma S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I, inv_neg,
    Complex.inv_I, neg_neg]

/-- `S ρ = T ρ = ρ + 1`. -/
lemma S_smul_ρ : ModularGroup.S • ρ = ModularGroup.T • ρ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    UpperHalfPlane.coe_mk, Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_left (by linear_combination -ρ_sq)).symm

/-- The automorphy factor of `T` is `1`. -/
lemma denom_T_eq_one (z : ℍ) : denom ModularGroup.T z = 1 := by
  simp [ModularGroup.denom_apply, ModularGroup.coe_T]

/-- `E₆(i) = 0`. -/
theorem E₆_I : E₆ UpperHalfPlane.I = 0 := by
  have hS := ModularForm.apply_smul_mul_denom_zpow E₆ ModularGroup.S UpperHalfPlane.I
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num
  rw [S_smul_I, ModularGroup.denom_S, UpperHalfPlane.coe_I, zpow_neg, zpow_ofNat, hI6,
    inv_neg_one] at hS
  have h2 : (2 : ℂ) * E₆ UpperHalfPlane.I = 0 := by linear_combination -hS
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `E₄(ρ) = 0` at `ρ = e^{2πi/3}`. -/
theorem E₄_ρ : E₄ ρ = 0 := by
  have hS := ModularForm.apply_smul_mul_denom_zpow E₄ ModularGroup.S ρ
  have hT := ModularForm.apply_smul_mul_denom_zpow E₄ ModularGroup.T ρ
  have h4 : (ρ : ℂ) ^ 4 = ρ := by linear_combination ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
  rw [denom_T_eq_one, one_zpow, mul_one] at hT
  rw [S_smul_ρ, ModularGroup.denom_S, hT, zpow_neg, zpow_ofNat, h4] at hS
  have hne0 : (ρ : ℂ) ≠ 0 := ρ.ne_zero
  have hne1 : (ρ : ℂ) ≠ 1 := fun h ↦ by
    have h' := congrArg Complex.im h
    rw [coe_im, Complex.one_im] at h'
    exact ρ.im_pos.ne' h'
  have h' : E₄ ρ * (ρ : ℂ)⁻¹ * ρ = E₄ ρ * ρ := by rw [hS]
  rw [inv_mul_cancel_right₀ hne0] at h'
  have h'' : E₄ ρ * ((ρ : ℂ) - 1) = 0 := by linear_combination -h'
  exact (mul_eq_zero.mp h'').resolve_right (sub_ne_zero.mpr hne1)

/-- `j(i) = 1728`. -/
theorem jInvariant_I : jInvariant UpperHalfPlane.I = 1728 := by
  have hΔ := discriminant_ne_zero UpperHalfPlane.I
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, E₆_I] at hΔ
  have h4 : E₄ UpperHalfPlane.I ^ 3 ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
  rw [jInvariant, discriminant_eq_E₄_cube_sub_E₆_sq, E₆_I, zero_pow two_ne_zero, sub_zero,
    div_div_cancel₀ h4]

/-- `j(ρ) = 0` at `ρ = e^{2πi/3}`. -/
theorem jInvariant_ρ : jInvariant ρ = 0 := by
  simp [jInvariant, E₄_ρ]

/-- `j(i) - 744 = 984`. -/
theorem normalizedHauptmodul_I : normalizedHauptmodul UpperHalfPlane.I = 984 := by
  rw [normalizedHauptmodul, jInvariant_I]; norm_num

/-- `j(ρ) - 744 = -744`. -/
theorem normalizedHauptmodul_ρ : normalizedHauptmodul ρ = -744 := by
  rw [normalizedHauptmodul, jInvariant_ρ]; norm_num

end ModularForm
