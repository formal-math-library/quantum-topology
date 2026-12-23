import Canon.NumberTheory.ModularForms.CongruenceModular
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

open UpperHalfPlane Asymptotics Filter CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Real Topology Pointwise

namespace ModularForm.IsModularForCongruenceSubgroup

/-- The Eisenstein series `E_{3, (0, 1)}` of weight `3` for `Γ(3)` divided by the discriminant `Δ`
is modular for a congruence subgroup, in weight `3 - 12 = -9`. It has a pole at the cusp `∞` (the
constant term of `E_{3, (0, 1)}` is `1` and `Δ` vanishes at `∞`), and being a nonzero form of odd
weight it is not invariant under `-1`, so not of level one. -/
theorem eisensteinSeriesMF_div_discriminant :
    IsModularForCongruenceSubgroup (3 - 12)
      (⇑(eisensteinSeriesMF (N := 3) (k := 3) le_rfl ![0, 1]) / discriminant) := by
  set f := eisensteinSeriesMF (N := 3) (k := 3) le_rfl ![0, 1]
  have hΔ : ∀ γ : SL(2, ℤ), discriminant ∣[(12 : ℤ)] γ = discriminant :=
    SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
      discriminant_T_invariant
  refine ⟨Gamma 3, Gamma_is_cong_sub 3, fun γ hγ => ?_, ?_, fun γ => ⟨2 * π, ?_⟩⟩
  · have hfγ : ⇑f ∣[(3 : ℤ)] γ = ⇑f :=
      SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
    rw [div_slash_SL2, hΔ, hfγ]
  · exact f.holo'.div CuspForm.discriminant.holo' discriminant_ne_zero
  · rw [div_slash_SL2, hΔ]
    have hb : (⇑f ∣[(3 : ℤ)] γ) =O[atImInfty] (1 : ℍ → ℝ) :=
      ModularFormClass.bdd_at_infty_slash f γ
    have hinv : (fun τ : ℍ => (discriminant τ)⁻¹) =O[atImInfty]
        fun τ => Real.exp (2 * π * τ.im) :=
      (exp_isBigO_discriminant.inv_rev
        (Eventually.of_forall fun τ h => absurd h (Real.exp_pos _).ne')).congr_right
        fun τ => by rw [← Real.exp_neg]; congr 1; ring
    refine (hb.mul hinv).congr (fun τ => ?_) (fun τ => ?_)
    · simp [div_eq_mul_inv]
    · simp

/-- The function `τ ↦ 1 / (τ + i)` is holomorphic on `ℍ` and bounded by `1` after every slash
`∣[0] γ` (as `Im (γτ + i) > 1`), so it is of moderate growth at every cusp; but it is not modular
for a congruence subgroup in weight `0`: a congruence subgroup contains `T^N` for some `N ≥ 1`, and
`1 / (2i + N) ≠ 1 / (2i)`. -/
theorem not_inv_add_I :
    ¬ IsModularForCongruenceSubgroup 0 (fun τ : ℍ => ((τ : ℂ) + Complex.I)⁻¹) := by
  rintro ⟨Γ, ⟨N, hN, hle⟩, hinv, -, -⟩
  have hT : ModularGroup.T ^ (N : ℤ) ∈ Γ := hle (by
    have := ModularGroup_T_pow_mem_Gamma (N : ℤ) (N : ℤ) dvd_rfl
    rwa [Int.natAbs_natCast] at this)
  have h := congrFun (hinv _ hT) UpperHalfPlane.I
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one] at h
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  simp at h
  exact hN (by simpa using h)

/-- Modularity for a congruence subgroup is stable under the slash action of `SL(2, ℤ)`: if `f` is
modular for `Γ'`, then `f ∣[k] γ` is modular for `γ⁻¹ Γ' γ`. This needs meromorphy at every cusp,
not only at `∞`. -/
theorem slash {k : ℤ} {f : ℍ → ℂ} (hf : IsModularForCongruenceSubgroup k f) (γ : SL(2, ℤ)) :
    IsModularForCongruenceSubgroup k (f ∣[k] γ) := by
  obtain ⟨Γ, hΓ, hinv, hhol, hmer⟩ := hf
  refine ⟨ConjAct.toConjAct γ⁻¹ • Γ, conj_cong_is_cong _ Γ hΓ, fun δ hδ => ?_, ?_, fun δ => ?_⟩
  · have hδ' : γ * δ * γ⁻¹ ∈ Γ := by
      simpa [Subgroup.mem_inv_pointwise_smul_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        ConjAct.toConjAct_smul] using hδ
    rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (γ * δ) γ, SlashAction.slash_mul,
      hinv _ hδ']
  · exact hhol.slash k (γ : GL (Fin 2) ℝ)
  · rw [← SlashAction.slash_mul]
    exact hmer (γ * δ)

/-- The indicator of the orbit `SL(2, ℤ) · i` is `SL(2, ℤ)`-invariant of weight `0`, bounded, and
meromorphic on `ℍ` (it vanishes off a discrete set), but it is not modular for a congruence
subgroup: it is not holomorphic, being `1` at `i` and `0` at `i(1 + t)` for `t > 0`. -/
theorem not_indicator_orbit_I :
    ¬ IsModularForCongruenceSubgroup 0
      ((MulAction.orbit SL(2, ℤ) UpperHalfPlane.I).indicator (1 : ℍ → ℂ)) := by
  rintro ⟨-, -, -, hhol, -⟩
  set f := (MulAction.orbit SL(2, ℤ) UpperHalfPlane.I).indicator (1 : ℍ → ℂ) with hf
  have hopen : {z : ℂ | 0 < z.im} ∈ 𝓝 Complex.I :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  have hcont : ContinuousAt (f ∘ ofComplex) Complex.I :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hhol).differentiableAt hopen).continuousAt
  have hpath : Tendsto (fun t : ℝ => Complex.I * (1 + (t : ℂ))) (𝓝[>] 0) (𝓝 Complex.I) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous (fun t : ℝ => Complex.I * (1 + (t : ℂ))) := by fun_prop
    convert hc.tendsto 0 using 2
    simp
  have hI : (f ∘ ofComplex) Complex.I = 1 := by
    have hIpos : 0 < Complex.I.im := by simp
    have hmem : (⟨Complex.I, hIpos⟩ : ℍ) ∈ MulAction.orbit SL(2, ℤ) UpperHalfPlane.I :=
      MulAction.mem_orbit_self _
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hIpos, hf,
      Set.indicator_of_mem hmem, Pi.one_apply]
  have hev : ((f ∘ ofComplex) ∘ fun t : ℝ => Complex.I * (1 + (t : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpos : 0 < (Complex.I * (1 + (t : ℂ))).im := by simp; linarith
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hpos, hf]
    apply Set.indicator_of_notMem
    intro hmem
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp hmem
    have him := congrArg UpperHalfPlane.im hγ
    rw [ModularGroup.im_smul_eq_div_normSq] at him
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)
      rw [Matrix.SpecialLinearGroup.det_coe] at this
      exact this.symm
    have h2 : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) ^ 2 = 1 := by rw [hdet]; norm_num
    have hL : 1 ≤ (γ 0 0 ^ 2 + γ 0 1 ^ 2) * (γ 1 0 ^ 2 + γ 1 1 ^ 2) := by
      nlinarith [sq_nonneg (γ 0 0 * γ 1 0 + γ 0 1 * γ 1 1), h2]
    have hcd : (1 : ℤ) ≤ γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
      rcases (show (0 : ℤ) ≤ γ 1 0 ^ 2 + γ 1 1 ^ 2 by positivity).lt_or_eq with h | h
      · simpa using Int.lt_iff_add_one_le.mp h
      · rw [← h, mul_zero] at hL
        norm_num at hL
    have hcd' : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by exact_mod_cast hcd
    have hnorm : 1 ≤ Complex.normSq (denom γ UpperHalfPlane.I) := by
      rw [ModularGroup.denom_apply]
      simp [Complex.normSq_apply]
      nlinarith [hcd']
    have hlhs : UpperHalfPlane.I.im / Complex.normSq (denom γ UpperHalfPlane.I) ≤ 1 := by
      rw [UpperHalfPlane.I_im]
      exact div_le_one_of_le₀ hnorm (by positivity)
    have hrhs : (⟨Complex.I * (1 + (t : ℂ)), hpos⟩ : ℍ).im = 1 + t := by
      change (Complex.I * (1 + (t : ℂ))).im = 1 + t
      simp
    rw [him, hrhs] at hlhs
    linarith
  have h0 := tendsto_nhds_unique ((hcont.tendsto.comp hpath).congr' hev) tendsto_const_nhds
  rw [hI] at h0
  exact one_ne_zero h0

end ModularForm.IsModularForCongruenceSubgroup

