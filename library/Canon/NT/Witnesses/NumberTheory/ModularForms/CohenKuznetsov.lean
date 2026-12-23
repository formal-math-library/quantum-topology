import Canon.NumberTheory.ModularForms.CohenKuznetsov
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

open UpperHalfPlane hiding I
open Complex Filter Asymptotics
open scoped MatrixGroups Manifold

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.CohenKuznetsov

/-- `SL(2, ℤ)` as a subgroup of `SL(2, ℝ)`. -/
def levelOne : Subgroup SL(2, ℝ) := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- A holomorphic `f` with `|f(z)| ≤ K (1 + y + 1/y)^N` on `ℍ` is in `Hol₀(ℍ)`. -/
lemma mem_holomorphicModerateGrowth_of_bound {f : ℍ → ℂ} (hf : MDiff f) (K : ℝ) (N : ℕ)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N) : f ∈ holomorphicModerateGrowth := by
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hb UpperHalfPlane.I)
    have hP : 0 < (1 + UpperHalfPlane.I.im + UpperHalfPlane.I.im⁻¹) ^ N := by
      have := UpperHalfPlane.I.im_pos
      positivity
    by_contra hK
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hK) hP]
  refine ⟨hf, fun C hC ↦ ⟨?_, ?_⟩⟩
  · refine IsBigO.of_bound (K * 3 ^ N * (N.factorial / C ^ N)) ?_
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im] with z hz
    have hy := z.im_pos
    have h1 : (1 + z.im + z.im⁻¹) ^ N ≤ (3 * z.im) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [inv_le_one_of_one_le₀ hz]) N
    have h2 : (C * z.im) ^ N / N.factorial ≤ Real.exp (C * z.im) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N := hb z
      _ ≤ K * (3 * z.im) ^ N := mul_le_mul_of_nonneg_left h1 hK
      _ = K * 3 ^ N * (N.factorial / C ^ N) * ((C * z.im) ^ N / N.factorial) := by
        have : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
        ring
      _ ≤ K * 3 ^ N * (N.factorial / C ^ N) * Real.exp (C * z.im) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  · refine IsBigO.of_bound (K * 3 ^ N * (N.factorial / C ^ N)) ?_
    filter_upwards [(eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).comap
      UpperHalfPlane.im] with z hz
    have hy := z.im_pos
    have h1 : (1 + z.im + z.im⁻¹) ^ N ≤ (3 * z.im⁻¹) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      have : 1 ≤ z.im⁻¹ := one_le_inv₀ hy |>.mpr hz.2
      linarith [hz.2]
    have h2 : (C / z.im) ^ N / N.factorial ≤ Real.exp (C / z.im) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N := hb z
      _ ≤ K * (3 * z.im⁻¹) ^ N := mul_le_mul_of_nonneg_left h1 hK
      _ = K * 3 ^ N * (N.factorial / C ^ N) * ((C / z.im) ^ N / N.factorial) := by
        have : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
        ring
      _ ≤ K * 3 ^ N * (N.factorial / C ^ N) * Real.exp (C / z.im) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `E₄ ∈ Hol₀(ℍ)`: `|E₄(z)| ≤ C max(1, y⁻⁴) ≤ C (1 + y + 1/y)⁴`. -/
lemma E₄_mem_holomorphicModerateGrowth : ⇑ModularForm.E₄ ∈ holomorphicModerateGrowth := by
  obtain ⟨C, hC⟩ := ModularFormClass.exists_bound (by norm_num : (0 : ℤ) ≤ 4) ModularForm.E₄
  refine mem_holomorphicModerateGrowth_of_bound (ModularFormClass.holo ModularForm.E₄) C 4
    fun z ↦ (hC z).trans ?_
  have hy := z.im_pos
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC z)
    have : 0 < max 1 (1 / z.im ^ (4 : ℤ)) := lt_max_of_lt_left one_pos
    exact nonneg_of_mul_nonneg_left h this
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC0
  · exact one_le_pow₀ (by linarith [inv_pos.mpr hy])
  · rw [one_div, zpow_ofNat, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4

/-- For `f` holomorphic of moderate growth with `f(γz) = (cz+d)^{2h} f(z)` on `Γ`, the one-term
operator `f D^{-h}` is `(h + 1)`-twisted `Γ`-invariant (Bol's identity). -/
theorem isTwistedInvariantPseudoDiff_single {Γ : Subgroup SL(2, ℝ)} (h : ℤ) {f : ℍ → ℂ}
    (hf : f ∈ holomorphicModerateGrowth)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = denom γ z ^ (2 * h) * f z) :
    ModularForm.IsTwistedInvariantPseudoDiff Γ ((h : ℂ) + 1) (HahnSeries.single h f) := by
  refine ⟨fun n ↦ ?_, fun γ hγ N z ↦ ?_⟩
  · rw [HahnSeries.coeff_single]
    split_ifs
    · exact hf
    · exact zero_mem _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HahnSeries.coeff_single]
    split_ifs with hN
    · have hd : denom γ z ≠ 0 := denom_ne_zero _ z
      have hfun : (fun w : ℍ ↦ denom γ w ^ (-(N - j) - 1)) =
          fun w : ℍ ↦ denom γ w ^ (-((h : ℂ) + 1)) := by
        funext w
        rw [show -((h : ℂ) + 1) = ((-(N - j) - 1 : ℤ) : ℂ) by rw [hN]; push_cast; ring,
          Complex.cpow_intCast]
      rw [hfun, hinv γ hγ z, hN, show ((h : ℂ) + 1) = ((h + 1 : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, show h + 1 = 2 * h + (1 - h) by ring, zpow_add₀ hd]
      ring
    · simp

/-- **Model.** `E₄ D^{-2}` (`X = D^{-1}`, leading coefficient the weight-`4` Eisenstein series
`E₄ = 1 + 240q + ⋯`) is a `3`-twisted `SL(2, ℤ)`-invariant pseudodifferential operator: the
twisted law `Ψ(γz) = (cz+d)³ Ψ(z) (cz+d)^{-3}` is Bol's identity for `(J²D)^{-2}`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, 'Exotic Multiplications
of Modular Forms', p. 57 (twisted invariant operators with leading coefficient in `M_{2h}(Γ)`). -/
theorem isTwistedInvariantPseudoDiff_E₄ :
    ModularForm.IsTwistedInvariantPseudoDiff levelOne 3 (HahnSeries.single 2 ⇑ModularForm.E₄) := by
  have h := isTwistedInvariantPseudoDiff_single (Γ := levelOne) 2 E₄_mem_holomorphicModerateGrowth
    ?_
  · norm_num at h
    exact h
  · rintro γ ⟨g, rfl⟩ z
    exact SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) ModularForm.E₄
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) z

/-- `E₄ D^{-2}` is a non-zero operator: its `D^{-2}` coefficient is `E₄ ≠ 0`. -/
theorem single_E₄_ne_zero : (HahnSeries.single 2 ⇑ModularForm.E₄ : LaurentSeries (ℍ → ℂ)) ≠ 0 := by
  rw [Ne, HahnSeries.single_eq_zero_iff]
  intro h
  exact EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 4) (by decide) (DFunLike.coe_injective h)

end NT.Witnesses.NumberTheory.ModularForms.CohenKuznetsov
