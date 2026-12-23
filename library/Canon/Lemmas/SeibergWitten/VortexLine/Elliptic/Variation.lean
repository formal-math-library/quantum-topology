/-
Solutions in a tube without flow hardly change in time.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Flow
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Time

/-!
# Solutions in a tube without flow

## Main result

* `SeibergWitten.VortexLine.exists_integral_sq_sub_sq_le`: **the norm of the section hardly changes
  in time.**
-/

open Complex Set Metric MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- **The norm of the section hardly changes in time**, if there is no flow. -/
theorem exists_integral_sq_sub_sq_le {κ : ℝ} (hκ : 0 < κ) (K : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ R θ : ℝ) (s : ℝ → ℂ → ℝ) (q α b : ℝ → ℂ → ℂ), 1 ≤ ρ → 1 ≤ R → θ ≤ 1 →
      (K + 1) * (2 + 6 * κ) ≤ θ * ρ →
      IsTubeSolution κ K ρ (4 * R) (fun _ => 0) (fun _ => (0 : ℝ)) s q α b →
      (∀ t, IsParallelNear κ K ρ R θ (α t)) → ∀ t,
        ∫ z, discCutoff R z * ‖‖α (t + l) z‖ ^ 2 - ‖α t z‖ ^ 2‖ ^ 2 ≤ C * (R ^ 4 * θ) := by
  obtain hK | hK := lt_or_ge K 0
  · refine ⟨0, le_rfl, fun ρ R θ s q α b hρ hR _ _ h => ?_⟩
    have h1 := (norm_nonneg _).trans (h.norm_dbar_first_le 0 0 (by rw [norm_zero]; linarith))
    exact absurd (nonneg_of_mul_nonneg_left h1 (inv_pos.2 (one_pos.trans_le hρ))) hK.not_ge
  obtain ⟨C, hC, H⟩ := exists_energy_function hκ le_rfl K
  set C' := 2 * (1 + K) / κ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨Real.exp l * (C' * (C * (1 + l))), by positivity,
    fun ρ R θ s q α b hρ hR hθ hρθ h hfar t₀ => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨Ψ, Ψ', hΨ, hΨ', H⟩ := H ρ R θ s q α b hρ hR hθ hρθ h
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 4 * R} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  set F : ℝ × ℂ → ℝ := fun p => discCutoff R p.2 • (‖α p.1 p.2‖ ^ 2 - ‖α t₀ p.2‖ ^ 2) ^ 2 with hF
  have hFs : ContDiff ℝ ∞ F := by
    refine contDiff_discCutoff_smul (x := fun t z => (‖α t z‖ ^ 2 - ‖α t₀ z‖ ^ 2) ^ 2)
      (((h.contDiffOn_first.norm_sq ℝ).sub ((h.contDiffOn_first.norm_sq ℝ).comp
        (contDiff_const.prodMk contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℂ => (t₀, p.2)).contDiffOn
        fun p hp => hp)).pow 2) hR0 (by linarith)
  have hF0 (t : ℝ) (z : ℂ) (hz : 2 * R ≤ ‖z‖) : F (t, z) = 0 := by
    rw [hF]
    beta_reduce
    rw [discCutoff_eq_zero hR0 (by linarith), zero_smul]
  have hG (t : ℝ) := hasDerivAt_integral hFs hF0 t
  -- the derivative
  have hd (t : ℝ) {z : ℂ} (hz : ‖z‖ < 2 * R) : deriv (fun t' => F (t', z)) t ≤
      F (t, z) + C' * (discCutoff R z * (2 * κ * ‖del (q t) (b t) z‖ ^ 2)) := by
    have h1 : DifferentiableAt ℝ (fun t' => α t' z) t :=
      ((h.contDiffOn_first.contDiffAt (ho.mem_nhds (by simp; linarith))).differentiableAt
        (by simp)).comp (f := fun t' => (t', z)) t (by fun_prop)
    have h2 : |inner ℝ (α t z) (deriv (fun t' => α t' z) t)| ≤ ‖α t z‖ * ‖del (q t) (b t) z‖ := by
      simpa [flow] using h.abs_inner_le t (by linarith : ‖z‖ < 4 * R)
    have h3 : ‖α t z‖ ^ 2 ≤ 1 + K := (h.norm_first_sq_le t z (by linarith)).trans
      (add_le_add_right (div_le_self hK (one_le_pow₀ hρ)) 1)
    have h4 : HasDerivAt (fun t' => F (t', z)) _ t :=
      ((h1.hasDerivAt.norm_sq.sub_const (‖α t₀ z‖ ^ 2)).fun_pow 2).const_mul (discCutoff R z)
    rw [h4.deriv, hF]
    have h5 := (discCutoff_mem R z).1
    set x := ‖α t z‖ ^ 2 - ‖α t₀ z‖ ^ 2
    set y := inner ℝ (α t z) (deriv (fun t' => α t' z) t)
    have h6 : y ^ 2 ≤ (1 + K) * ‖del (q t) (b t) z‖ ^ 2 := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have h7 : C' * (2 * κ) = 4 * (1 + K) := by
      rw [hC']
      field_simp
      norm_num
    have h8 : 2 * x * (2 * y) ≤ x ^ 2 + C' * (2 * κ) * ‖del (q t) (b t) z‖ ^ 2 := by
      rw [h7]
      nlinarith [sq_nonneg (x - 2 * y)]
    have h9 := mul_le_mul_of_nonneg_left h8 h5
    simp only [Nat.cast_ofNat, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    linarith
  have hint (t : ℝ) : Integrable fun z => discCutoff R z * (2 * κ * ‖del (q t) (b t) z‖ ^ 2) := by
    have ht : ContDiff ℝ ∞ fun z : ℂ => (t, z) := contDiff_const.prodMk contDiff_id
    have hz (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : ‖z‖ < 4 * R :=
      (mem_ball_zero_iff.1 hz).trans (by linarith)
    have h1 := h.contDiffOn_second.comp ht.contDiffOn hz
    exact integrable_discCutoff_mul hR0 (continuousOn_const.mul
      (((continuousOn_const.mul (contDiffOn_wirtinger isOpen_ball h1).1.continuousOn).sub
        ((continuousOn_const.mul (continuous_conj.comp_continuousOn
          (h.contDiffOn_connection.comp ht.contDiffOn hz).continuousOn)).mul
            h1.continuousOn)).norm.pow 2))
  have hsupp {f : ℂ → ℝ} (hf : ∀ z, 2 * R ≤ ‖z‖ → f z = 0) : HasCompactSupport f :=
    .intro (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => hf z
      (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  have hG' (t : ℝ) : ∫ z, deriv (fun t' => F (t', z)) t ≤ (∫ z, F (t, z)) + C' * Ψ' t := by
    have h1 := (hΨ' t (hfar t)).2
    simp only [ofReal_zero, zero_mul, along, map_zero, add_zero, zero_div, norm_mul, norm_I,
      one_mul] at h1
    have ht : Continuous fun z : ℂ => (t, z) := by fun_prop
    have h2 : Integrable fun z => F (t, z) :=
      (hFs.continuous.comp ht).integrable_of_hasCompactSupport (hsupp (hF0 t))
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h1 hC'0) _)
    rw [← integral_const_mul, ← integral_add h2 ((hint t).const_mul C')]
    refine integral_mono ?_ (h2.add ((hint t).const_mul C')) fun z => ?_
    · exact ((contDiff_deriv (x := fun t z => F (t, z)) hFs).continuous.comp
        ht).integrable_of_hasCompactSupport (hsupp fun z hz => by simp [hF0 _ z hz])
    · by_cases hz : ‖z‖ < 2 * R
      · exact hd t hz
      · have h3 : discCutoff R z = 0 := discCutoff_eq_zero hR0 (by linarith)
        simp [hF, h3]
  have hΨ0 (t : ℝ) : 0 ≤ Ψ' t := (integral_nonneg fun z =>
    mul_nonneg (discCutoff_mem R z).1 (sq_nonneg _)).trans (hΨ' t (hfar t)).1
  have hf (t : ℝ) : HasDerivAt (fun t => Real.exp (t₀ - t) * (∫ z, F (t, z)) - C' * Ψ t)
      (Real.exp (t₀ - t) * -1 * (∫ z, F (t, z)) +
        Real.exp (t₀ - t) * (∫ z, deriv (fun t' => F (t', z)) t) - C' * Ψ' t) t :=
    ((((hasDerivAt_id t).const_sub t₀).exp).mul (hG t)).sub ((hΨ t).const_mul C')
  have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ (t₀ + l))
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by
      have h2 : Real.exp (t₀ - t) ≤ 1 := Real.exp_le_one_iff.2
        (by linarith [(interior_subset ht).1])
      have h3 := mul_le_mul_of_nonneg_left (hG' t) (Real.exp_pos (t₀ - t)).le
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC'0 (hΨ0 t))
      linarith) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have h2 : ∫ z, F (t₀, z) = 0 := by simp [hF]
  have h3 := mul_le_mul_of_nonneg_left
    (H t₀ (t₀ + l) (by linarith) (hfar _) (hfar _) (.inl rfl)) hC'0
  rw [add_sub_cancel_left] at h3
  beta_reduce at h1
  rw [h2, mul_zero, sub_add_cancel_left, Real.exp_neg] at h1
  have h4 : (Real.exp l)⁻¹ * (∫ z, F (t₀ + l, z)) ≤ C' * (C * (1 + l) * (R ^ 4 * θ)) := by linarith
  rw [inv_mul_le_iff₀ (Real.exp_pos l)] at h4
  simp only [Real.norm_eq_abs, sq_abs]
  refine h4.trans_eq (by ring)

end SeibergWitten.VortexLine
