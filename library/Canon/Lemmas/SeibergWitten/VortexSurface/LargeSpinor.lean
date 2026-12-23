/-
Variations of fields on the product are small where the spinor is large.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WeightedEstimate

/-!
# Variations where the spinor is large

Let a spinor be of size `ρ`, like its derivatives. Then the linearised Seiberg-Witten equations at
fields near it bound variations with the factor `ρ⁻¹`.

## Main result

* `SeibergWitten.VortexSurface.exists_pathMean_smul_le_of_le_norm`
-/

open MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Where the spinor is large** and its derivatives are not larger, the linearised equations at
nearby fields bound variations with the factor `ρ⁻¹`. -/
theorem exists_pathMean_smul_le_of_le_norm
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ : ℝ) (A₀ φ₀ A φ : ℝ → Y → ℍ[ℝ]) (χ : ℝ → Y → ℝ) (U : ℝ → Y → SpinorPair),
      s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) →
      (∀ t y, |χ t y| ≤ K ∧ ∀ i, |pathDeriv e χ t y (unit i)| ≤ K) →
      (∀ t y, χ t y ≠ 0 → ρ ≤ K * ‖φ₀ t y‖ ∧
        (∀ i, ‖spinorDeriv he u A₀ φ₀ t y (unit i)‖ ≤ K * ρ) ∧
          ‖A t y - A₀ t y‖ ≤ 1 ∧ ‖φ t y - φ₀ t y‖ ≤ 1) → IsTestField Set.univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, h1⟩ := exists_integral_massive_le (he := he) hu hu0
  obtain ⟨L, hL⟩ : ∃ L, L = max 1 K := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL ▸ le_max_left _ _
  have hKL : K ≤ L := hL ▸ le_max_right _ _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  refine ⟨16 * L ^ 2, max (8 * L) (L * (16 * L ^ 2 + 4 * |C₁|)),
    fun s ρ A₀ φ₀ A φ χ U hs hρ hA₀ hφ₀ hA hφ hχ hχK h hU => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := by linarith
  have hV : IsTestField Set.univ fun t y => χ t y • U t y :=
    hU.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hχ
  -- the estimate at the fields with the large spinor
  have h2 := h1 A₀ φ₀ _ s hA₀ hφ₀ hV hs
  have h3 : (ρ / (2 * L) * pathMean e fun t y => χ t y • U t y) ^ 2 ≤
      pathMean e (pathHessian he u s A₀ φ₀ fun t y => χ t y • U t y) ^ 2 := by
    refine le_trans ?_ h2
    rw [mul_pow, pathMean_sq, ← integral_const_mul]
    refine integral_mono ((hV.integrable_norm_sq he).const_mul _) (hV.integrable_mul_norm_sq he
      (((hφ₀.continuous.norm.pow 2).sub (continuous_finsetSum _ fun k _ =>
        (contMDiff_spinorDeriv hn hA₀ hφ₀ (unit k)).continuous.norm)).sub
          (continuous_const.mul hφ₀.continuous.norm))) fun p => ?_
    rcases eq_or_ne (χ p.1 p.2) 0 with h0 | h0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨h4, h5, -⟩ := h p.1 p.2 h0
      have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
      have h7 : ρ ≤ L * ‖φ₀ p.1 p.2‖ := h4.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
      have h8 : 16 * L ^ 2 + 4 * |C₁| ≤ ‖φ₀ p.1 p.2‖ := le_of_mul_le_mul_left (hρ2.trans h7) hL0
      have h9 : K * ρ ≤ L * (L * ‖φ₀ p.1 p.2‖) := mul_le_mul hKL h7 hρ0.le hL0.le
      have h10 : (ρ / (2 * L)) ^ 2 ≤ ‖φ₀ p.1 p.2‖ ^ 2 / 4 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [pow_le_pow_left₀ hρ0.le h7 2, mul_pow L ‖φ₀ p.1 p.2‖ 2]
      have h11 := mul_le_mul_of_nonneg_right h8 (norm_nonneg (φ₀ p.1 p.2))
      have h12 := mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg (φ₀ p.1 p.2))
      have h13 : 0 ≤ L ^ 2 * ‖φ₀ p.1 p.2‖ := by positivity
      have h14 : 0 ≤ |C₁| * ‖φ₀ p.1 p.2‖ := by positivity
      push_cast at h6
      nlinarith
  have h4 := (sq_le_sq₀ (mul_nonneg (by positivity) (pathMean_nonneg _)) (pathMean_nonneg _)).1 h3
  -- the equations at the nearby fields
  have h5 : pathMean e (pathHessian he u s A₀ φ₀ fun t y => χ t y • U t y) ≤
      1 * pathMean e (pathHessian he u s A φ fun t y => χ t y • U t y) +
        2 * pathMean e fun t y => χ t y • U t y := by
    refine (IsTestField.pathHessian hu hu0 hA hφ hV s).pathMean_le_add he hV zero_le_one
      zero_le_two fun t y => ?_
    rw [pathHessian_eq_add A φ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_fieldTerm_le hs (hn1 y) _ _
      _).trans ?_))
    rcases eq_or_ne (χ t y) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨-, -, h5, h6⟩ := h t y h0
      rw [norm_sub_rev] at h5 h6
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h6 := pathMean_pathHessian_smul_le (he := he) hu hu0 hs hL0.le hA hφ hχ hU
    fun t y _ => ⟨(hχK t y).1.trans hKL, fun i => ((hχK t y).2 i).trans hKL⟩
  have h7 : 2 ≤ ρ / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h8 := mul_le_mul_of_nonneg_right h7 (pathMean_nonneg (e := e) fun t y => χ t y • U t y)
  have h9 : ρ / (4 * L) * pathMean e (fun t y => χ t y • U t y) ≤
      L * pathMean e (pathHessian he u s A φ U) + 4 * L * pathMean e U := by
    have h10 : ρ / (2 * L) = ρ / (4 * L) + ρ / (4 * L) := by field_simp; norm_num
    rw [h10] at h4
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 4 * L)
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h10
  refine h10.trans ?_
  have h11 : 0 ≤ L ^ 2 * pathMean e (pathHessian he u s A φ U) :=
    mul_nonneg (sq_nonneg L) (pathMean_nonneg _)
  linarith

end SeibergWitten.VortexSurface
