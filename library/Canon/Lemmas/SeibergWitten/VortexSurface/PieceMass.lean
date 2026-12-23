/-
The mass of a field with slow directions on the parts of a cover.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ScaleMass
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowCover

/-!
# The mass of fields on a cover by regions with slow directions

On each part of a cover by regions with slow directions functions are not concentrated where the
spinor is small. So they are not on the whole product.

## Main result

* `SeibergWitten.VortexSurface.exists_hasMass_of_isSlowPiece`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- On one part of the cover functions are not concentrated where the spinor is small. -/
private theorem IsSlowPiece.pathMean_mul_sq_le {v n : ℝ → Y → Fin 3 → ℝ} {K ρ : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ} (h : IsSlowPiece he u v n K ρ A φ χ)
    (hu0 : ∀ x, u x ≠ 0) (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hK : 0 ≤ K)
    {f : ℝ → Y → ℝ} (hf : IsTestField (tsupport fun p : ℝ × Y => χ p.1 p.2) f) :
    pathMean e (fun t y => ρ * f t y) ^ 2 ≤
      K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
        pathMean e (fun t y => (‖φ t y‖ + K) * f t y) ^ 2) := by
  obtain ⟨θ, w, Ω, m, A', φ', -, -, hχ, -, hm, h3⟩ := h
  have hfc := hf.isCompactPath
  have h1 := hm.hasMass f ⟨hf.1, hf.2.1, hf.2.2.trans hχ⟩
  have h2 : pathMean e (fun t y => ‖φ' t y‖ * f t y) ≤
      1 * pathMean e fun t y => (‖φ t y‖ + K) * f t y := by
    refine IsCompactPath.pathMean_le_mul he (hfc.of_eq_zero
      ((hφ.norm.add continuous_const).mul hfc.1) fun t y h => by rw [h, mul_zero]) zero_le_one
      fun t y => ?_
    by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => f p.1 p.2
    · rw [one_mul, norm_mul, norm_mul, norm_norm,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg (φ t y)) hK)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h4 := (h3 t y (hχ (hf.2.2 hp))).2.1
      have h5 := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
        (norm_exp_ofReal_mul_I (θ t y)) (φ t y)
      linarith [norm_sub_norm_le (φ' t y)
        (spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)), norm_sub_rev (φ' t y)
        (spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y))]
    · have h4 : f t y = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) hp
      simp [h4]
  have h4 : pathMean e (fun t y => ρ * f t y) ^ 2 = ρ ^ 2 * pathMean e f ^ 2 := by
    simp only [pathMean_sq, norm_mul, mul_pow, MeasureTheory.integral_const_mul]
    rw [Real.norm_eq_abs, sq_abs]
  rw [one_mul] at h2
  rw [h4]
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (pathMean_nonneg _) h2 2) _) hK)

/-- **Functions are not concentrated where the spinor is small** if this is so on the parts of a
cover by regions with slow directions. -/
theorem exists_hasMass_of_isSlowPiece (hu0 : ∀ x, u x ≠ 0) (ι : Type*) [Fintype ι] (K : ℝ) :
    ∃ C : ℝ, ∀ (v n : ℝ → Y → Fin 3 → ℝ) (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (χ : ι → ℝ → Y → ℝ), C ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, ∑ i, χ i t y ^ 2 = 1) → (∀ i, IsSlowPiece he u v n K ρ A φ (χ i)) →
        HasMass Set.univ C ρ φ e := by
  set L : ℝ := 2 * |K| + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨C, hC⟩ := exists_pathMean_mul_sq_le_of_cover he ι hL0
  refine ⟨1 + 4 * |C| * (1 + L ^ 2), fun v n ρ A φ χ hρ hφ hχ h f hf => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ
  have hρC : 4 * |C| * (1 + L ^ 2) ≤ ρ := le_trans (le_add_of_nonneg_left zero_le_one) hρ
  have h1 (i : ι) : IsSlowPiece he u v n L ρ A φ (χ i) :=
    (h i).mono ((le_abs_self K).trans (by rw [hL]; linarith [abs_nonneg K])) (by linarith)
  have h2 (i : ι) (t : ℝ) (y : Y) : |χ i t y| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← hχ t y]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (χ i t y)) (Finset.mem_univ i)
  have hχs (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ i p.1 p.2 := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := h i
    exact h7
  have hχ1 (i : ι) (t : ℝ) (y : Y) : |χ i t y ^ 2| ≤ L := by
    rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) (h2 i t y)).trans (by rw [hL]; linarith [abs_nonneg K])
  have hχ2 (i : ι) (t : ℝ) (y : Y) (j : Fin 4) :
      |pathDeriv e (fun t y => χ i t y ^ 2) t y (unit j)| ≤ L := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h7, -⟩ := h i
    rw [pathDeriv_comp (g := fun x => x ^ 2) ((hχs i).mdifferentiable (by simp) _) (by fun_prop)]
    have h8 : fderiv ℝ (fun x : ℝ => x ^ 2) (χ i t y) (pathDeriv e (χ i) t y (unit j)) =
        2 * (χ i t y * pathDeriv e (χ i) t y (unit j)) := by
      simp
      ring
    rw [h8, abs_mul, abs_two, abs_mul]
    nlinarith [h2 i t y, h7 t y j, abs_nonneg (χ i t y), le_abs_self K,
      abs_nonneg (pathDeriv e (χ i) t y (unit j))]
  have h3 := hC (fun _ _ => ρ) (fun t y => ‖φ t y‖ + L) (fun i t y => χ i t y ^ 2) continuous_const
    (hφ.continuous.norm.add continuous_const) (fun i => (contDiff_id.pow 2).comp_contMDiff (hχs i))
    (fun t y => ⟨by nlinarith [le_abs_self C, mul_nonneg (abs_nonneg C) (sq_nonneg L)], hχ t y,
      fun i => ⟨hχ1 i t y, hχ2 i t y⟩⟩) (fun i f hf => (h1 i).pathMean_mul_sq_le hu0 hφ.continuous
        hL0 ⟨hf.1, hf.2.1, hf.2.2.trans (closure_mono fun p hp => by simpa using hp)⟩) f hf
  have hfc := hf.isCompactPath
  have h4 : pathMean e (fun t y => ρ * f t y) ^ 2 = ρ ^ 2 * pathMean e f ^ 2 := by
    simp only [pathMean_sq, norm_mul, mul_pow, MeasureTheory.integral_const_mul]
    rw [Real.norm_eq_abs, sq_abs]
  have h5 : pathMean e (fun t y => (‖φ t y‖ + L) * f t y) ≤
      1 * pathMean e (fun t y => ‖φ t y‖ * f t y) + L * pathMean e f := by
    refine (IsCompactPath.norm_le_add he (hfc.of_eq_zero (hφ.continuous.norm.mul hfc.1)
      fun t y h => by rw [h, mul_zero]) hfc zero_le_one hL0 fun t y => ?_).1
    rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
    exact (by ring : _ = _).le
  rw [h4] at h3
  set F := pathMean e f
  set M := pathMean e fun t y => ‖φ t y‖ * f t y
  set D := ∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2 with hD
  have hF : 0 ≤ F := pathMean_nonneg _
  have hM : 0 ≤ M := pathMean_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : pathMean e (fun t y => (‖φ t y‖ + L) * f t y) ^ 2 ≤ 2 * M ^ 2 + 2 * L ^ 2 * F ^ 2 := by
    refine (pow_le_pow_left₀ (pathMean_nonneg _) h5 2).trans ?_
    nlinarith [sq_nonneg (M - L * F)]
  have h7 : ρ ^ 2 * F ^ 2 ≤ |C| * (D + (2 * M ^ 2 + 2 * L ^ 2 * F ^ 2)) :=
    h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right h6 D) (abs_nonneg C)))
  have h8 : 4 * |C| * L ^ 2 ≤ ρ ^ 2 := by
    have h9 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ1 two_ne_zero
    nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) (sq_nonneg L)]
  have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg F)
  have h10 : 0 ≤ |C| * L ^ 2 * (D + M ^ 2) := by positivity
  have h11 : 0 ≤ |C| * D := by positivity
  nlinarith

end SeibergWitten.VortexSurface
