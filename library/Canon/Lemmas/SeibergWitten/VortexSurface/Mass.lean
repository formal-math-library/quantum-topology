/-
Solutions of the curvature equation have mass.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.PathTrace

/-!
# The mass of solutions of the curvature equation

The curvature of a connection is a sum of derivatives of its one-form. If this form is of size `ρ`
and the connection and a spinor solve the curvature equation of Seiberg and Witten up to terms of
this size, then functions are not concentrated where the spinor is small, by partial integration.

## Main result

* `SeibergWitten.VortexSurface.exists_hasMass`: the mass.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivative of the product of a square and a function. -/
private theorem pathDeriv_mul_mul {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {f g : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun t y => f t y * (f t y * g t y)) t y h =
      2 * (f t y * pathDeriv e f t y h * g t y) + f t y ^ 2 * pathDeriv e g t y h := by
  have h1 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) hf hg h
  have h2 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) (g := fun t y => f t y * g t y) hf (hf.mul hg) h
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  rw [h2, h1]
  ring

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- **Solutions of the curvature equation have mass**, if their connections are of size `ρ`. -/
theorem exists_hasMass (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ k, ∃ B, ∀ t y, ‖pathDeriv e v t y (unit k)‖ ≤ B) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ (K κ ρ : ℝ) (Ω : Set (ℝ × Y)) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ K → 0 < κ → 1 ≤ ρ →
      C * K ≤ κ * ρ → (∀ t y, (t, y) ∈ Ω →
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) (t, y) ∧
        ContinuousAt (fun p : ℝ × Y => φ p.1 p.2) (t, y) ∧ ‖A t y‖ ≤ K * ρ ∧
        ‖pathCurvature he u A t y - φ t y * imQ (direction he u y) * star (φ t y) +
          (2 * κ * ρ ^ 2) • imQ (v t y)‖ ≤ K * ρ) →
      HasMass Ω (κ⁻¹ + 8 * K ^ 2 / κ ^ 2) ρ φ e := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_inner_pathCurvature_sub_le (contMDiff_direction he u hu hu0)
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_pathDeriv_le he
  choose B hB using hvl
  set L : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] := fun k =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (unit k) ∘L imQCLM
  have hL1 (k : Fin 4) (w : Fin 3 → ℝ) : L k w = imQ w * unit k := rfl
  refine ⟨2 * (1 + 2 * C₁ + ∑ k, ‖L k‖ * |B k| + 4 * C₂), by positivity,
    fun K κ ρ Ω A φ hK hκ hρ hKρ hΩ f hf => ?_⟩
  set S := tsupport fun p : ℝ × Y => f p.1 p.2
  have hf' {t : ℝ} {y : Y} (hp : (t, y) ∉ S) : f t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) hp
  have hLv (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => L k (v p.1 p.2) := (L k).contMDiff.comp hv
  have hAL (k : Fin 4) {t : ℝ} {y : Y} (hp : (t, y) ∈ S) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Y => ⟪A p.1 p.2, L k (v p.1 p.2)⟫) (t, y) :=
    (contDiff_inner (𝕜 := ℝ)).contMDiff.contMDiffAt.comp (t, y)
      ((hΩ t y (hf.2.2 hp)).1.prodMk_space (hLv k (t, y)))
  -- the products of the square of the function and the components of the connection
  set g : Fin 4 → ℝ → Y → ℝ := fun k t y => f t y * (f t y * ⟪A t y, L k (v t y)⟫) with hg
  have hgS (k : Fin 4) : tsupport (fun p : ℝ × Y => g k p.1 p.2) ⊆ S :=
    closure_mono fun p hp h => hp (by simp only [hg]; rw [show f p.1 p.2 = 0 from h, zero_mul])
  have hgt (k : Fin 4) : IsTestField S (g k) :=
    ⟨contMDiff_of_tsupport fun p hp => (hf.1 p).mul ((hf.1 p).mul (hAL k (hgS k hp))),
      hf.2.1.mono' ((subset_tsupport _).trans (hgS k)), hgS k⟩
  have h4 (k : Fin 4) {t : ℝ} {y : Y} (hp : (t, y) ∈ S) : pathDeriv e (g k) t y (unit k) =
      2 * (f t y * pathDeriv e f t y (unit k) * ⟪A t y, L k (v t y)⟫) +
        f t y ^ 2 * (⟪pathDeriv e A t y (unit k), L k (v t y)⟫ +
          ⟪A t y, L k (pathDeriv e v t y (unit k))⟫) := by
    have h5 := pathDeriv_bilin (e := e) (innerSL ℝ) ((hΩ t y (hf.2.2 hp)).1.mdifferentiableAt
      (by simp)) (g := fun t y => L k (v t y)) ((hLv k).mdifferentiableAt (by simp)) (unit k)
    have h6 := pathDeriv_comp (e := e) (hv.mdifferentiableAt (x := (t, y)) (by simp))
      (L k).differentiableAt (unit k)
    rw [ContinuousLinearMap.fderiv] at h6
    rw [h6] at h5
    exact (pathDeriv_mul_mul (hf.1.mdifferentiableAt (by simp))
      ((hAL k hp).mdifferentiableAt (by simp)) _).trans (congrArg (2 * (f t y *
        pathDeriv e f t y (unit k) * ⟪A t y, L k (v t y)⟫) + f t y ^ 2 * ·) h5)
  have hL2 (k : Fin 4) (t : ℝ) (y : Y) : ‖L k (v t y)‖ = 1 := by
    rw [hL1, norm_mul, norm_imQ (hv1 t y), norm_unit, one_mul]
  set c := 1 + 2 * C₁ + ∑ k, ‖L k‖ * |B k| with hc
  have h5 (t : ℝ) (y : Y) : 2 * κ * ρ ^ 2 * f t y ^ 2 + ∑ k, pathDeriv e (g k) t y (unit k) ≤
      (‖φ t y‖ * f t y) ^ 2 + c * (K * ρ) * f t y ^ 2 +
        2 * (K * ρ) * ∑ k, |f t y| * |pathDeriv e f t y (unit k)| := by
    by_cases hp : (t, y) ∈ S
    · obtain ⟨a1, -, a2, a3⟩ := hΩ t y (hf.2.2 hp)
      have a4 := h1 A t y (v t y) (a1.mdifferentiableAt (by simp)) (hv1 t y)
      have a5 := (abs_le.1 ((abs_real_inner_le_norm _ (imQ (v t y))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_imQ (hv1 t y)).le |>.trans a3))).2
      have a6 : ⟪φ t y * imQ (direction he u y) * star (φ t y), imQ (v t y)⟫ ≤ ‖φ t y‖ ^ 2 := by
        refine (real_inner_le_norm _ _).trans_eq ?_
        rw [norm_imQ (hv1 t y), mul_one, norm_mul, norm_mul, norm_star,
          norm_imQ (dotProduct_direction_self he u (hu0 y))]
        ring
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_imQ (hv1 t y)] at a5
      have a7 (k : Fin 4) : |⟪A t y, L k (v t y)⟫| ≤ K * ρ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hL2, mul_one]; exact a2)
      have a8 (k : Fin 4) : |⟪A t y, L k (pathDeriv e v t y (unit k))⟫| ≤
          K * ρ * (‖L k‖ * |B k|) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul a2 (((L k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hB k t y).trans (le_abs_self _)) (norm_nonneg _)))
            (norm_nonneg _) (by positivity))
      have a9 (k : Fin 4) : 2 * (f t y * pathDeriv e f t y (unit k) * ⟪A t y, L k (v t y)⟫) +
          f t y ^ 2 * ⟪A t y, L k (pathDeriv e v t y (unit k))⟫ ≤
            2 * (K * ρ) * (|f t y| * |pathDeriv e f t y (unit k)|) +
              K * ρ * f t y ^ 2 * (‖L k‖ * |B k|) := by
        have b1 := le_of_abs_le ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (a7 k) (abs_nonneg (f t y * pathDeriv e f t y (unit k)))))
        have b2 := mul_le_mul_of_nonneg_left (le_of_abs_le (a8 k)) (sq_nonneg (f t y))
        rw [abs_mul] at b1
        linarith
      have a10 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => a9 k
      have a11 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
      have a12 : 2 * κ * ρ ^ 2 ≤ ‖φ t y‖ ^ 2 + (1 + 2 * C₁) * (K * ρ) -
          ∑ k, ⟪pathDeriv e A t y (unit k), L k (v t y)⟫ := by
        have b1 := mul_le_mul_of_nonneg_left (add_le_add a11 a2) hC₁
        have b2 := (abs_le.1 a4).1
        simp only [← hL1] at b2
        linarith
      have a13 := mul_le_mul_of_nonneg_right a12 (sq_nonneg (f t y))
      simp only [h4 _ hp, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at a10 ⊢
      rw [hc]
      linarith
    · have h6 (k : Fin 4) : pathDeriv e (g k) t y (unit k) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => pathDeriv e (g k) p.1 p.2 (unit k))
          fun h => hp (((hgt k).pathDeriv he (unit k)).2.2 h)
      simp [hf' hp, h6]
  -- integrals
  have hfc := hf.isCompactPath
  have hφf : IsCompactPath fun t y => ‖φ t y‖ * f t y := by
    refine hfc.of_eq_zero (continuous_iff_continuousAt.2 fun p => ?_) fun t y h => by
      rw [h, mul_zero]
    by_cases hp : p ∈ S
    · exact (hΩ p.1 p.2 (hf.2.2 hp)).2.1.norm.mul hf.1.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [show f q.1 q.2 = 0 from hq, mul_zero]
  have hDf (k : Fin 4) := (hf.pathDeriv he (unit k)).isCompactPath
  have i1 := (hfc.memLp he 2).integrable_norm_pow two_ne_zero
  have i2 := (hφf.memLp he 2).integrable_norm_pow two_ne_zero
  have i3 (k : Fin 4) := hfc.integrable_norm_mul_norm he (hDf k)
  have i4 (k : Fin 4) := ((hgt k).pathDeriv he (unit k)).integrable he
  have i5 := (i2.fun_add (i1.const_mul (c * (K * ρ)))).fun_add
    ((integrable_finsetSum Finset.univ fun k _ => i3 k).const_mul (2 * (K * ρ)))
  have i6 := integrable_finsetSum Finset.univ fun k _ => i4 k
  have h6 := integral_mono ((i1.const_mul (2 * κ * ρ ^ 2)).fun_add i6) i5 fun p => by
    simpa [mul_pow, sq_abs] using h5 p.1 p.2
  rw [integral_add (i1.const_mul _) i6, integral_const_mul, integral_add
    (i2.fun_add (i1.const_mul _)) ((integrable_finsetSum _ fun k _ => i3 k).const_mul _),
    integral_add i2 (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => i3 k, integral_finsetSum _ fun k _ => i4 k, ← pathMean_sq,
    ← pathMean_sq (e := e) fun t y => ‖φ t y‖ * f t y] at h6
  have h7 (k : Fin 4) : -∫ p : ℝ × Y, pathDeriv e (g k) p.1 p.2 (unit k)
      ∂(volume.prod (frameVolume e)) ≤ C₂ * (K * ρ * pathMean e f ^ 2) := by
    refine (neg_le_abs _).trans ((h2 (g k) k ⟨(hgt k).1, (hgt k).2.1, Set.subset_univ _⟩).trans
      (mul_le_mul_of_nonneg_left ?_ hC₂))
    rw [pathMean_sq, ← integral_const_mul]
    refine integral_mono ((hgt k).integrable he).norm (i1.const_mul _) fun p => ?_
    simp only [Real.norm_eq_abs, sq_abs, hg]
    by_cases hp : p ∈ S
    · have h8 : |⟪A p.1 p.2, L k (v p.1 p.2)⟫| ≤ K * ρ := (abs_real_inner_le_norm _ _).trans
        (by rw [hL2, mul_one]; exact (hΩ p.1 p.2 (hf.2.2 hp)).2.2.1)
      rw [← mul_assoc, abs_mul, ← sq, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    · simp [hf' hp]
  have h8 (k : Fin 4) : 2 * (K * ρ) * ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖pathDeriv e f p.1 p.2 (unit k)‖
      ∂(volume.prod (frameVolume e)) ≤ κ * ρ ^ 2 / 8 * pathMean e f ^ 2 +
        8 * K ^ 2 / κ * pathMean e (fun t y => pathDeriv e f t y (unit k)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hfc.integral_norm_mul_norm_le he (hDf k))
      (by positivity)).trans ?_
    have h9 := sq_nonneg (κ * ρ * pathMean e f -
      8 * K * pathMean e fun t y => pathDeriv e f t y (unit k))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by norm_num) hκ.ne',
      le_div_iff₀ (by positivity)]
    linarith
  have h9 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k
  have h10 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h8 k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h9 h10
  have h11 := mul_le_mul_of_nonneg_right hKρ (by positivity : 0 ≤ ρ * pathMean e f ^ 2)
  set D := ∑ k, pathMean e (fun t y => pathDeriv e f t y (unit k)) ^ 2
  set M := pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2
  have h12 : κ * (ρ ^ 2 * pathMean e f ^ 2) ≤ M + 8 * K ^ 2 / κ * D := by
    push_cast at h9 h10
    linarith
  have h13 := mul_le_mul_of_nonneg_left h12 (inv_nonneg.2 hκ.le)
  rw [inv_mul_cancel_left₀ hκ.ne'] at h13
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine h13.trans ?_
  have h14 : κ⁻¹ * (M + 8 * K ^ 2 / κ * D) = κ⁻¹ * M + 8 * K ^ 2 / κ ^ 2 * D := by
    field_simp
  have h15 : 0 ≤ κ⁻¹ * D := by positivity
  have h16 : 0 ≤ 8 * K ^ 2 / κ ^ 2 * M := by positivity
  rw [h14]
  linarith

end SeibergWitten.VortexSurface
