/-
The energy on small balls of solutions of scalar equations with mass on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# The energy on small balls

On the product of the line with a closed framed three-manifold let `x` solve the equation with the
potential `|φ|²` up to a small error, where the spinor `φ` has mass. Then the square integral of `x`
and its gradient over a ball is bounded by the error, up to a negative power of the radius of the
ball on the scale of the mass. The mass may depend on the point.

The gradient is given as a one-form `p`, up to an error, so that the equation may contain a
divergence.

## Main definition

* `SeibergWitten.VortexSurface.HasScaleMass`: the mass of a spinor is a function.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_inner_pathGradient_le`: integration by parts.
* `SeibergWitten.VortexSurface.exists_integral_le_of_hasScaleMass`: the bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A power of a cut-off is small where its derivative is not small in comparison. -/
private theorem exists_mul_sq_le (C₁ : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ A, 0 ≤ A ∧ ∀ ψ R ρ X G N : ℝ,
    0 ≤ ψ → 1 ≤ R → 0 ≤ X → 0 ≤ ρ → 0 ≤ G → G ≤ 4 * ψ ^ 3 * (C₁ * ρ / R) → ρ * X ≤ N →
      (X * G) ^ 2 ≤ κ * (ρ * ψ ^ 4 * X) ^ 2 + A * (N ^ 2 / R ^ 8) := by
  set L := 16 * C₁ ^ 2 + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L / (κ / L) ^ 3, by positivity, fun ψ R ρ X G N hψ hR hX hρ hG0 hG hN => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : (X * G) ^ 2 ≤ L * (ρ * X) ^ 2 * (ψ ^ 6 / R ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hG hX) 2).trans ?_
    have h2 : (X * (4 * ψ ^ 3 * (C₁ * ρ / R))) ^ 2 =
        16 * C₁ ^ 2 * (ρ * X) ^ 2 * (ψ ^ 6 / R ^ 2) := by
      field_simp
      ring
    rw [h2]
    gcongr
    linarith
  have h3 : ψ ^ 6 / R ^ 2 ≤ κ / L * ψ ^ 8 + 1 / (κ / L) ^ 3 / R ^ 8 := by
    have hκL : 0 < κ / L := by positivity
    set m := κ / L
    rcases le_or_gt (1 / R ^ 2) (m * ψ ^ 2) with h | h
    · have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ψ ^ 6)
      have h5 : 0 ≤ 1 / m ^ 3 / R ^ 8 := by positivity
      calc _ = ψ ^ 6 * (1 / R ^ 2) := by ring
        _ ≤ ψ ^ 6 * (m * ψ ^ 2) := h4
        _ ≤ _ := by linarith
    · have h4 : ψ ^ 2 ≤ 1 / R ^ 2 / m := by
        rw [le_div_iff₀ hκL]
        linarith
      have h5 : 0 ≤ m * ψ ^ 8 := by positivity
      calc _ = (ψ ^ 2) ^ 3 / R ^ 2 := by ring
        _ ≤ (1 / R ^ 2 / m) ^ 3 / R ^ 2 := by gcongr
        _ = 1 / m ^ 3 / R ^ 8 := by
          field_simp
        _ ≤ _ := by linarith
  have h6 : 0 ≤ L * (ρ * X) ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h3 h6
  have h8 : L * (ρ * X) ^ 2 * (1 / (κ / L) ^ 3 / R ^ 8) ≤ L / (κ / L) ^ 3 * (N ^ 2 / R ^ 8) := by
    have h9 : (ρ * X) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
    calc _ = L / (κ / L) ^ 3 * ((ρ * X) ^ 2 / R ^ 8) := by ring
      _ ≤ _ := by gcongr
  have h9 : L * (ρ * X) ^ 2 * (κ / L * ψ ^ 8) = κ * (ρ * ψ ^ 4 * X) ^ 2 := by
    field_simp
  linarith

private theorem cross_terms_le {δ c w P X G β ρ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hρ : 4 * (2 * c ^ 2 + c) ≤ δ * ρ ^ 2) :
    w ^ 2 * (β * P) + 2 * (w * X * (G * P)) + w ^ 2 * X * (ρ * β + c * (P + X)) ≤
      1 / 2 * (w * P) ^ 2 + δ / 2 * (ρ * w * X) ^ 2 + 8 * (X * G) ^ 2 + (2 + 1 / δ) * β ^ 2 := by
  have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw hw1
  have h1 : w ^ 2 * (β * P) ≤ (w * P) ^ 2 / 8 + 2 * β ^ 2 := by
    nlinarith [sq_nonneg (w * P - 4 * (w * β)), mul_le_mul_of_nonneg_right hw2 (sq_nonneg β)]
  have h2 : 2 * (w * X * (G * P)) ≤ (w * P) ^ 2 / 8 + 8 * (X * G) ^ 2 := by
    nlinarith [sq_nonneg (w * P - 8 * (X * G))]
  have h3 : w ^ 2 * X * (ρ * β) ≤ δ / 4 * (ρ * w * X) ^ 2 + 1 / δ * β ^ 2 := by
    have h4 : 1 / δ * (w * β) ^ 2 ≤ 1 / δ * β ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hw2 (sq_nonneg β)]
    have h5 : δ / 4 * (ρ * w * X) ^ 2 + 1 / δ * (w * β) ^ 2 - w ^ 2 * X * (ρ * β) =
        1 / δ * (δ / 2 * (ρ * w * X) - w * β) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ 1 / δ * (δ / 2 * (ρ * w * X) - w * β) ^ 2 := by positivity
    linarith
  have h4 : w ^ 2 * X * (c * P) ≤ (w * P) ^ 2 / 8 + 2 * c ^ 2 * (w * X) ^ 2 := by
    nlinarith [sq_nonneg (w * P - 4 * (c * (w * X)))]
  have h5 := mul_le_mul_of_nonneg_right hρ (sq_nonneg (w * X))
  nlinarith [sq_nonneg (w * P)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The length of the gradient. -/
theorem norm_pathGradient_sq (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :
    ‖pathGradient e f t y‖ ^ 2 = ∑ k, pathDeriv e f t y (unit k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [pathGradient, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sq]

/-- The derivatives along the frame are at most the length of the gradient. -/
theorem abs_pathDeriv_le_norm_pathGradient (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) (k : Fin 4) :
    |pathDeriv e f t y (unit k)| ≤ ‖pathGradient e f t y‖ :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun k => pathDeriv e f t y (unit k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (norm_pathGradient_sq f t y).symm)
      (norm_nonneg _)

/-- The gradient of a power. -/
theorem pathGradient_pow {f : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (n : ℕ) : pathGradient e (fun t y => f t y ^ n) t y =
      (n * f t y ^ (n - 1)) • pathGradient e f t y :=
  pathGradient_eq_smul fun w => by
    refine (pathDeriv_comp (e := e) hf (differentiableAt_pow n) w).trans ?_
    rw [fderiv_eq_smul_deriv]
    simp [mul_comm]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The gradient and the divergence** are adjoint up to terms of lower order. -/
theorem exists_abs_integral_inner_pathGradient_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → Y → ℝ) (p : ℝ → Y → ℍ[ℝ]), IsTestField Set.univ f →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      |∫ z : ℝ × Y, (⟪star (pathGradient e f z.1 z.2), p z.1 z.2⟫ + f z.1 z.2 *
        (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re) ∂(volume.prod (frameVolume e))| ≤
          C * ∫ z : ℝ × Y, |f z.1 z.2| * ‖p z.1 z.2‖ ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_pathDeriv_le he
  refine ⟨4 * C, by positivity, fun f p hf hp => ?_⟩
  -- the components of the one-form
  let c (k : Fin 4) : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (star (unit k))
  have hc (k : Fin 4) (q : ℍ[ℝ]) : c k q = (unit k * q).re := by
    simp only [c, innerSL_apply_apply, Quaternion.inner_def]
    simp
  have hcn (k : Fin 4) (q : ℍ[ℝ]) : |c k q| ≤ ‖q‖ := by
    refine (abs_real_inner_le_norm (star (unit k)) q).trans_eq ?_
    rw [norm_star, norm_unit, one_mul]
  have hcp (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Y => c k (p z.1 z.2) := (c k).contMDiff.comp hp
  have h2 (k : Fin 4) : IsTestField Set.univ fun t y => f t y * c k (p t y) :=
    hf.bilin (.mul ℝ ℝ) (hcp k)
  have h3 (k : Fin 4) (t : ℝ) (y : Y) : pathDeriv e (fun t y => f t y * c k (p t y)) t y (unit k) =
      pathDeriv e f t y (unit k) * c k (p t y) + f t y * c k (pathDeriv e p t y (unit k)) := by
    have h4 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) (f := f) (g := fun t y => c k (p t y))
      (hf.1.mdifferentiableAt (x := (t, y)) (by simp)) ((hcp k).mdifferentiableAt (by simp))
      (unit k)
    have h5 := pathDeriv_comp (e := e) (hp.mdifferentiableAt (x := (t, y)) (by simp))
      (c k).differentiableAt (unit k)
    rw [ContinuousLinearMap.fderiv] at h5
    simpa only [ContinuousLinearMap.mul_apply', h5] using h4
  have h4 (z : ℝ × Y) : ⟪star (pathGradient e f z.1 z.2), p z.1 z.2⟫ + f z.1 z.2 *
      (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re =
        ∑ k, pathDeriv e (fun t y => f t y * c k (p t y)) z.1 z.2 (unit k) := by
    have h5 : (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re =
        ∑ k, c k (pathDeriv e p z.1 z.2 (unit k)) := by
      simp only [hc, Fin.sum_univ_four, Quaternion.re_add]
    simp only [h3, Finset.sum_add_distrib, pathGradient, star_sum, Quaternion.star_smul, sum_inner,
      real_inner_smul_left, h5, Finset.mul_sum]
    rfl
  have i1 (k : Fin 4) := ((h2 k).pathDeriv he (unit k)).integrable he
  simp only [h4]
  rw [integral_finsetSum _ fun k _ => i1 k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (h1 _ k (h2 k)).trans
    (mul_le_mul_of_nonneg_left ?_ hC)).trans_eq (b := ∑ _k : Fin 4, C *
      ∫ z : ℝ × Y, |f z.1 z.2| * ‖p z.1 z.2‖ ∂(volume.prod (frameVolume e))) (by simp; ring))
  refine integral_mono ((h2 k).integrable he).abs (hf.integrable_norm_mul_norm he hp.continuous)
    fun z => ?_
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (hcn k _) (abs_nonneg _)

/-- Functions are not concentrated where the spinor `φ` is smaller than the function `Λ`. -/
def HasScaleMass (K : ℝ) (Λ : ℝ → Y → ℝ) (φ : ℝ → Y → ℍ[ℝ])
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) : Prop :=
  ∀ f : ℝ → Y → ℝ, IsTestField Set.univ f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
    K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
      pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2)

/-- **The energy on small balls** of solutions of an equation with mass. -/
theorem exists_integral_le_of_hasScaleMass
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c C₁ : ℝ) :
    ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (β R N : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (Λ x ψ : ℝ → Y → ℝ), 1 ≤ R →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => φ z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      Continuous (fun z : ℝ × Y => Λ z.1 z.2) → HasScaleMass K Λ φ e → IsTestField Set.univ ψ →
      (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1) → (∀ t y, ψ t y ≠ 0 → Λ₀ ≤ Λ t y ∧
        ‖pathGradient e ψ t y‖ ≤ C₁ * Λ t y / R ∧ Λ t y * |x t y| ≤ N ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ β ∧
        |(∑ k, unit k * pathDeriv e p t y (unit k)).re - ‖φ t y‖ ^ 2 * x t y| ≤
          Λ t y * β + c * (‖p t y‖ + |x t y|)) →
      ∫ z : ℝ × Y, ψ z.1 z.2 ^ 8 * (‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2)
        ∂(volume.prod (frameVolume e)) ≤ C * (β ^ 2 + N ^ 2 / R ^ 8) *
          (volume.prod (frameVolume e)).real {z | ψ z.1 z.2 ≠ 0} := by
  obtain ⟨C₂, hC₂, hI⟩ := exists_abs_integral_inner_pathGradient_le he
  set K' := |K| + 1 with hK'
  have hK0 : 0 < K' := by positivity
  set δ := 1 / (16 * K') with hδ
  set κ := 1 / (264 * K') with hκ
  have hδ0 : 0 < δ := by positivity
  have hκ0 : 0 < κ := by positivity
  obtain ⟨A, hA, hT⟩ := exists_mul_sq_le C₁ hκ0
  set c' := |c| + C₂ with hc'
  have hc0 : 0 ≤ c' := by positivity
  refine ⟨4 * K' * (8 * (2 + 1 / δ + 8 * A) + (4 + 2 * A)) + 2 * (2 + 1 / δ + 8 * A),
    1 + 4 * (2 * c' ^ 2 + c') / δ, by positivity,
    fun β R N φ p Λ x ψ hR hφ hp hx hΛ hm hψ hψ1 hpx => ?_⟩
  have := isFiniteMeasure_frameVolume he
  set μ := (volume : Measure ℝ).prod (frameVolume e)
  have h0 : 0 ≤ 4 * (2 * c' ^ 2 + c') / δ := by positivity
  have hρ2 {ρ : ℝ} (hρ : 1 + 4 * (2 * c' ^ 2 + c') / δ ≤ ρ) :
      4 * (2 * c' ^ 2 + c') ≤ δ * ρ ^ 2 := by
    have h1 : 4 * (2 * c' ^ 2 + c') / δ ≤ ρ ^ 2 := by nlinarith
    rw [div_le_iff₀ hδ0] at h1
    linarith
  -- the functions in the estimates
  set S := β ^ 2 + N ^ 2 / R ^ 8
  let q : Fin 4 → ℝ × Y → ℝ := ![fun z => (ψ z.1 z.2 ^ 4 * ‖p z.1 z.2‖) ^ 2,
    fun z => (‖φ z.1 z.2‖ * (ψ z.1 z.2 ^ 4 * x z.1 z.2)) ^ 2,
    fun z => (Λ z.1 z.2 * (ψ z.1 z.2 ^ 4 * x z.1 z.2)) ^ 2,
    {z | ψ z.1 z.2 ≠ 0}.indicator fun _ => 1]
  have hi {g : ℝ × Y → ℝ} (hg : Continuous g) (h0 : ∀ z, ψ z.1 z.2 = 0 → g z = 0) :
      Integrable g μ :=
    hg.integrable_of_hasCompactSupport (hψ.2.1.mono fun z hz h => hz (h0 z h))
  have hψc := hψ.1.continuous
  have hφc := hφ.continuous
  have hpc := hp.continuous
  have hxc := hx.continuous
  have hq (i : Fin 4) : Integrable (q i) μ := by
    fin_cases i
    · exact hi (((hψc.pow 4).mul hpc.norm).pow 2) fun z h => by simp [q, h]
    · exact hi ((hφc.norm.mul ((hψc.pow 4).mul hxc)).pow 2) fun z h => by simp [q, h]
    · exact hi ((hΛ.mul ((hψc.pow 4).mul hxc)).pow 2) fun z h => by simp [q, h]
    · refine (integrable_indicator_iff (isOpen_ne_fun hψc continuous_const).measurableSet).2
        (integrableOn_const ((measure_mono (subset_tsupport _)).trans_lt
          hψ.2.1.isCompact.measure_lt_top).ne)
  have hint (a : Fin 4 → ℝ) : ∫ z, ∑ i, a i * q i z ∂μ = ∑ i, a i * ∫ z, q i z ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hq i).const_mul _]
    simp only [integral_const_mul]
  have hf : IsTestField Set.univ fun t y => ψ t y ^ 8 * x t y :=
    ⟨(hψ.1.pow 8).mul hx, hψ.2.1.mono fun z hz h => hz (by simp [show ψ z.1 z.2 = 0 from h]),
      Set.subset_univ _⟩
  have hg : IsTestField Set.univ fun t y => ψ t y ^ 4 * x t y :=
    ⟨(hψ.1.pow 4).mul hx, hψ.2.1.mono fun z hz h => hz (by simp [show ψ z.1 z.2 = 0 from h]),
      Set.subset_univ _⟩
  have hd (n : ℕ) (t : ℝ) (y : Y) : pathGradient e (fun t y => ψ t y ^ n * x t y) t y =
      ψ t y ^ n • pathGradient e x t y + x t y • (n * ψ t y ^ (n - 1)) • pathGradient e ψ t y := by
    rw [pathGradient_mul ((hψ.1.pow n).mdifferentiableAt (x := (t, y)) (by simp))
      (hx.mdifferentiableAt (by simp)), pathGradient_pow (hψ.1.mdifferentiableAt (by simp))]
  have hT' (z : ℝ × Y) (hz : ψ z.1 z.2 ≠ 0) :
      (|x z.1 z.2| * (4 * ψ z.1 z.2 ^ 3 * ‖pathGradient e ψ z.1 z.2‖)) ^ 2 ≤
        κ * (Λ z.1 z.2 * ψ z.1 z.2 ^ 4 * |x z.1 z.2|) ^ 2 + A * S := by
    obtain ⟨a1, a2⟩ := hψ1 z.1 z.2
    obtain ⟨a3, a4, a5, -⟩ := hpx z.1 z.2 hz
    refine (hT (ψ z.1 z.2) R (Λ z.1 z.2) |x z.1 z.2| _ N a1 hR (abs_nonneg _) (by linarith)
      (by positivity) (by gcongr) a5).trans ?_
    have : 0 ≤ A * β ^ 2 := by positivity
    simp only [S]
    linarith
  -- the equation
  have h1 (z : ℝ × Y) : ∑ i, (![1 / 2, 1, -(δ / 2 + 8 * κ), -((2 + 1 / δ + 8 * A) * S)] :
      Fin 4 → ℝ) i * q i z ≤
        (⟪star (pathGradient e (fun t y => ψ t y ^ 8 * x t y) z.1 z.2), p z.1 z.2⟫ +
          ψ z.1 z.2 ^ 8 * x z.1 z.2 * (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re) -
            C₂ * (|ψ z.1 z.2 ^ 8 * x z.1 z.2| * ‖p z.1 z.2‖) := by
    obtain ⟨a1, a2⟩ := hψ1 z.1 z.2
    rw [hd]
    by_cases hz : ψ z.1 z.2 = 0
    · simp [q, hz, Fin.sum_univ_four]
    obtain ⟨b0, -, -, b1, b2⟩ := hpx z.1 z.2 hz
    generalize (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re = r at *
    have c1 := hT' z hz
    have hq3 : q 3 z = 1 :=
      Set.indicator_of_mem (s := {z : ℝ × Y | ψ z.1 z.2 ≠ 0}) hz fun _ => (1 : ℝ)
    have hS : β ^ 2 ≤ S := le_add_of_nonneg_right (by positivity)
    simp only [star_add, Quaternion.star_smul, inner_add_left, real_inner_smul_left,
      Fin.sum_univ_four, hq3]
    simp only [q, Matrix.cons_val]
    generalize p z.1 z.2 = p₀ at *
    generalize Λ z.1 z.2 = ρ at *
    generalize x z.1 z.2 = x₀ at *
    generalize ψ z.1 z.2 = s at *
    generalize pathGradient e x z.1 z.2 = g at *
    generalize pathGradient e ψ z.1 z.2 = g' at *
    generalize ‖φ z.1 z.2‖ = f at *
    have e1 : ‖p₀‖ ^ 2 - β * ‖p₀‖ ≤ ⟪star g, p₀⟫ := by
      have h2 := (abs_real_inner_le_norm (p₀ - star g) p₀).trans
        (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at h2
      linarith [(abs_le.1 h2).2]
    have e2 : -(2 * (s ^ 4 * |x₀| * (4 * s ^ 3 * ‖g'‖ * ‖p₀‖))) ≤
        x₀ * (8 * s ^ 7 * ⟪star g', p₀⟫) := by
      refine (abs_le.1 ?_).1
      have h2 := abs_real_inner_le_norm (star g') p₀
      rw [norm_star] at h2
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * s ^ 7)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
        (abs_nonneg _)).trans_eq (by ring)
    have e3 : f ^ 2 * x₀ ^ 2 - |x₀| * (ρ * β + |c| * (‖p₀‖ + |x₀|)) ≤ x₀ * r := by
      have h2 := (abs_mul x₀ (r - f ^ 2 * x₀)).trans_le (mul_le_mul_of_nonneg_left
        (b2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)) _))
          (abs_nonneg x₀))
      linarith [(abs_le.1 h2).1]
    have e4 := cross_terms_le (X := |x₀|) (P := ‖p₀‖) (G := 4 * s ^ 3 * ‖g'‖) (β := β) hδ0
      (pow_nonneg a1 4) (pow_le_one₀ a1 a2) (hρ2 b0)
    have e5 := mul_le_mul_of_nonneg_left e1 (pow_nonneg a1 8)
    have e6 := mul_le_mul_of_nonneg_left e3 (pow_nonneg a1 8)
    have e7 := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 + 1 / δ)
    have e8 : 0 ≤ s ^ 8 * |x₀| * (C₂ * |x₀|) := by positivity
    have e9 : (ρ * s ^ 4 * |x₀|) ^ 2 = (ρ * (s ^ 4 * x₀)) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [e9] at c1 e4
    rw [abs_mul, abs_of_nonneg (pow_nonneg a1 8)]
    push_cast
    simp only [hc'] at e4
    linarith
  have iL : Integrable (fun z : ℝ × Y =>
      ⟪star (pathGradient e (fun t y => ψ t y ^ 8 * x t y) z.1 z.2), p z.1 z.2⟫ +
        ψ z.1 z.2 ^ 8 * x z.1 z.2 * (∑ k, unit k * pathDeriv e p z.1 z.2 (unit k)).re) μ := by
    refine hi (((contMDiff_pathGradient he hf.1).continuous.star.inner hpc).add
      (hf.1.continuous.mul (Quaternion.continuous_re.comp (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (contMDiff_pathDeriv he hp (unit k)).continuous)))) fun z h => ?_
    rw [hd]
    simp [h]
  have iP : Integrable (fun z : ℝ × Y => |ψ z.1 z.2 ^ 8 * x z.1 z.2| * ‖p z.1 z.2‖) μ :=
    hf.integrable_norm_mul_norm he hpc
  have h2 := integral_mono (integrable_finsetSum _ fun i _ => (hq i).const_mul _)
    (iL.sub (iP.const_mul C₂)) h1
  rw [hint] at h2
  have h3 := integral_sub iL (iP.const_mul C₂)
  rw [integral_const_mul] at h3
  replace h2 := (h2.trans_eq h3).trans (sub_nonpos.2 ((le_abs_self _).trans (hI _ p hf hp)))
  -- the mass
  have h4 (z : ℝ × Y) : ∑ k, ‖pathDeriv e (fun t y => ψ t y ^ 4 * x t y) z.1 z.2 (unit k)‖ ^ 2 ≤
      ∑ i, (![4, 0, 2 * κ, (4 + 2 * A) * S] : Fin 4 → ℝ) i * q i z := by
    obtain ⟨a1, a2⟩ := hψ1 z.1 z.2
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← norm_pathGradient_sq, hd]
    by_cases hz : ψ z.1 z.2 = 0
    · simp [q, hz, Fin.sum_univ_four]
    obtain ⟨b0, -, -, b1, b2⟩ := hpx z.1 z.2 hz
    have c1 := hT' z hz
    have hq3 : q 3 z = 1 :=
      Set.indicator_of_mem (s := {z : ℝ × Y | ψ z.1 z.2 ≠ 0}) hz fun _ => (1 : ℝ)
    have hS : β ^ 2 ≤ S := le_add_of_nonneg_right (by positivity)
    simp only [Fin.sum_univ_four, hq3]
    simp only [q, Matrix.cons_val]
    generalize p z.1 z.2 = p₀ at *
    generalize Λ z.1 z.2 = ρ at *
    generalize x z.1 z.2 = x₀ at *
    generalize ψ z.1 z.2 = s at *
    generalize pathGradient e x z.1 z.2 = g at *
    generalize pathGradient e ψ z.1 z.2 = g' at *
    have e1 : ‖g‖ ≤ ‖p₀‖ + β := by
      have h5 := norm_sub_le p₀ (p₀ - star g)
      rw [sub_sub_cancel, norm_star] at h5
      linarith
    have e2 : ‖s ^ 4 • g + x₀ • (↑4 * s ^ 3) • g'‖ ≤
        s ^ 4 * (‖p₀‖ + β) + |x₀| * (4 * s ^ 3 * ‖g'‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg a1 4),
        Real.norm_of_nonneg (by positivity : 0 ≤ 4 * s ^ 3), Real.norm_eq_abs]
      gcongr
    have e3 : (s ^ 4 * β) ^ 2 ≤ β ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg β) (pow_le_one₀ (pow_nonneg a1 4) (pow_le_one₀ a1 a2))
    have e9 : (ρ * s ^ 4 * |x₀|) ^ 2 = (ρ * (s ^ 4 * x₀)) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [e9] at c1
    refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans ?_
    linarith [sq_nonneg (s ^ 4 * (‖p₀‖ + β) - |x₀| * (4 * s ^ 3 * ‖g'‖)),
      sq_nonneg (s ^ 4 * ‖p₀‖ - s ^ 4 * β)]
  have h5 := hm _ hg
  have h6 : pathMean e (fun t y => Λ t y * (ψ t y ^ 4 * x t y)) ^ 2 = ∫ z, q 2 z ∂μ := by
    rw [pathMean_sq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [q, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  have h7 : pathMean e (fun t y => ‖φ t y‖ * (ψ t y ^ 4 * x t y)) ^ 2 = ∫ z, q 1 z ∂μ := by
    rw [pathMean_sq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [q, Matrix.cons_val, Real.norm_eq_abs, sq_abs, Matrix.cons_val_one]
  have h8 : ∑ k, pathMean e (fun t y => pathDeriv e (fun t y => ψ t y ^ 4 * x t y) t y (unit k)) ^ 2
      ≤ ∑ i, (![4, 0, 2 * κ, (4 + 2 * A) * S] : Fin 4 → ℝ) i * ∫ z, q i z ∂μ := by
    have i1 (k : Fin 4) := (hg.pathDeriv he (unit k)).integrable_norm_sq he
    rw [← hint]
    simp only [pathMean_sq]
    rw [← integral_finsetSum _ fun k _ => i1 k]
    exact integral_mono (integrable_finsetSum _ fun k _ => i1 k)
      (integrable_finsetSum _ fun i _ => (hq i).const_mul _) h4
  rw [h6, h7] at h5
  have hI0 (i : Fin 4) : 0 ≤ ∫ z, q i z ∂μ := by
    refine integral_nonneg fun z => ?_
    fin_cases i
    · exact sq_nonneg _
    · exact sq_nonneg _
    · exact sq_nonneg _
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have h9 := h5.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith :
    |K| ≤ K')) (add_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (hI0 1)))
  replace h9 := h9.trans (mul_le_mul_of_nonneg_left (add_le_add_left h8 _) hK0.le)
  simp only [Fin.sum_univ_four, Matrix.cons_val] at h2 h9
  have h10 : ∫ z : ℝ × Y, ψ z.1 z.2 ^ 8 * (‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2) ∂μ =
      (∫ z, q 0 z ∂μ) + ∫ z, q 2 z ∂μ := by
    rw [← integral_add (hq 0) (hq 2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [q, Matrix.cons_val, Matrix.cons_val_zero]
    ring
  have h11 : ∫ z, q 3 z ∂μ = μ.real {z | ψ z.1 z.2 ≠ 0} :=
    integral_indicator_one (isOpen_ne_fun hψc continuous_const).measurableSet
  have hS : 0 ≤ S := by positivity
  have k1 : K' * δ = 1 / 16 := by
    rw [hδ]
    field_simp
  have k2 : K' * κ = 1 / 264 := by
    rw [hκ]
    field_simp
  have k3 : δ + 16 * κ ≤ 1 := by
    have : 1 ≤ K' := by simp [hK']
    nlinarith
  rw [h10, ← h11]
  have j0 := hI0 0
  have j1 := hI0 1
  have j2 := hI0 2
  have j3 := mul_nonneg hS (hI0 3)
  generalize ∫ z, q 0 z ∂μ = I₀ at *
  generalize ∫ z, q 1 z ∂μ = I₁ at *
  generalize ∫ z, q 2 z ∂μ = I₂ at *
  generalize ∫ z, q 3 z ∂μ = I₃ at *
  have h12 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * K')
  have h13 : K' * (δ * I₂) = 1 / 16 * I₂ := by rw [← mul_assoc, k1]
  have h14 : K' * (κ * I₂) = 1 / 264 * I₂ := by rw [← mul_assoc, k2]
  have h15 := mul_le_mul_of_nonneg_right k3 j2
  have h16 : 0 ≤ K' * I₁ := by positivity
  linarith

end SeibergWitten.VortexSurface
