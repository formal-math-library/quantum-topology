/-
The solutions on the planes near a line of zeros are nearly a static solution.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearbyEquation
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.Variation

/-!
# The error of the solutions on the planes

On the product of a line and the plane take at each time `t` the solution along a line of zeros with
the constants `c t` and `m`. If `c` changes slowly and the perturbation across the line is nearly
`m z̄`, then these nearly solve the static equations. For `|c'| ≤ δ |m|` the error is at most a
multiple of `δ fieldSize (c t) m z`.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_sub_le`: the solutions for nearby constants.
* `SeibergWitten.ZeroLine.exists_norm_sliceError_le_add`,
  `SeibergWitten.ZeroLine.exists_norm_sliceError_le`: the error.
-/

open Complex Filter Laplacian Metric Set Topology
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c c' ε : ℝ} {m z : ℂ} {g g' : ℂ → ℝ}

theorem fieldSize_pos (hm : m ≠ 0) (c : ℝ) (z : ℂ) : 0 < fieldSize c m z := by
  have := norm_pos_iff.2 hm
  unfold fieldSize
  positivity

/-- The derivative of the perturbation across the line is bounded by its size. -/
theorem norm_le_fieldSize_mul_sqrt (c : ℝ) (m z : ℂ) :
    ‖m‖ ≤ fieldSize c m 0 * √(fieldSize c m z) := by
  have h0 := norm_nonneg m
  have h1 : ‖m‖ = ‖m‖ ^ (2 / 3 : ℝ) * √(‖m‖ ^ (2 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0, ← Real.rpow_add_of_nonneg h0 (by norm_num)
      (by norm_num)]
    norm_num
  have h2 (w : ℂ) : ‖m‖ ^ (2 / 3 : ℝ) ≤ fieldSize c m w :=
    le_add_of_nonneg_left (by positivity)
  calc ‖m‖ = ‖m‖ ^ (2 / 3 : ℝ) * √(‖m‖ ^ (2 / 3 : ℝ)) := h1
    _ ≤ _ := mul_le_mul (h2 0) (Real.sqrt_le_sqrt (h2 z)) (by positivity)
      ((Real.rpow_nonneg h0 _).trans (h2 0))

/-- The exponentials of nearby numbers. -/
theorem abs_mul_exp_sub_le {a b t : ℝ} (h : |a - b| ≤ 2 * ε) (hε : ε ≤ 1 / 2) (ht : 0 ≤ t) :
    |t * Real.exp a - t * Real.exp b| ≤ 4 * ε * (t * Real.exp b) := by
  have h1 : t * Real.exp a - t * Real.exp b = (Real.exp (a - b) - 1) * (t * Real.exp b) := by
    rw [Real.exp_sub]
    field_simp
  have h2 : 0 ≤ t * Real.exp b := by positivity
  rw [h1, abs_mul, abs_of_nonneg h2]
  exact mul_le_mul_of_nonneg_right
    ((Real.abs_exp_sub_one_le (h.trans (by linarith))).trans (by linarith)) h2

/-- The connections of nearby potentials. -/
private theorem IsPotential.norm_sub_le (hκ : 0 < κ) (h : IsPotential κ c m g)
    (h' : IsPotential κ c' m g') (hε : ε ≤ 1 / 2) (hg : ∀ w, |g' w - g w| ≤ ε) {r B : ℝ}
    (hr : 0 < r)
    (hB : ∀ w ∈ closedBall z r, ‖profileSection g w‖ ^ 2 + ‖betaSection m g w‖ ^ 2 ≤ B) :
    ‖realConnection g' z - realConnection g z‖ ≤
      4 * ε / r + κ * (4 * ε * B + |c' - c|) * r := by
  have h1 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (x := z) (f := fun w => g' w - g w)
    (M := ε) (N := κ * (4 * ε * B + |c' - c|)) hr isOpen_univ (subset_univ _)
    ((contDiff_infty.1 h'.contDiff 2).sub (contDiff_infty.1 h.contDiff 2)).contDiffOn
    (fun w _ => hg w) (fun w hw => ?_)
  · refine (norm_realConnection_sub_le (h'.contDiff.differentiable (by simp) z)
      (h.contDiff.differentiable (by simp) z)).trans ((mul_le_mul_of_nonneg_left h1
        zero_le_two).trans_eq ?_)
    rw [finrank_real_complex]
    ring
  · have h2 : Δ (fun w => g' w - g w) w = Δ g' w - Δ g w :=
      (contDiff_infty.1 h'.contDiff 2).contDiffAt.laplacian_sub
        (contDiff_infty.1 h.contDiff 2).contDiffAt
    have h3 : |2 * g' w - 2 * g w| ≤ 2 * ε := by
      rw [← mul_sub, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hg w) zero_le_two
    have h4 : |-(2 * g' w) - -(2 * g w)| ≤ 2 * ε := by
      rwa [neg_sub_neg, abs_sub_comm]
    have h5 := abs_le.1 (abs_mul_exp_sub_le h3 hε (sq_nonneg ‖w‖))
    have h6 := abs_le.1 (abs_mul_exp_sub_le h4 hε (sq_nonneg ‖m‖))
    have h7 := hB w hw
    rw [(norm_sections_sq m g w).1, (norm_sections_sq m g w).2, ← Real.exp_neg] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 ((abs_nonneg _).trans (hg w))
    have h9 := abs_le.1 (le_refl |c' - c|)
    rw [h2, h'.laplacian_eq, h.laplacian_eq, ← mul_sub, norm_mul, Real.norm_of_nonneg hκ.le,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hκ.le <;> linarith

/-- The potentials for nearby constants. -/
theorem exists_abs_sub_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {G : ℝ → ℂ → ℝ}, m ≠ 0 →
    (∀ c, IsPotential κ c m (G c)) → ∀ c c', 2 * |c' - c| ≤ ‖m‖ ^ (2 / 3 : ℝ) → ∀ z,
      |G c' z - G c z| ≤ C / fieldSize c m 0 * |c' - c| := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_le hκ
  refine ⟨4 * C, by positivity, fun {m G} hm hG c c' hc z => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  set a : ℝ := ‖m‖ ^ (2 / 3 : ℝ) with ha
  have ha2 : ‖m‖ ^ (4 / 3 : ℝ) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  have hF : fieldSize c m 0 = |c| + a := by simp [fieldSize, ha]
  refine (convex_closedBall c (a / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := fun c => G c z) (C := 4 * C / fieldSize c m 0) (fun b _ => ?_) (fun b hb => ?_)
    (mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 ?_)
  · exact ((contDiff_of_isPotential hκ hm hG).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) b
  · have h1 := h hm hG b z
    rw [ha2] at h1
    have h2 : (|c| + a) / 4 ≤ √(a ^ 2 + b ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h3 := abs_sub_abs_le_abs_sub c b
      have h4 := mem_closedBall_iff_norm'.1 hb
      rw [Real.norm_eq_abs] at h4
      have h5 : (|c| + a) / 4 ≤ (|b| + 3 / 2 * a) / 4 := by linarith
      refine (pow_le_pow_left₀ (by positivity) h5 2).trans ?_
      rw [← sq_abs b]
      nlinarith [sq_nonneg (|b| - a)]
    rw [hF, Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (deriv (fun c => G c z) b))]
  · rw [Real.norm_eq_abs]
    linarith

/-- **The solutions for nearby constants.** -/
theorem exists_norm_sub_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {G : ℝ → ℂ → ℝ}, m ≠ 0 →
    (∀ c, IsPotential κ c m (G c)) → ∀ c z, ∀ᶠ c' in 𝓝 c,
      ‖realConnection (G c') z - realConnection (G c) z‖ ≤
          C * (‖z‖ + (√(fieldSize c m z))⁻¹) * |c' - c| ∧
        ‖profileSection (G c') z - profileSection (G c) z‖ ≤
            C * (‖z‖ + (√(fieldSize c m z))⁻¹) * |c' - c| ∧
          ‖betaSection m (G c') z - betaSection m (G c) z‖ ≤
            C * (‖z‖ + (√(fieldSize c m z))⁻¹) * |c' - c| := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_sub_le hκ
  obtain ⟨C₂, hC₂, h₂⟩ : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 →
      IsPotential κ c m g → ∀ z,
        ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2 ≤ C * fieldSize c m z := by
    obtain ⟨C, hC, h⟩ := exists_norm_sections_sq_le hκ
    exact ⟨2 * C, by positivity, fun hm hg z => by linarith [h hm hg z]⟩
  refine ⟨4 * C₁ + 8 * κ * C₁ * C₂ + κ + 2 * C₁ * (1 + C₂), by positivity,
    fun {m G} hm hG c z => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hF0 := fieldSize_pos hm c 0
  have hF := fieldSize_pos hm c z
  have hmF := norm_le_fieldSize_mul_sqrt c m z
  have hFF : fieldSize c m z = fieldSize c m 0 + ‖m‖ * ‖z‖ := by
    rw [fieldSize, fieldSize, norm_zero]
    ring
  set F₀ := fieldSize c m 0
  set F := fieldSize c m z
  have hr : 0 < √F := Real.sqrt_pos.2 hF
  have hr2 : √F * √F = F := Real.mul_self_sqrt hF.le
  set X := ‖z‖ + (√F)⁻¹
  have hX : √F / F₀ ≤ X := by
    rw [div_le_iff₀ hF0]
    refine le_of_mul_le_mul_right ?_ hr
    have h3 : X * F₀ * √F = ‖z‖ * (F₀ * √F) + F₀ := by
      simp only [X]
      field_simp
    rw [hr2, h3]
    linarith [mul_le_mul_of_nonneg_left hmF (norm_nonneg z)]
  have h3 : Tendsto (fun c' => C₁ / F₀ * |c' - c|) (𝓝 c) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h4 : Tendsto (fun c' => 2 * |c' - c|) (𝓝 c) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h3.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    h4.eventually_le_const (show 0 < ‖m‖ ^ (2 / 3 : ℝ) by positivity)] with c' h5 h6
  have h7 := h₁ hm hG c c' h6
  have hε : C₁ / F₀ * |c' - c| * √F ≤ C₁ * X * |c' - c| := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC₁.le)
      (abs_nonneg _))
    ring
  set ε := C₁ / F₀ * |c' - c|
  have hs {a : ℂ} (ha : ‖a‖ ^ 2 ≤ C₂ * F) : 2 * ε * ‖a‖ ≤ 2 * C₁ * (1 + C₂) * X * |c' - c| := by
    have h8 : ‖a‖ ≤ (1 + C₂) * √F := by
      refine le_of_sq_le_sq (ha.trans ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hF.le]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hF.le
    have h9 := mul_le_mul_of_nonneg_left hε (show 0 ≤ 2 * (1 + C₂) by positivity)
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * ε by positivity)
    linarith
  have hle {C D : ℝ} (h : D = 4 * C₁ + 8 * κ * C₁ * C₂ + κ + 2 * C₁ * (1 + C₂) - C) (hD : 0 ≤ D) :
      C * X * |c' - c| ≤
        (4 * C₁ + 8 * κ * C₁ * C₂ + κ + 2 * C₁ * (1 + C₂)) * X * |c' - c| := by
    gcongr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ((hG c).norm_sub_le hκ (hG c') h5 h7 (inv_pos.2 hr) (B := C₂ * (2 * F))
      fun w hw => ?_).trans (le_trans ?_ (hle (C := 4 * C₁ + 8 * κ * C₁ * C₂ + κ) rfl
        (by ring_nf; positivity)))
    · refine (h₂ hm (hG c) w).trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)
      have h8 : ‖w‖ ≤ ‖z‖ + (√F)⁻¹ :=
        (norm_le_norm_add_norm_sub' w z).trans (by gcongr; exact mem_closedBall_iff_norm.1 hw)
      have h9 := mul_le_mul_of_nonneg_left h8 hm0.le
      have h10 : ‖m‖ * (√F)⁻¹ ≤ F₀ := by rwa [← div_eq_mul_inv, div_le_iff₀ hr]
      have h11 : fieldSize c m w = F₀ + ‖m‖ * ‖w‖ := by
        simp only [F₀, fieldSize, norm_zero]
        ring
      have h12 : 0 ≤ ‖m‖ * ‖z‖ := by positivity
      linarith
    · have h8 : κ * |c' - c| * (√F)⁻¹ ≤ κ * |c' - c| * X :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg z)) (by positivity)
      calc 4 * ε / (√F)⁻¹ + κ * (4 * ε * (C₂ * (2 * F)) + |c' - c|) * (√F)⁻¹
          = (4 + 8 * κ * C₂) * (ε * √F) + κ * |c' - c| * (√F)⁻¹ := by
            rw [div_inv_eq_mul]
            nth_rewrite 2 [← hr2]
            field_simp
            ring
        _ ≤ (4 + 8 * κ * C₂) * (C₁ * X * |c' - c|) + κ * |c' - c| * X := by gcongr
        _ = _ := by ring
  · exact (norm_exp_sub_exp_le (h7 z) (by linarith) z).trans
      ((hs ((le_add_of_nonneg_right (sq_nonneg _)).trans (h₂ hm (hG c) z))).trans
        (hle rfl (by ring_nf; positivity)))
  · have h8 : |-G c' z - -G c z| ≤ ε := by
      rw [neg_sub_neg, abs_sub_comm]
      exact h7 z
    exact (norm_exp_sub_exp_le h8 (by linarith) m).trans
      ((hs ((le_add_of_nonneg_left (sq_nonneg _)).trans (h₂ hm (hG c) z))).trans
        (hle rfl (by ring_nf; positivity)))

/-- A function which changes no faster than a multiple of another one. -/
private theorem norm_deriv_le {f : ℝ → ℂ} {c : ℝ → ℝ} {t L : ℝ} (hL : 0 ≤ L)
    (hc : DifferentiableAt ℝ c t) (h : ∀ᶠ s in 𝓝 t, ‖f s - f t‖ ≤ L * |c s - c t|) :
    ‖deriv f t‖ ≤ L * |deriv c t| := by
  by_cases hf : DifferentiableAt ℝ f t
  · refine le_of_tendsto_of_tendsto hf.hasDerivAt.tendsto_slope.norm
      (hc.hasDerivAt.tendsto_slope.norm.const_mul L) ?_
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  · rw [deriv_zero_of_not_differentiableAt hf, norm_zero]
    positivity

/-- **The error of the solutions on the planes.** -/
theorem exists_norm_sliceError_le_add (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ} {w : ℝ × ℂ → ℂ} {p : ℝ × ℂ}, m ≠ 0 → (∀ t, IsPotential κ (c t) m (g t)) →
      DifferentiableAt ℝ c p.1 → ‖sliceError κ m g w p‖ ≤
        C * (|deriv c p.1| * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) +
          ‖w p - m * conj p.2‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_le hκ
  refine ⟨C / √(2 * κ) + √(2 * κ) + 2 * C, by positivity, fun {m c g w p} hm hg hc => ?_⟩
  obtain ⟨t, z⟩ := p
  choose G hG using exists_isPotential hκ hm
  have hgG (t : ℝ) : G (c t) = g t := (hg t).eq hκ hm (hG (c t))
  have h1 := hc.continuousAt.eventually (h hm hG (c t) z)
  simp only [hgG] at h1
  set X := ‖z‖ + (√(fieldSize (c t) m z))⁻¹
  have h2 {f : ℝ → ℂ} (hf : ∀ᶠ s in 𝓝 t, ‖f s - f t‖ ≤ C * X * |c s - c t|) :
      ‖deriv f t‖ ≤ C * (|deriv c t| * X) :=
    (norm_deriv_le (by positivity) hc hf).trans_eq (by ring)
  have h3 := h2 (h1.mono fun s hs => hs.1)
  have h4 := h2 (h1.mono fun s hs => hs.2.1)
  have h5 := h2 (h1.mono fun s hs => hs.2.2)
  have h6 (a b d : ℂ) : ‖(WithLp.toLp 2 (!₂[a, b], !₂[0, d]) :
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := by
    refine le_of_sq_le_sq (le_of_eq_of_le (b := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2) ?_ ?_)
      (by positivity)
    · simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    · linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b), mul_nonneg (norm_nonneg a)
        (norm_nonneg d), mul_nonneg (norm_nonneg b) (norm_nonneg d)]
  refine (h6 _ _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_I, one_mul, one_mul, one_mul]
  have h7 : ‖deriv (fun t => realConnection (g t) z) t / √(2 * κ) +
      √(2 * κ) * (m * conj z - w (t, z))‖ ≤
        C * (|deriv c t| * X) / √(2 * κ) + √(2 * κ) * ‖w (t, z) - m * conj z‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_sub_rev]
  have h8 : 0 ≤ √(2 * κ) * (|deriv c t| * X) := by positivity
  have h9 : 0 ≤ (C / √(2 * κ) + 2 * C) * ‖w (t, z) - m * conj z‖ := by positivity
  rw [mul_div_right_comm] at h7
  linarith

/-- The error where the constant along the line changes slowly. -/
theorem exists_norm_sliceError_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ} {w : ℝ × ℂ → ℂ} {δ : ℝ} {p : ℝ × ℂ}, m ≠ 0 →
      (∀ t, IsPotential κ (c t) m (g t)) → DifferentiableAt ℝ c p.1 → |deriv c p.1| ≤ δ * ‖m‖ →
        ‖w p - m * conj p.2‖ ≤ δ * fieldSize (c p.1) m p.2 →
          ‖sliceError κ m g w p‖ ≤ C * δ * fieldSize (c p.1) m p.2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_sliceError_le_add hκ
  refine ⟨2 * C, by positivity, fun {m c g w δ p} hm hg hc hcδ hw => ?_⟩
  refine (h hm hg hc).trans ?_
  have hF := fieldSize_pos hm (c p.1) p.2
  have hr : 0 < √(fieldSize (c p.1) m p.2) := Real.sqrt_pos.2 hF
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hcδ) (norm_pos_iff.2 hm)
  have h1 : ‖m‖ * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) ≤ fieldSize (c p.1) m p.2 := by
    have h2 := norm_le_fieldSize_mul_sqrt (c p.1) m p.2
    rw [← div_le_iff₀ hr, div_eq_mul_inv] at h2
    rw [mul_add]
    refine (add_le_add le_rfl h2).trans_eq ?_
    simp only [fieldSize, norm_zero]
    ring
  have h2 := mul_le_mul_of_nonneg_right hcδ
    (show 0 ≤ ‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹ by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 hδ
  have h4 := mul_le_mul_of_nonneg_left (add_le_add (h2.trans ((mul_assoc _ _ _).trans_le h3)) hw)
    hC.le
  linarith

end SeibergWitten.ZeroLine
