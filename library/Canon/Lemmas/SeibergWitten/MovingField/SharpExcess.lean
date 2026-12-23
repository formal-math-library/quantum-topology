/-
The sharp bound of the excess of the curvature.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MeanValue
import Canon.Lemmas.SeibergWitten.MovingField.FlatMean
import Canon.Lemmas.SeibergWitten.MovingField.InteriorMaximum

/-!
# The sharp bound of the excess

The curvature of a solution for a large field of the strength `κ` exceeds its expected value by at
most a multiple of `√κ`.  This is a statement about functions on `ℂ × ℂ`: the excess is nearly
subharmonic, and it is bounded by a multiple of the defect of the spinor, which is small in mean.

## Main results

* `SeibergWitten.MovingField.le_defect_of_le_flatLaplacian`
* `SeibergWitten.MovingField.exists_le_sqrt_of_le_flatLaplacian`
-/

open MeasureTheory Metric
open SeibergWitten.LargeField (smoothPositivePart sqrt_one_add_sq_pos abs_lt_sqrt_one_add_sq
  smoothPositivePart_pos two_mul_le_smoothPositivePart smoothPositivePart_le)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

theorem contDiff_smoothPositivePart : ContDiff ℝ ∞ smoothPositivePart :=
  (((contDiff_const.add (contDiff_fun_id.pow 2)).sqrt fun x => by positivity)).add contDiff_fun_id

/-- The Laplacian of the smooth positive part. -/
theorem le_flatLaplacian_smoothPositivePart {f : ℂ × ℂ → ℝ} {p : ℂ × ℂ} (hf : ContDiffAt ℝ 2 f p) :
    (1 + f p / √(1 + f p ^ 2)) * flatLaplacian f p ≤
      flatLaplacian (fun q => smoothPositivePart (f q)) p := by
  have h0 (x : ℝ) : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
    refine ((((hasDerivAt_id x).pow 2).const_add 1).sqrt (show (1 : ℝ) + x ^ 2 ≠ 0 by
      positivity)).congr_deriv ?_
    simp
    ring
  have h1 (x : ℝ) : HasDerivAt smoothPositivePart (1 + x / √(1 + x ^ 2)) x :=
    ((h0 x).add (hasDerivAt_id x)).congr_deriv (add_comm _ _)
  have h2 (x : ℝ) : HasDerivAt (fun x => 1 + x / √(1 + x ^ 2)) (√(1 + x ^ 2) ^ 3)⁻¹ x := by
    have h3 := sqrt_one_add_sq_pos x
    refine (((hasDerivAt_id x).div (h0 x) h3.ne').const_add 1).congr_deriv ?_
    have h4 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id]
    field_simp
    rw [h4]
    ring
  rw [flatLaplacian_comp (contDiff_smoothPositivePart.contDiffAt.of_le
    (WithTop.coe_le_coe.2 le_top)) hf,
    (funext fun x => (h1 x).deriv : deriv smoothPositivePart = _), (h2 _).deriv]
  exact le_add_of_nonneg_right (by positivity)

variable {U : Set (ℂ × ℂ)} {E h q : ℂ × ℂ → ℝ} {x : ℂ × ℂ} {D κ ρ E₀ : ℝ}

/-- **The excess is bounded by the defect**. -/
theorem le_defect_of_le_flatLaplacian (hD : 1 ≤ D) (hκ : 0 < κ) (hU : IsOpen U)
    (hE : ContDiffOn ℝ ∞ E U) (hh : ContDiffOn ℝ ∞ h U) (hρ : 0 < ρ) (hx : closedBall x ρ ⊆ U)
    (hE₀ : 0 ≤ E₀) (hle : ∀ y ∈ closedBall x ρ, E y ≤ 4 * E₀)
    (H : ∀ y ∈ closedBall x ρ, 0 ≤ q y ∧ 1 ≤ D * (q y + h y) ∧ -D ≤ κ * h y ∧
      2 * κ * q y * E y - D * κ ≤ flatLaplacian E y ∧
        flatLaplacian h y ≤ 2 * κ * q y * h y + D) :
    E x ≤ 9 * D ^ 2 * E₀ * (h x + 9 * D ^ 2 / κ) + D ^ 2 +
      8 * E₀ * Real.exp (-(√(κ / D) * ρ / 4)) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  set N := 9 * D ^ 2
  have hN : 8 * D ≤ N ∧ D ^ 2 ≤ N ∧ D ≤ N := by refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hpos {y : ℂ × ℂ} (hy : y ∈ closedBall x ρ) : 0 ≤ h y + N / κ := by
    have h3 := (H y hy).2.2.1
    rw [← mul_nonneg_iff_of_pos_left hκ, mul_add, mul_div_cancel₀ _ hκ.ne']
    linarith
  have h3 := le_of_le_flatLaplacian (g := fun y => E y + -(N * E₀) * (h y + N / κ)) (l := κ / D)
    (N := D * κ) (B := 4 * E₀) hU ((hE.of_le h2).add (contDiffOn_const.mul
      ((hh.of_le h2).add contDiffOn_const))) hρ hx (by positivity) (by positivity) (by positivity)
      (fun y hy => ?_) fun y hy hy0 => ?_
  · have h4 : D * κ / (κ / D) = D ^ 2 := by field_simp
    rw [h4] at h3
    linarith
  · have h4 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ N) hE₀) (hpos hy)
    linarith [hle y hy]
  · have hE' := ((hE.contDiffAt (hU.mem_nhds (hx hy))).of_le h2)
    have hh' := ((hh.contDiffAt (hU.mem_nhds (hx hy))).of_le h2)
    have h4 : flatLaplacian (fun y => h y + N / κ) y = flatLaplacian h y := by
      have h5 : fderiv ℝ (fun y => h y + N / κ) = fderiv ℝ h := funext fun y => fderiv_add_const _
      rw [flatLaplacian, flatLaplacian, h5]
    rw [flatLaplacian_add hE' (contDiffAt_const.mul (hh'.add contDiffAt_const)),
      flatLaplacian_const_mul (hh'.add contDiffAt_const), h4]
    obtain ⟨hq, hm, -, hΔE, hΔh⟩ := H y hy
    have h5 : E y = E y + -(N * E₀) * (h y + N / κ) + N * E₀ * (h y + N / κ) := by ring
    set a := E y + -(N * E₀) * (h y + N / κ)
    have h6 : 1 ≤ 2 * D * q y := by
      by_contra! h7
      have h8 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ D * h y) hE₀
      have h9 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ N) hE₀) (by positivity : 0 ≤ N / κ)
      have h10 : 0 ≤ h y := by nlinarith
      have h11 := mul_le_mul_of_nonneg_right hN.1 (mul_nonneg hE₀ h10)
      linarith [hle y hy]
    have h7 : κ / D * a ≤ 2 * κ * q y * a := by
      refine mul_le_mul_of_nonneg_right ?_ hy0.le
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h8 : N * E₀ * D ≤ 2 * κ * q y * (N * E₀ * (N / κ)) := by
      have h9 : 2 * κ * q y * (N * E₀ * (N / κ)) = N * E₀ * (2 * q y * N) := by field_simp
      rw [h9]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hN.2.1 hq]
    have h9 := mul_le_mul_of_nonneg_left hΔh (by positivity : 0 ≤ N * E₀)
    rw [h5] at hΔE
    linarith

/-- The conditions of the theorem at a point. -/
private structure IsExcessAt (D κ : ℝ) (E h q : ℂ × ℂ → ℝ) (x : ℂ × ℂ) : Prop where
  nonneg : 0 ≤ q x
  le : q x ≤ D
  one_le : 1 ≤ D * (q x + h x)
  neg_le : -D ≤ κ * h x
  excess_le : E x ≤ D * κ
  le_laplacian : 2 * κ * q x * E x - D * κ ≤ flatLaplacian E x
  laplacian_le : flatLaplacian h x ≤ 2 * κ * q x * h x + D

/-- The excess at a point, by the mean of the bound of the last theorem. -/
private theorem exists_two_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (ℂ × ℂ)} {E h q : ℂ × ℂ → ℝ}
    {x : ℂ × ℂ} {D κ ρ : ℝ}, 1 ≤ D → 0 < κ → IsOpen U → ContDiffOn ℝ ∞ E U → ContDiffOn ℝ ∞ h U →
      0 < ρ → closedBall x (2 * ρ) ⊆ U → 0 ≤ E x → (∀ y ∈ closedBall x (2 * ρ), E y ≤ 4 * E x) →
      (∀ y ∈ closedBall x (2 * ρ), IsExcessAt D κ E h q y) →
      ∫ y in closedBall x ρ, κ * |h y| ≤ D →
        2 * E x ≤ C * D ^ 4 * (E x * ((κ * ρ ^ 4)⁻¹ + κ⁻¹ + Real.exp (-(√(κ / D) * ρ / 4))) + 1 +
          κ * ρ ^ 2) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  obtain ⟨C, hC, hm⟩ := exists_mean_value
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C * (18 + 162 * V + 4), by positivity,
    fun {U E h q x D κ ρ} hD hκ hU hE hh hρ hx hEx hle H hi => ?_⟩
  have hN : D ≤ 9 * D ^ 2 := by nlinarith
  set N := 9 * D ^ 2
  set e := Real.exp (-(√(κ / D) * ρ / 4))
  have hsub {y : ℂ × ℂ} (hy : y ∈ closedBall x ρ) : closedBall y ρ ⊆ closedBall x (2 * ρ) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy])
  have hρ2 : closedBall x ρ ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hx
  have h1 {y : ℂ × ℂ} (hy : y ∈ closedBall x ρ) :
      E y ≤ N * E x * (h y + N / κ) + D ^ 2 + 8 * E x * e :=
    le_defect_of_le_flatLaplacian hD hκ hU hE hh hρ ((hsub hy).trans hx) hEx
      (fun z hz => hle z (hsub hy hz)) fun z hz => have hz := H z (hsub hy hz)
        ⟨hz.nonneg, hz.one_le, hz.neg_le, hz.le_laplacian, hz.laplacian_le⟩
  have h2 := two_mul_le_smoothPositivePart (E x)
  have h3 := hm (N := 4 * D * κ) hU (contDiff_smoothPositivePart.comp_contDiffOn hE) hρ hρ2
    (by positivity) fun y hy => ⟨(smoothPositivePart_pos _).le, ?_⟩
  · set c := 2 * (N * E x * (N / κ) + D ^ 2 + 8 * E x * e) + 1
    have h4 : ∫ y in closedBall x ρ, smoothPositivePart (E y) ≤
        2 * N * E x / κ * D + c * (ρ ^ 4 * V) := by
      have hc := isCompact_closedBall x ρ
      have hi1 := ((hh.continuousOn.mono hρ2).abs.integrableOn_compact (μ := volume) hc).const_mul κ
      have hi2 : IntegrableOn (fun _ => c) (closedBall x ρ) volume :=
        integrableOn_const hc.measure_ne_top
      refine (setIntegral_mono_on ((contDiff_smoothPositivePart.continuous.comp_continuousOn
        (hE.continuousOn.mono hρ2)).integrableOn_compact hc)
        ((hi1.const_mul (2 * N * E x / κ)).add hi2) measurableSet_closedBall
          fun y hy => ?_).trans ?_
      · have h5 : 0 ≤ h y + N / κ := by
          have h6 := (H y (closedBall_subset_closedBall (by linarith) hy)).neg_le
          rw [← mul_nonneg_iff_of_pos_left hκ, mul_add, mul_div_cancel₀ _ hκ.ne']
          linarith
        refine (smoothPositivePart_le (by positivity) (h1 hy)).trans ?_
        have h6 : 2 * N * E x / κ * (κ * |h y|) = 2 * N * E x * |h y| := by field_simp
        have h7 := mul_le_mul_of_nonneg_left (le_abs_self (h y)) (by positivity : 0 ≤ 2 * N * E x)
        simp only [Pi.add_apply, h6, c]
        linarith
      · have h5 : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp
        rw [integral_add' (hi1.const_mul _) hi2, integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.addHaar_real_closedBall _ _ hρ.le, mul_comm _ c, h5]
        gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (ρ ^ 4)⁻¹)
    have h6 : (ρ ^ 4)⁻¹ * (2 * N * E x / κ * D + c * (ρ ^ 4 * V)) =
        2 * N * D * (E x * (κ * ρ ^ 4)⁻¹) + V * (2 * N ^ 2 * (E x * κ⁻¹) + (2 * D ^ 2 + 1) +
          16 * (E x * e)) := by
      simp only [c]
      field_simp
      ring
    have h7 := h2.trans (h3.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (h5.trans_eq h6) hC.le) _))
    refine h7.trans (le_of_eq_of_le (b := C * (18 * D ^ 3 * (E x * (κ * ρ ^ 4)⁻¹) +
      V * (162 * D ^ 4 * (E x * κ⁻¹) + (2 * D ^ 2 + 1) + 16 * (E x * e)) + 4 * D * (κ * ρ ^ 2)))
        (by ring) ?_)
    have h8 (n : ℕ) (hn : n ≤ 4) : D ^ n ≤ D ^ 4 := pow_le_pow_right₀ hD hn
    have h9 : 1 ≤ D ^ 4 := one_le_pow₀ hD
    rw [mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc _ ≤ 18 * D ^ 4 * (E x * (κ * ρ ^ 4)⁻¹) + V * (162 * D ^ 4 * (E x * κ⁻¹) +
          162 * D ^ 4 + 162 * D ^ 4 * (E x * e)) + 4 * D ^ 4 * (κ * ρ ^ 2) := by
          gcongr
          · norm_num
          · linarith [h8 2 (by norm_num)]
          · linarith
          · simpa using h8 1 (by norm_num)
      _ ≤ _ := by
          refine sub_nonneg.1 (le_of_le_of_eq (b := D ^ 4 * (22 * (E x * κ⁻¹ + E x * e + 1) +
            4 * (E x * (κ * ρ ^ 4)⁻¹) + 18 * (κ * ρ ^ 2)) + 162 * (V * D ^ 4 *
              (E x * (κ * ρ ^ 4)⁻¹ + κ * ρ ^ 2))) (by positivity) (by ring))
  · have h4 := le_flatLaplacian_smoothPositivePart ((hE.contDiffAt (hU.mem_nhds (hρ2 hy))).of_le
      (WithTop.coe_le_coe.2 le_top))
    refine le_trans ?_ h4
    have hH := H y (closedBall_subset_closedBall (by linarith) hy)
    have h5 := sqrt_one_add_sq_pos (E y)
    have h6 : √(1 + E y ^ 2) ^ 2 = 1 + E y ^ 2 := Real.sq_sqrt (by positivity)
    have h7 := abs_le.1 (abs_lt_sqrt_one_add_sq (E y)).le
    set S := √(1 + E y ^ 2)
    have h8 : -1 ≤ (1 + E y / S) * E y := by
      have h9 : (1 + E y / S) * E y = (E y * S + E y ^ 2) / S := by field_simp
      rw [h9, le_div_iff₀ h5]
      nlinarith [mul_nonneg h5.le (by linarith [h7.1] : 0 ≤ E y + S), sq_nonneg (E y)]
    have h9 : 0 ≤ 1 + E y / S ∧ 1 + E y / S ≤ 2 := by
      constructor
      · rw [← neg_le_iff_add_nonneg', le_div_iff₀ h5]
        linarith [h7.1]
      · have h10 : E y / S ≤ 1 := (div_le_one h5).2 h7.2
        linarith
    have h10 := mul_le_mul_of_nonneg_left hH.le_laplacian h9.1
    have h11 := mul_le_mul_of_nonneg_left h8 (mul_nonneg (mul_nonneg zero_le_two hκ.le) hH.nonneg)
    have h12 := mul_le_mul_of_nonneg_left hH.le hκ.le
    have h13 := mul_le_mul_of_nonneg_right h9.2 (by positivity : 0 ≤ D * κ)
    linarith

/-- **The sharp bound of the excess**, for functions on `ℂ × ℂ`. -/
theorem exists_le_sqrt_of_le_flatLaplacian (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧
    ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {E h q : ℂ × ℂ → ℝ} {p : ℂ × ℂ}, IsOpen U →
      ContDiffOn ℝ ∞ E U → ContDiffOn ℝ ∞ h U → closedBall p r ⊆ U →
      (∀ x ∈ closedBall p r, 0 ≤ q x ∧ q x ≤ D ∧ 1 ≤ D * (q x + h x) ∧ -D ≤ κ * h x ∧ h x ≤ D ∧
        E x ≤ D * κ ∧ 2 * κ * q x * E x - D * κ ≤ flatLaplacian E x ∧
        flatLaplacian h x ≤ 2 * κ * q x * h x + D) →
      ∫ x in closedBall p r, κ * |h x| ≤ D → E p ≤ K * √κ := by
  obtain ⟨C, hC, hm⟩ := exists_two_mul_le
  set D₁ := max D 1
  have hD₁ : 1 ≤ D₁ := le_max_right _ _
  set B := C * D₁ ^ 4
  have hB : 0 < B := by positivity
  set Λ := 1 + 2 * B
  have hΛ : 1 ≤ Λ := by simp only [Λ]; linarith
  have hBΛ : B * (Λ ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hlim : ∀ᶠ κ : ℝ in Filter.atTop,
      B * (κ⁻¹ + Real.exp (-(√(√κ * (Λ / D₁)) / 4))) ≤ 1 / 2 := by
    have h1 : Filter.Tendsto (fun κ : ℝ => √(√κ * (Λ / D₁)) / 4) Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.atTop_mul_const
        (by positivity))).atTop_div_const (by norm_num)
    have h2 := (tendsto_inv_atTop_zero.add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)).const_mul B
    rw [add_zero, mul_zero] at h2
    exact h2.eventually_le_const (by norm_num)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hlim
  refine ⟨max K₀ 1 + 4096 * Λ ^ 2 * D₁ / r ^ 4 + B * (1 + Λ), by positivity,
    fun κ hκ {U E h q p} hU hE hh hp H hi => ?_⟩
  have hK1 : 0 ≤ 4096 * Λ ^ 2 * D₁ / r ^ 4 := by positivity
  have hK2 : 0 ≤ B * (1 + Λ) := by positivity
  have hκ1 : 1 ≤ κ := (le_max_right K₀ 1).trans (by linarith)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have hs : 1 ≤ √κ := Real.one_le_sqrt.2 hκ1
  have hpp : p ∈ closedBall p r := mem_closedBall_self hr.le
  have hD : 0 < D := by
    obtain ⟨h1, h2, h3, -⟩ := H p hpp
    refine (h1.trans h2).lt_of_ne fun h4 => ?_
    rw [← h4, zero_mul] at h3
    linarith
  have hDD : D ≤ D₁ := le_max_left _ _
  have H' {x : ℂ × ℂ} (hx : x ∈ closedBall p r) : IsExcessAt D₁ κ E h q x := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H x hx
    have h9 : 0 ≤ q x + h x := (pos_of_mul_pos_right (zero_lt_one.trans_le h3) hD.le).le
    exact ⟨h1, h2.trans hDD, h3.trans (mul_le_mul_of_nonneg_right hDD h9), by linarith,
      h6.trans (by gcongr), le_trans (by gcongr) h7, by linarith⟩
  set K := max K₀ 1 + 4096 * Λ ^ 2 * D₁ / r ^ 4 + B * (1 + Λ)
  have hK0 : 1 ≤ max K₀ 1 := le_max_right _ _
  rcases le_or_gt (E p) 0 with hEp | hEp
  · exact hEp.trans (by positivity)
  -- the largest value, relative to the distance from the boundary
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨p, hpp⟩
    (f := fun x => (r - dist x p) ^ 4 * E x) (((continuous_const.sub (continuous_id.dist
      continuous_const)).pow 4).continuousOn.mul (hE.continuousOn.mono hp))
  have h1 : r ^ 4 * E p ≤ (r - dist x₀ p) ^ 4 * E x₀ := by simpa using hmax hpp
  have hd0 : 0 ≤ r - dist x₀ p := sub_nonneg.2 (mem_closedBall.1 hx₀)
  have hdr : r - dist x₀ p ≤ r := sub_le_self _ dist_nonneg
  set d := r - dist x₀ p with hd
  have h2 : 0 < d ^ 4 * E x₀ := (mul_pos (by positivity) hEp).trans_le h1
  have hE₀ : 0 < E x₀ := pos_of_mul_pos_right h2 (by positivity)
  set ρ := √(Λ / √κ)
  have hρ : 0 < ρ := by positivity
  have hκs : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
  have hρ2 : ρ ^ 2 = Λ / √κ := Real.sq_sqrt (by positivity)
  have hρ4 : κ * ρ ^ 4 = Λ ^ 2 := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2, div_pow, hκs, mul_div_cancel₀ _ hκ0.ne']
  have hρ2' : κ * ρ ^ 2 = Λ * √κ := by
    rw [hρ2, mul_div_assoc', div_eq_iff (by positivity)]
    linear_combination -Λ * hκs
  rcases le_or_gt d (8 * ρ) with h3 | h3
  · -- near the boundary
    have h4 : r ^ 4 * E p ≤ 4096 * Λ ^ 2 * D₁ := by
      refine h1.trans ((mul_le_mul (pow_le_pow_left₀ hd0 h3 4) (H' hx₀).excess_le hE₀.le
        (by positivity)).trans_eq ?_)
      linear_combination 4096 * D₁ * hρ4
    have h5 : E p ≤ 4096 * Λ ^ 2 * D₁ / r ^ 4 := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    refine h5.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hs))
    linarith
  · have hsub : closedBall x₀ (2 * ρ) ⊆ closedBall p r :=
      closedBall_subset_closedBall' (by linarith)
    have h4 := hm (D := D₁) hD₁ hκ0 hU hE hh hρ (hsub.trans hp) hE₀.le (fun y hy => ?_)
      (fun y hy => H' (hsub hy)) ?_
    · have h5 : √(κ / D₁) * ρ = √(√κ * (Λ / D₁)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
        exact hκs.symm
      rw [h5, hρ4, hρ2'] at h4
      have h6 := mul_le_mul_of_nonneg_left (hK₀ κ ((le_max_left K₀ 1).trans (by linarith))) hE₀.le
      have h8 := mul_le_mul_of_nonneg_left hBΛ hE₀.le
      have h9 : E x₀ ≤ B * (1 + Λ * √κ) := by linarith
      have h10 : E p ≤ E x₀ := le_of_mul_le_mul_left
        (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hdr 4) hE₀.le)) (by positivity)
      refine (h10.trans h9).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (by linarith : B * (1 + Λ) ≤ K) (by positivity)))
      linarith [mul_le_mul_of_nonneg_left hs hB.le]
    · have h5 := hmax (hsub hy)
      have h6 : 3 / 4 * d ≤ r - dist y p := by
        linarith [dist_triangle y x₀ p, mem_closedBall.1 hy]
      have h7 : (r - dist y p) ^ 4 * E y ≤ d ^ 4 * E x₀ := h5
      rcases le_or_gt (E y) 0 with h8 | h8
      · linarith
      · have h9 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h6 4) h8.le
        rw [mul_pow, mul_assoc] at h9
        refine le_of_mul_le_mul_left (a := d ^ 4) ?_ (pow_pos (by linarith) 4)
        linarith
    · refine (setIntegral_mono_set ?_ (.of_forall fun _ => by positivity)
        ((closedBall_subset_closedBall (by linarith)).trans hsub).eventuallyLE).trans (hi.trans hDD)
      exact ((hh.continuousOn.mono hp).abs.integrableOn_compact
        (isCompact_closedBall _ _)).const_mul κ

end SeibergWitten.MovingField
