/-
A first bound for the curvature of solutions near a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Field
import Canon.Lemmas.SeibergWitten.FlatRay.HalfCurvature
import Canon.Lemmas.SeibergWitten.MovingField.FlatMean

/-!
# A first bound of the curvature near a flat ray

The curvature of a solution of the Seiberg-Witten equations near a flat ray is at most a multiple of
`κ`, if this holds for its integral. A convex function of the excess of the curvature, together with
a multiple of the distance from the ray, is nearly subharmonic. So its values are bounded by means.

## Main results

* `SeibergWitten.FlatRay.exists_sum_sq_le_of_integral_closedBall_le`,
  `SeibergWitten.FlatRay.exists_sum_sq_le_of_integral_le`: the bound.
-/

open Complex MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- A smooth convex function that is nearly twice the positive part of a number. -/
private def soft (x : ℝ) : ℝ := x + √(1 + x ^ 2)

private theorem contDiff_soft : ContDiff ℝ ∞ soft :=
  contDiff_id.add ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)

private theorem hasDerivAt_sqrt (x : ℝ) :
    HasDerivAt (fun x => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
  refine (((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)).congr_deriv ?_
  have h0 : √(1 + x ^ 2) ≠ 0 := by positivity
  field_simp
  simp

private theorem deriv_soft : deriv soft = fun x => 1 + x / √(1 + x ^ 2) :=
  funext fun x => ((hasDerivAt_id x).add (hasDerivAt_sqrt x)).deriv

private theorem deriv_deriv_soft_nonneg (x : ℝ) : 0 ≤ deriv (deriv soft) x := by
  have h0 : 0 < √(1 + x ^ 2) := by positivity
  have h1 := ((hasDerivAt_id x).fun_div (hasDerivAt_sqrt x) h0.ne').const_add 1
  simp only [id_eq] at h1
  rw [deriv_soft, h1.deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  rw [sub_nonneg, one_mul, ← mul_div_assoc, div_le_iff₀ h0, Real.mul_self_sqrt (by positivity)]
  nlinarith

private theorem deriv_soft_bounds (x : ℝ) :
    0 ≤ deriv soft x ∧ deriv soft x ≤ 2 ∧ -1 ≤ deriv soft x * x := by
  have h0 : 0 < √(1 + x ^ 2) := by positivity
  have h1 : |x| ≤ √(1 + x ^ 2) := Real.abs_le_sqrt (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  rw [deriv_soft]
  refine ⟨?_, ?_, ?_⟩
  · have : -1 ≤ x / √(1 + x ^ 2) := by rwa [le_div_iff₀ h0, neg_one_mul]
    simp only
    linarith
  · have : x / √(1 + x ^ 2) ≤ 1 := (div_le_one h0).2 h4
    simp only
    linarith
  · have h5 : (1 + x / √(1 + x ^ 2)) * x = (√(1 + x ^ 2) + x) * x / √(1 + x ^ 2) := by
      field_simp
    simp only [h5]
    rw [le_div_iff₀ h0]
    nlinarith

private theorem soft_le {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : soft x ≤ 2 * y + 1 := by
  have h1 : Monotone soft := monotone_of_deriv_nonneg (contDiff_soft.differentiable (by simp))
    fun x => (deriv_soft_bounds x).1
  have h2 : √(1 + y ^ 2) ≤ 1 + y := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  refine (h1 h).trans ?_
  rw [soft]
  linarith

private theorem sqrt_one_add_sum_sq_le (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) :
    √(1 + ∑ i, antiSelfDual A p i ^ 2) ≤ 1 + ∑ i, ∑ j, |MovingField.curvature A i j p| := by
  have h1 : ∑ i, |antiSelfDual A p i| ≤ ∑ i, ∑ j, |MovingField.curvature A i j p| := by
    have h (i j : Fin 4) := abs_nonneg (MovingField.curvature A i j p)
    simp only [antiSelfDual, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val]
    linarith [abs_sub (MovingField.curvature A 0 1 p) (MovingField.curvature A 2 3 p),
      abs_add_le (MovingField.curvature A 0 2 p) (MovingField.curvature A 1 3 p),
      abs_sub (MovingField.curvature A 0 3 p) (MovingField.curvature A 1 2 p), h 0 0, h 1 0, h 1 1,
      h 2 0, h 2 1, h 2 2, h 3 0, h 3 1, h 3 2, h 3 3]
  have h2 : ∑ i, antiSelfDual A p i ^ 2 ≤ (∑ i, |antiSelfDual A p i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) fun i _ => abs_nonneg (antiSelfDual A p i)
  have h3 : 0 ≤ ∑ i, |antiSelfDual A p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith

/-- **A first bound of the curvature** near a ray, from its integral over a ball. -/
theorem exists_sum_sq_le_of_integral_closedBall_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ D' : ℝ,
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ →
      IsFlatProfile (1 / 100) L k →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β →
      ∫ q in closedBall p r, ∑ i, ∑ j, |MovingField.curvature A i j q| ≤ D * κ →
        ‖p.1‖ ≤ L - 2 * r → ‖p.2‖ ≤ 2 - 2 * r → ∑ i, antiSelfDual A p i ^ 2 ≤ (D' * κ) ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨K₁, hK₁, H₁⟩ := exists_le_flatLaplacian_fieldExcess 10
  obtain ⟨K₂, hK₂, H₂⟩ := exists_norm_sq_le_sqrt_add 10 (half_pos hr)
  obtain ⟨C, hC, H₃⟩ := exists_mean_value
  set V := volume.real (closedBall (0 : ℂ × ℂ) r)
  set B := 3 + K₂ with hB
  set N := 6 * K₁ * (1 + B) with hN
  set M := 3 + 2 * B + 3 * N
  refine ⟨C * ((r ^ 4)⁻¹ * (2 * D + M * V)) + C * (2 * B) * r ^ 2 + 4,
    fun {L κ k α β A p} hκ hk h hD hp1 hp2 => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set ε := κ ^ (-(1 / 3) : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos hκ0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num)
  set U := ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hc := contDiff_rayFst hk.contDiff
  have hw := contDiff_raySnd hk.contDiff
  set E := fieldExcess κ (rayFst k) (raySnd k) α β A
  set len := fieldLength κ (rayFst k) (raySnd k)
  have hUb (q : ℂ × ℂ) (hq : q ∈ U) (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n (rayFst k) q‖ ≤ 10 ∧
      ‖iteratedFDeriv ℝ n (raySnd k) q‖ ≤ 10 :=
    hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2) (by lia)
  have hball {q x : ℂ × ℂ} {δ : ℝ} (hx : x ∈ closedBall q δ) :
      ‖x.1 - q.1‖ ≤ δ ∧ ‖x.2 - q.2‖ ≤ δ := by
    rw [mem_closedBall, dist_eq_norm] at hx
    exact ⟨(norm_fst_le (x - q)).trans hx, (norm_snd_le (x - q)).trans hx⟩
  have hU' (q : ℂ × ℂ) (hq : q ∈ closedBall p r) : closedBall q (r / 2) ⊆ U := by
    intro x hx
    obtain ⟨h1, h2⟩ := hball hx
    obtain ⟨h3, h4⟩ := hball hq
    rw [Set.mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
    constructor <;>
      linarith [norm_le_norm_add_norm_sub' x.1 q.1, norm_le_norm_add_norm_sub' x.2 q.2,
        norm_le_norm_add_norm_sub' q.1 p.1, norm_le_norm_add_norm_sub' q.2 p.2]
  have hpU : closedBall p r ⊆ U := fun q hq => hU' q hq (mem_closedBall_self (by positivity))
  have hlen (q : ℂ × ℂ) (hq : q ∈ U) : 0 < len q ∧ len q ≤ 4 ∧ rayDistance ε q ≤ 3 * len q ∧
      rayDistance ε q ≤ 3 := by
    have h1 := mem_ball_zero_iff.1 hq.1
    have h2 := mem_ball_zero_iff.1 hq.2
    have h3 : rayDistance ε q ≤ ‖q.2‖ + ε := Real.sqrt_le_iff.2 ⟨by positivity,
      by linarith [mul_nonneg (norm_nonneg q.2) hε.le, add_sq ‖q.2‖ ε]⟩
    have h4 : ε ≤ len q := le_fieldLength hκ0
    have h5 : rayLength k q ≤ len q := sqrt_le_fieldLength hκ0
    have h6 : len q ≤ rayLength k q + ε := fieldLength_le hκ0
    have h7 := hk.le_rayLength h1
    have h8 := hk.rayLength_le h1
    exact ⟨fieldLength_pos hκ0, by linarith, by linarith [norm_nonneg q.2], by linarith⟩
  have hq (q : ℂ × ℂ) (hq : q ∈ closedBall p r) : ‖α q‖ ^ 2 + ‖β q‖ ^ 2 ≤ B := by
    have h1 : ‖α q‖ ^ 2 + ‖β q‖ ^ 2 ≤ rayLength k q + K₂ * ε :=
      H₂ κ hκ hU (hc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
        (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn hUb h (hU' q hq)
    have h2 := hk.rayLength_le (mem_ball_zero_iff.1 (hpU hq).1)
    linarith [mem_ball_zero_iff.1 (hpU hq).2, mul_le_mul_of_nonneg_left hε1 hK₂.le]
  have hE : ContDiffOn ℝ ∞ E U := fun q hq => by
    refine (ContDiffAt.sub ?_ (contDiffAt_const.mul ((contDiffAt_fieldLength hκ0 hc.contDiffAt
      hw.contDiffAt).sub (contDiffAt_norm_sq_add_norm_sq h hU hq)))).contDiffWithinAt
    exact ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun i _ =>
      (contDiffAt_antiSelfDual (h.contDiffOn_form.contDiffAt (hU.mem_nhds hq)) i).pow 2))
      (by positivity)
  have hEL (q : ℂ × ℂ) (hq' : q ∈ closedBall p r) :
      -(2 * B * κ) - N * κ / rayDistance ε q ≤ flatLaplacian (fun q => soft (E q)) q := by
    have hqU := hpU hq'
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    rw [flatLaplacian_comp (contDiff_soft.contDiffAt.of_le h2)
      ((hE.contDiffAt (hU.mem_nhds hqU)).of_le h2)]
    have h1 := H₁ κ hκ hU hc.contDiffOn hw.contDiffOn h hqU (hUb q hqU)
    obtain ⟨h3, h4, h5⟩ := deriv_soft_bounds (E q)
    obtain ⟨hl0, -, hl, -⟩ := hlen q hqU
    have hQ := hq q hq'
    have h6 : K₁ * κ * (1 + ‖α q‖ ^ 2 + ‖β q‖ ^ 2) / len q ≤ N / 2 * κ / rayDistance ε q := by
      rw [div_le_div_iff₀ hl0 (rayDistance_pos hε)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 1 + B) (by positivity)) hl
        (rayDistance_pos hε).le (by positivity)).trans_eq ?_
      rw [hN]
      ring
    have h7 : 0 ≤ deriv (deriv soft) (E q) * ∑ i, fderiv ℝ E q (axis i) ^ 2 :=
      mul_nonneg (deriv_deriv_soft_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left h1 h3
    have h9 := mul_le_mul_of_nonneg_left h5
      (show 0 ≤ 2 * κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) by positivity)
    have h10 := mul_le_mul_of_nonneg_left hQ hκ0.le
    have h11 : 0 ≤ K₁ * κ * (1 + ‖α q‖ ^ 2 + ‖β q‖ ^ 2) / len q := by positivity
    have h12 := mul_le_mul_of_nonneg_right h4 h11
    have h13 : N / 2 * κ / rayDistance ε q = N * κ / rayDistance ε q / 2 := by ring
    linarith
  let u (q : ℂ × ℂ) : ℝ := soft (E q) + N * κ * rayDistance ε q
  have hE' : ContDiffOn ℝ ∞ (fun q => soft (E q)) U := contDiff_soft.comp_contDiffOn hE
  have hu0 : ContDiffOn ℝ ∞ u U :=
    hE'.add (contDiff_const.mul (contDiff_rayDistance hε)).contDiffOn
  have hsoft (x : ℝ) : 0 ≤ soft x ∧ x ≤ soft x := by
    have h1 : |x| ≤ √(1 + x ^ 2) := Real.abs_le_sqrt (by linarith)
    rw [soft]
    constructor <;> linarith [neg_abs_le x, abs_nonneg x]
  have hu := H₃ (U := U) (u := u) (p := p) (s := r) (N := 2 * B * κ) hU hu0 hr hpU
    (by positivity) fun q hq' => by
      have hqU := hpU hq'
      have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
      have h3 : ContDiffAt ℝ 2 (rayDistance ε) q := (contDiff_rayDistance hε).contDiffAt.of_le h2
      refine ⟨add_nonneg (hsoft _).1 (mul_nonneg (by positivity) (rayDistance_pos hε).le), ?_⟩
      refine le_of_le_of_eq ?_ (flatLaplacian_add ((hE'.contDiffAt (hU.mem_nhds hqU)).of_le h2)
        (contDiffAt_const.mul h3)).symm
      rw [flatLaplacian_const_mul h3]
      have h4 := mul_le_mul_of_nonneg_left (one_div_le_flatLaplacian_rayDistance (p := q) hε)
        (show 0 ≤ N * κ by positivity)
      rw [mul_one_div] at h4
      linarith [hEL q hq']
  have hint : ∫ q in closedBall p r, u q ≤ (2 * D + M * V) * κ := by
    have h1 : IntegrableOn (fun q => ∑ i, ∑ j, |MovingField.curvature A i j q|)
        (closedBall p r) := by
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall p _)
        (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => fun q hq' => ?_)
      exact (contDiffAt_curvature (h.contDiffOn_form.contDiffAt (hU.mem_nhds (hpU hq'))) i
        j).continuousAt.abs.continuousWithinAt
    have h2 : IntegrableOn (fun _ : ℂ × ℂ => M * κ) (closedBall p r) :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall p _)
    refine (setIntegral_mono_on ((hu0.continuousOn.mono hpU).integrableOn_compact
      (isCompact_closedBall p _)) ((h1.const_mul 2).add h2) measurableSet_closedBall
        fun q hq' => ?_).trans ?_
    · have h3 : E q = √(1 + ∑ i, antiSelfDual A q i ^ 2) -
        κ * (len q - (‖α q‖ ^ 2 + ‖β q‖ ^ 2)) := rfl
      obtain ⟨hl0, -, -, hl⟩ := hlen q (hpU hq')
      have h4 := soft_le (x := E q)
        (y := √(1 + ∑ i, antiSelfDual A q i ^ 2) + κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2))
        (by linarith [mul_pos hκ0 hl0]) (by positivity)
      have h5 := sqrt_one_add_sum_sq_le A q
      have h6 := mul_le_mul_of_nonneg_left (hq q hq') hκ0.le
      have h7 := mul_le_mul_of_nonneg_left hl (show 0 ≤ N * κ by positivity)
      change soft (E q) + N * κ * rayDistance ε q ≤ 2 * _ + M * κ
      linarith
    · rw [integral_add' (h1.const_mul 2) h2, integral_const_mul, setIntegral_const,
        Measure.addHaar_real_closedBall_center, smul_eq_mul]
      linarith
  have h1 : √(1 + ∑ i, antiSelfDual A p i ^ 2) ≤
      (C * ((r ^ 4)⁻¹ * (2 * D + M * V)) + C * (2 * B) * r ^ 2 + 4) * κ := by
    have h2 : E p = √(1 + ∑ i, antiSelfDual A p i ^ 2) -
      κ * (len p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) := rfl
    have h3 := (hsoft (E p)).2
    have h4 : u p = soft (E p) + N * κ * rayDistance ε p := rfl
    have h5 : 0 ≤ N * κ * rayDistance ε p := mul_nonneg (by positivity) (rayDistance_pos hε).le
    have h6 := mul_le_mul_of_nonneg_left (hlen p (hpU (mem_closedBall_self (by positivity)))).2.1
      hκ0.le
    have h7 : 0 ≤ κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
    have h8 := mul_le_mul_of_nonneg_left hint (show 0 ≤ C * (r ^ 4)⁻¹ by positivity)
    linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  linarith

/-- The same, from the integrals over compact sets. -/
theorem exists_sum_sq_le_of_integral_le (D : ℝ) : ∃ D' : ℝ, ∀ {L κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ →
      IsFlatProfile (1 / 100) L k →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β →
      (∀ Q, IsCompact Q → Q ⊆ ball 0 L ×ˢ ball 0 2 →
        ∫ p in Q, ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ D * κ) →
        ‖p.1‖ ≤ L - 1 / 4 → ‖p.2‖ ≤ 7 / 4 → ∑ i, antiSelfDual A p i ^ 2 ≤ (D' * κ) ^ 2 := by
  obtain ⟨D', h⟩ := exists_sum_sq_le_of_integral_closedBall_le D (r := 1 / 8) (by norm_num)
  refine ⟨D', fun {L κ k α β A p} hκ hk hα hD hp1 hp2 => h hκ hk hα
    (hD _ (isCompact_closedBall p _) fun q hq => ?_) (by linarith) (by linarith)⟩
  rw [mem_closedBall, dist_eq_norm] at hq
  rw [Set.mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
  have h1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
  have h2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  constructor <;>
    linarith [norm_le_norm_add_norm_sub' q.1 p.1, norm_le_norm_add_norm_sub' q.2 p.2]

end SeibergWitten.FlatRay
