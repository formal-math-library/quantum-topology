/-
Decay of the solutions of the linearised vortex equation.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Dominated
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.SeibergWitten.PlaneVortex.Parity
import Canon.Lemmas.SeibergWitten.PlaneVortex.Radial

/-!
# Decay of the solutions of the linearised vortex equation

If the linearised equation is bounded below on the pairs of test functions with one parity, a square
integrable pair with this parity decays exponentially when its image does: multiplied with an even
weight whose logarithmic derivative is small, the pair is still bounded by its image. This gives
decay in square mean, and the equation is a system of Dirac type, so all derivatives decay.

## Main definition

* `SeibergWitten.PlaneVortex.decayWeight`: a smooth even function that decays exponentially.

## Main results

* `SeibergWitten.PlaneVortex.setIntegral_norm_sq_le`: decay in square mean.
* `SeibergWitten.PlaneVortex.eq_zero_of_linearised_eq_zero_of_parity`: uniqueness.
* `SeibergWitten.PlaneVortex.isDominated_of_linearised`: decay of all derivatives.
-/

open Complex DominatedFamily Filter MeasureTheory StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ s C ε B : ℝ} {q α : ℂ → ℂ} {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} {η ρ : ℂ → ℝ}

/-- The linearised equation for a product with a real function. -/
theorem norm_linearised_smul_le (hη : DifferentiableAt ℝ η z) (hx : DifferentiableAt ℝ x z) :
    ‖linearised κ q α (fun w => η w • x w) z‖ ^ 2 ≤ 2 * (η z ^ 2 * ‖linearised κ q α x z‖ ^ 2) +
      8 * (‖wirtinger (fun w => (η w : ℂ)) z‖ ^ 2 * ‖x z‖ ^ 2) := by
  have hη' : DifferentiableAt ℝ (fun w => (η w : ℂ)) z := ofRealCLM.differentiableAt.comp z hη
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun w => x w i) z :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).differentiableAt.comp z hx
  have h1 : linearised κ q α (fun w => η w • x w) z = (η z : ℂ) • linearised κ q α x z +
      !₂[2 * wirtinger (fun w => (η w : ℂ)) z * x z 0,
        2 * wirtingerBar (fun w => (η w : ℂ)) z * x z 1] := by
    ext i
    fin_cases i
    · simp [linearised, (wirtinger_mul hη' (hx' 0)).1]
      ring
    · simp [linearised, dbar, (wirtinger_mul hη' (hx' 1)).2]
      ring
  have h2 : ‖wirtingerBar (fun w => (η w : ℂ)) z‖ = ‖wirtinger (fun w => (η w : ℂ)) z‖ := by
    have := (wirtinger_conj hη').1
    simp only [conj_ofReal] at this
    rw [this, norm_conj]
  rw [h1]
  set a := (η z : ℂ) • linearised κ q α x z with ha
  set b := !₂[2 * wirtinger (fun w => (η w : ℂ)) z * x z 0,
        2 * wirtingerBar (fun w => (η w : ℂ)) z * x z 1] with hb
  have h3 : ‖a‖ ^ 2 = η z ^ 2 * ‖linearised κ q α x z‖ ^ 2 := by
    rw [ha, norm_smul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have h4 : ‖b‖ ^ 2 = 4 * (‖wirtinger (fun w => (η w : ℂ)) z‖ ^ 2 * ‖x z‖ ^ 2) := by
    simp [hb, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, h2]
    ring
  nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-- Smooth even cut-off functions with small derivatives. -/
theorem exists_even_cutoff : ∃ (χ : ℕ → ℂ → ℝ) (C : ℝ), ∀ n : ℕ, ContDiff ℝ ∞ (χ n) ∧
    HasCompactSupport (χ n) ∧ (∀ z, χ n z ∈ Set.Icc 0 1) ∧ (∀ z, ‖z‖ ≤ n + 1 → χ n z = 1) ∧
      (∀ z, ‖wirtinger (fun w => (χ n w : ℂ)) z‖ ≤ C / (n + 1)) ∧ ∀ z, χ n (-z) = χ n z := by
  obtain ⟨χ, C, hχ⟩ := exists_cutoff_sequence
  refine ⟨fun n z => χ n z * χ n (-z), 2 * C, fun n => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hχ n
  have h6 : ContDiff ℝ ∞ fun z => (χ n z : ℂ) := ofRealCLM.contDiff.comp h1
  refine ⟨h1.mul (h1.comp contDiff_neg), h2.mul_right, fun z => ⟨mul_nonneg (h3 z).1 (h3 _).1,
    mul_le_one₀ (h3 z).2 (h3 _).1 (h3 _).2⟩, fun z hz => ?_, fun z => ?_, fun z => ?_⟩ <;>
  dsimp only
  · rw [h4 z hz, h4 (-z) (by rwa [norm_neg]), one_mul]
  · have h7 := (wirtinger_mul (h6.differentiable (by simp) z)
      ((h6.comp contDiff_neg).differentiable (by simp) z)).1
    have h8 := (wirtinger_comp_neg (fun w => (χ n w : ℂ)) z).1
    simp only [Function.comp_def] at h7
    simp only [ofReal_mul]
    rw [h7, h8]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_real, norm_real, Real.norm_of_nonneg (h3 _).1,
      Real.norm_of_nonneg (h3 _).1]
    have h9 := mul_le_mul (h5 z) (h3 (-z)).2 (h3 _).1 ((norm_nonneg _).trans (h5 z))
    have h10 := mul_le_mul (h3 z).2 (h5 (-z)) (norm_nonneg _) zero_le_one
    rw [mul_div_assoc]
    linarith
  · rw [neg_neg, mul_comm]

/-- **The bound by the image with a weight**, on every ball: the weight is even, bounded and has a
small logarithmic derivative. -/
theorem setIntegral_weight_le (hC : 0 ≤ C)
    (hle : ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      (∀ z, x (-z) = s • x z) → ∫ z, ‖x z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ q α x z‖ ^ 2)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : ∀ z, ρ (-z) = ρ z) (hρ0 : ∀ z, 0 ≤ ρ z) (hρB : ∀ z, ρ z ≤ B)
    (hρε : ∀ z, ‖wirtinger (fun w => (ρ w : ℂ)) z‖ ≤ ε * ρ z) (hε : 32 * C * ε ^ 2 ≤ 1)
    (hx : ContDiff ℝ ∞ x) (hx2 : MemLp x 2) (hxs : ∀ z, x (-z) = s • x z)
    (hi : Integrable fun z => ρ z ^ 2 * ‖linearised κ q α x z‖ ^ 2) (z₀ : ℂ) (r : ℝ) :
    ∫ z in Metric.ball z₀ r, ρ z ^ 2 * ‖x z‖ ^ 2 ≤
      4 * C * ∫ z, ρ z ^ 2 * ‖linearised κ q α x z‖ ^ 2 := by
  obtain ⟨χ, K, hχ⟩ := exists_even_cutoff
  have hi2 : Integrable fun z => ‖x z‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hx2.1).1 hx2
  set M := ∫ z, ρ z ^ 2 * ‖linearised κ q α x z‖ ^ 2
  set X := ∫ z, ‖x z‖ ^ 2
  have h1 : ∀ n : ℕ, ∫ z, (χ n z * ρ z) ^ 2 * ‖x z‖ ^ 2 ≤
      4 * C * M + 32 * C * (K / (n + 1) * B) ^ 2 * X := fun n => by
    obtain ⟨k1, k2, k3, -, k5, k6⟩ := hχ n
    generalize K / (n + 1 : ℝ) = k at *
    generalize χ n = χ at *
    have d1 : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp k1
    have d2 : ContDiff ℝ ∞ fun z => (ρ z : ℂ) := ofRealCLM.contDiff.comp hρ
    have hk0 : 0 ≤ k := (norm_nonneg _).trans (k5 0)
    have h2 := hle (fun z => (χ z * ρ z) • x z) ((k1.mul hρ).smul hx) k2.mul_right.smul_right
      fun z => by rw [k6, hρs, hxs, smul_comm]
    simp only [norm_smul, mul_pow, norm_mul, Real.norm_eq_abs, sq_abs] at h2
    have i1 : Integrable fun z => (χ z * ρ z) ^ 2 * ‖x z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport
        (((k1.mul hρ).continuous.pow 2).mul (hx.continuous.norm.pow 2))
        (.intro k2.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    have h3 : ∀ z, ‖linearised κ q α (fun w => (χ w * ρ w) • x w) z‖ ^ 2 ≤
        2 * (ρ z ^ 2 * ‖linearised κ q α x z‖ ^ 2) + 16 * ε ^ 2 * ((χ z * ρ z) ^ 2 * ‖x z‖ ^ 2) +
          16 * (k * B) ^ 2 * ‖x z‖ ^ 2 := fun z => by
      have h3 := norm_linearised_smul_le (κ := κ) (q := q) (α := α)
        ((k1.mul hρ).differentiable (by simp) z) (hx.differentiable (by simp) z)
      have h4 : ‖wirtinger (fun w => ((χ w * ρ w : ℝ) : ℂ)) z‖ ≤ k * B + ε * (χ z * ρ z) := by
        have h4 := (wirtinger_mul (d1.differentiable (by simp) z) (d2.differentiable (by simp) z)).1
        simp only [ofReal_mul]
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (k3 z).1,
          Real.norm_of_nonneg (hρ0 z)]
        have h5 := mul_le_mul (k5 z) (hρB z) (hρ0 z) hk0
        have h6 := mul_le_mul_of_nonneg_left (hρε z) (k3 z).1
        linarith
      have h5 : (χ z * ρ z) ^ 2 ≤ ρ z ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (k3 z).1 (k3 z).2)
      have h6 : ‖wirtinger (fun w => ((χ w * ρ w : ℝ) : ℂ)) z‖ ^ 2 ≤
          2 * (k * B) ^ 2 + 2 * (ε ^ 2 * (χ z * ρ z) ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) h4 2
        nlinarith [sq_nonneg (k * B - ε * (χ z * ρ z))]
      have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖linearised κ q α x z‖)
      have h8 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖x z‖)
      linarith
    have h4 := integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
      (((hi.const_mul 2).fun_add (i1.const_mul (16 * ε ^ 2))).fun_add
        (hi2.const_mul (16 * (k * B) ^ 2))) (ae_of_all _ h3)
    rw [integral_add ((hi.const_mul 2).fun_add (i1.const_mul (16 * ε ^ 2)))
      (hi2.const_mul (16 * (k * B) ^ 2)), integral_add (hi.const_mul 2) (i1.const_mul (16 * ε ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at h4
    simp only [mul_pow] at h2 h4 ⊢
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 hC)
    have h6 : 0 ≤ ∫ z, χ z ^ 2 * ρ z ^ 2 * ‖x z‖ ^ 2 := integral_nonneg fun z => by positivity
    have h7 := mul_le_mul_of_nonneg_right hε h6
    linarith
  have h2 : Tendsto (fun n : ℕ => 4 * C * M + 32 * C * (K / (n + 1) * B) ^ 2 * X) atTop
      (𝓝 (4 * C * M + 32 * C * (0 * B) ^ 2 * X)) :=
    ((((((tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp).mul_const B).pow 2).const_mul (32 * C)).mul_const X |>.const_add _
  rw [zero_mul, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop ⌈‖z₀‖ + r⌉₊] with n hn
  obtain ⟨k1, k2, -, k4, -, -⟩ := hχ n
  refine le_trans ?_ (h1 n)
  have h3 : ∀ z ∈ Metric.ball z₀ r, ρ z ^ 2 * ‖x z‖ ^ 2 = (χ n z * ρ z) ^ 2 * ‖x z‖ ^ 2 := by
    intro z hz
    rw [k4 z, one_mul]
    have h4 := Nat.ceil_le.1 hn
    have h5 := norm_le_norm_add_norm_sub' z z₀
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  rw [setIntegral_congr_fun measurableSet_ball h3]
  refine setIntegral_le_integral ?_ (ae_of_all _ fun z => by positivity)
  exact (((k1.mul hρ).continuous.pow 2).mul
    (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (.intro k2.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])

/-- A smooth even function that decays exponentially with the rate `ε`. -/
def decayWeight (ε : ℝ) (z : ℂ) : ℝ := Real.exp (-ε * √(1 + ‖z‖ ^ 2))

theorem contDiff_decayWeight : ContDiff ℝ ∞ (decayWeight ε) :=
  (contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)).exp

/-- The weight is `exp (-ε |z|)` up to a bounded factor. -/
theorem decayWeight_bounds (hε : 0 ≤ ε) (z : ℂ) :
    Real.exp (-ε * ‖z‖) ≤ Real.exp ε * decayWeight ε z ∧ decayWeight ε z ≤ Real.exp (-ε * ‖z‖) := by
  have h1 : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [norm_nonneg z]⟩
  have h2 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [decayWeight, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> nlinarith

/-- The weight changes by a bounded factor on balls. -/
theorem decayWeight_le (hε : 0 ≤ ε) {z w : ℂ} (h : ‖w‖ ≤ ‖z‖ + 2) :
    decayWeight ε z ≤ Real.exp (3 * ε) * decayWeight ε w := by
  refine (decayWeight_bounds hε z).2.trans ?_
  have h1 := (decayWeight_bounds hε w).1
  have h2 : Real.exp (-ε * ‖z‖) ≤ Real.exp (2 * ε) * Real.exp (-ε * ‖w‖) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h3 : Real.exp (3 * ε) = Real.exp (2 * ε) * Real.exp ε := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

/-- The inverse of the weight plus a constant has a small logarithmic derivative. -/
theorem norm_wirtinger_decayWeight_le (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) :
    ‖wirtinger (fun w => (((decayWeight ε w + δ)⁻¹ : ℝ) : ℂ)) z‖ ≤ ε * (decayWeight ε z + δ)⁻¹ := by
  have h0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 := ((((((hasDerivAt_id (‖z‖ ^ 2)).const_add 1).sqrt h0.ne').const_mul
    (-ε)).exp.add_const δ).fun_inv (by positivity)).hasDerivWithinAt (s := Set.Ici 0)
  have h2 := (wirtinger_comp_norm_sq h1).2.1
  simp only [id_eq] at h2
  have h3 : 0 < decayWeight ε z := Real.exp_pos _
  simp only [decayWeight] at h3 ⊢
  rw [h2]
  generalize hE : Real.exp (-ε * √(1 + ‖z‖ ^ 2)) = E at *
  have h4 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h5 : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 h0
  generalize √(1 + ‖z‖ ^ 2) = t at *
  have h6 : -(E * (-ε * (1 / (2 * t)))) / (E + δ) ^ 2 =
      ε * (E + δ)⁻¹ * (E / (2 * t * (E + δ))) := by
    field_simp
  rw [norm_mul, norm_conj, norm_real, h6, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h4 h3.le, mul_nonneg h5.le hδ, mul_nonneg h5.le h3.le]

/-- Families that decay at twice the rate are bounded in square mean with the inverse weight. -/
theorem exists_integral_decayWeight_le {ι : Type*} {g : ι → ℂ → EuclideanSpace ℂ (Fin 2)} {c : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hεc : 2 * ε ≤ c)
    (hg : IsDominated (fun z => Real.exp (-c * ‖z‖)) g) : ∃ M : ℝ, ∀ i,
      (Integrable fun z => (decayWeight ε z)⁻¹ ^ 2 * ‖g i z‖ ^ 2) ∧
        ∫ z, (decayWeight ε z)⁻¹ ^ 2 * ‖g i z‖ ^ 2 ≤ M := by
  obtain ⟨K, hK⟩ := hg.2 0
  have i1 := (AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc).const_mul
    ((Real.exp ε * K) ^ 2)
  have h3 : ∀ i z, (decayWeight ε z)⁻¹ ^ 2 * ‖g i z‖ ^ 2 ≤
      (Real.exp ε * K) ^ 2 * Real.exp (-c * ‖z‖) := fun i z => by
    have h3 := hK i z
    rw [norm_iteratedFDeriv_zero] at h3
    have h4 := (decayWeight_bounds hε z).1
    have h5 : 0 < decayWeight ε z := Real.exp_pos _
    have h6 : 0 ≤ K * Real.exp (-c * ‖z‖) := (norm_nonneg _).trans h3
    have h7 : (decayWeight ε z)⁻¹ * ‖g i z‖ ≤
        Real.exp ε * K * Real.exp (-c * ‖z‖ + ε * ‖z‖) := by
      rw [inv_mul_le_iff₀ h5]
      calc ‖g i z‖ ≤ K * Real.exp (-c * ‖z‖) := h3
        _ = Real.exp (-ε * ‖z‖) * (K * Real.exp (-c * ‖z‖) * Real.exp (ε * ‖z‖)) := by
          rw [mul_left_comm, ← Real.exp_add]
          simp
        _ ≤ Real.exp ε * decayWeight ε z * (K * Real.exp (-c * ‖z‖) * Real.exp (ε * ‖z‖)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by
          rw [Real.exp_add]
          ring
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) h7 2).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    push_cast
    nlinarith [norm_nonneg z]
  refine ⟨_, fun i => ⟨i1.mono' ?_ (ae_of_all _ fun z => ?_), integral_mono_of_nonneg
    (ae_of_all _ fun z => by positivity) i1 (ae_of_all _ (h3 i))⟩⟩
  · exact (((contDiff_decayWeight.continuous.inv₀ fun z => (Real.exp_pos _).ne').pow 2).mul
      ((hg.1 i).continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact h3 i z

/-- **Decay in square mean** of functions with a parity whose image under the linearised equation
decays. -/
theorem setIntegral_norm_sq_le (hC : 0 ≤ C)
    (hle : ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      (∀ z, x (-z) = s • x z) → ∫ z, ‖x z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ q α x z‖ ^ 2)
    (hε0 : 0 ≤ ε) (hε : 32 * C * ε ^ 2 ≤ 1)
    (hx : ContDiff ℝ ∞ x) (hx2 : MemLp x 2) (hxs : ∀ z, x (-z) = s • x z)
    (hL : Continuous (linearised κ q α x))
    (hi : Integrable fun z => (decayWeight ε z)⁻¹ ^ 2 * ‖linearised κ q α x z‖ ^ 2) (z₀ : ℂ) :
    ∫ z in Metric.ball z₀ 2, ‖x z‖ ^ 2 ≤ (Real.exp (3 * ε) + 1) ^ 2 *
      (4 * C * ∫ z, (decayWeight ε z)⁻¹ ^ 2 * ‖linearised κ q α x z‖ ^ 2) *
        decayWeight ε z₀ ^ 2 := by
  have h0 : ∀ z, 0 < decayWeight ε z := fun z => Real.exp_pos _
  set δ := decayWeight ε z₀
  have hδ : 0 < δ := h0 z₀
  have hρ : ContDiff ℝ ∞ fun z => (decayWeight ε z + δ)⁻¹ :=
    (contDiff_decayWeight.add contDiff_const).inv fun z => (add_pos (h0 z) hδ).ne'
  have h1 : ∀ z, (decayWeight ε z + δ)⁻¹ ^ 2 * ‖linearised κ q α x z‖ ^ 2 ≤
      (decayWeight ε z)⁻¹ ^ 2 * ‖linearised κ q α x z‖ ^ 2 := fun z => by
    have := h0 z
    gcongr
    linarith
  have h2 : Integrable fun z => (decayWeight ε z + δ)⁻¹ ^ 2 * ‖linearised κ q α x z‖ ^ 2 :=
    hi.mono' ((hρ.continuous.pow 2).mul (hL.norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact h1 z)
  have h3 := setIntegral_weight_le (B := δ⁻¹) hC hle hρ (fun z => by simp [decayWeight])
    (fun z => by have := h0 z; positivity) (fun z => by
      have := h0 z
      gcongr
      linarith) (norm_wirtinger_decayWeight_le hε0 hδ.le) hε hx hx2 hxs h2 z₀ 2
  have h4 : ∀ z ∈ Metric.ball z₀ 2, ‖x z‖ ^ 2 ≤ (Real.exp (3 * ε) + 1) ^ 2 * δ ^ 2 *
      ((decayWeight ε z + δ)⁻¹ ^ 2 * ‖x z‖ ^ 2) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h5 := decayWeight_le hε0 (z := z) (w := z₀) (by
      linarith [norm_le_norm_add_norm_sub z z₀])
    have h6 := h0 z
    have h7 : 1 ≤ (Real.exp (3 * ε) + 1) * δ * (decayWeight ε z + δ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    calc ‖x z‖ ^ 2 = 1 ^ 2 * ‖x z‖ ^ 2 := by ring
      _ ≤ ((Real.exp (3 * ε) + 1) * δ * (decayWeight ε z + δ)⁻¹) ^ 2 * ‖x z‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h5 : IntegrableOn (fun z => (decayWeight ε z + δ)⁻¹ ^ 2 * ‖x z‖ ^ 2) (Metric.ball z₀ 2) :=
    ((hρ.continuous.pow 2).mul (hx.continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ 2) |>.mono_set Metric.ball_subset_closedBall
  have h6 : IntegrableOn (fun z => ‖x z‖ ^ 2) (Metric.ball z₀ 2) :=
    (hx.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ 2) |>.mono_set Metric.ball_subset_closedBall
  have h7 := setIntegral_mono_on h6 (h5.const_mul _) measurableSet_ball h4
  rw [integral_const_mul] at h7
  have h8 := mul_le_mul_of_nonneg_left (integral_mono h2 hi h1) (mul_nonneg four_pos.le hC)
  have h9 := mul_le_mul_of_nonneg_left (h3.trans h8)
    (show 0 ≤ (Real.exp (3 * ε) + 1) ^ 2 * δ ^ 2 by positivity)
  linarith

/-- **A function with a parity vanishes** if its image under the linearised equation does. -/
theorem eq_zero_of_linearised_eq_zero_of_parity (hC : 0 ≤ C)
    (hle : ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      (∀ z, x (-z) = s • x z) → ∫ z, ‖x z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ q α x z‖ ^ 2)
    (hx : ContDiff ℝ ∞ x) (hx2 : MemLp x 2) (hxs : ∀ z, x (-z) = s • x z)
    (h : ∀ z, linearised κ q α x z = 0) (z : ℂ) : x z = 0 := by
  have h1 := setIntegral_norm_sq_le hC hle le_rfl (by simp) hx hx2 hxs
    (by simpa only [funext h] using continuous_const) (by simp [h]) z
  simp only [h, norm_zero, zero_pow two_ne_zero, mul_zero, integral_zero, zero_mul] at h1
  have h2 : IntegrableOn (fun z => ‖x z‖ ^ 2) (Metric.ball z 2) :=
    (hx.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall z 2) |>.mono_set Metric.ball_subset_closedBall
  have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => by positivity) h2).1
    (h1.antisymm (integral_nonneg fun z => by positivity))
  have h4 := Measure.eqOn_open_of_ae_eq h3 Metric.isOpen_ball
    (hx.continuous.norm.pow 2).continuousOn continuousOn_const (Metric.mem_ball_self two_pos)
  simpa using h4

/-- **All derivatives** of the solutions of the linearised equation decay if those of the right hand
sides do and the solutions decay in square mean. -/
theorem isDominated_of_linearised {ι : Type*} (hε : 0 ≤ ε)
    (hq : IsDominated (fun _ => 1) fun _ : Unit => q)
    (hα : IsDominated (fun _ => 1) fun _ : Unit => α) {x f : ι → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hf : IsDominated (decayWeight ε) f) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (h : ∀ i z, linearised κ q α (x i) z = f i z)
    (hL : ∀ i z, ∫ w in Metric.ball z 2, ‖x i w‖ ^ 2 ≤ C * decayWeight ε z ^ 2) :
    IsDominated (decayWeight ε) x := by
  have hA : IsDominated (fun _ => 1) fun (_ : Unit) z => pairMatrix
      ![![0, -(I * √(2 * κ) * conj (α z))], ![I * √(2 * κ) * α z, I * q z]] := by
    have h1 (M : ℂ →ₗ[ℝ] Fin 2 → Fin 2 → ℂ) {u : ℂ → ℂ}
        (hu : IsDominated (fun _ => 1) fun _ : Unit => u) :
        IsDominated (fun _ => 1) fun (_ : Unit) z => pairMatrix (M (u z)) := by
      let L : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
        { toFun c := pairMatrix (M c)
          map_add' a b := by
            ext p i
            simp [pairMatrix_apply]
            ring
          map_smul' r a := by
            rw [map_smul]
            ext p i
            simp [pairMatrix_apply]
            ring }
      exact hu.clm_comp L.toContinuousLinearMap
    let M₁ : ℂ →ₗ[ℝ] Fin 2 → Fin 2 → ℂ :=
      { toFun a := ![![0, -(I * √(2 * κ) * conj a)], ![I * √(2 * κ) * a, 0]]
        map_add' a b := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring
        map_smul' r a := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring }
    let M₂ : ℂ →ₗ[ℝ] Fin 2 → Fin 2 → ℂ :=
      { toFun a := ![![0, 0], ![0, I * a]]
        map_add' a b := by simp [mul_add]
        map_smul' r a := by simp [mul_left_comm] }
    convert (h1 M₁ hα).add (h1 M₂ hq) using 3 with _ z
    ext p i
    fin_cases i <;> simp [pairMatrix_apply, M₁, M₂]
  refine DiracSystem.isDominated_of_applySystem (μ := volume) basisOneI
    (a := ![ContinuousLinearMap.id ℝ _, pairMatrix ![![-I, 0], ![0, I]]])
    (g := fun i j => if i = j then 1 else 0)
    ⟨Metric.isOpen_ball, fun i => contDiffOn_const, fun i j => contDiffOn_const,
      fun i j z _ p p' => ?_, fun z _ p hp => ?_⟩ (fun z => Real.exp_pos _)
    (K := Real.exp (3 * ε)) (fun z w hw => ?_) hA hf hx (fun i z => ?_) hL
  · fin_cases i <;> fin_cases j <;>
      simp [PiLp.inner_apply, pairMatrix_apply, Complex.inner] <;> ring
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
    exact Finset.sum_pos' (fun i _ => real_inner_self_nonneg) ⟨i, Finset.mem_univ i,
      real_inner_self_pos.2 hi⟩
  · refine decayWeight_le hε ?_
    rw [mem_ball_zero_iff] at hw
    have := norm_sub_le (z + w) w
    rw [add_sub_cancel_right] at this
    linarith
  · have h1 := (hx i).differentiable (by simp) z
    rw [← h]
    ext j
    fin_cases j
    · simp [DiracSystem.applySystem, linearised, pairMatrix_apply, wirtinger, fderiv_coordinate h1]
      ring
    · simp [DiracSystem.applySystem, linearised, dbar, pairMatrix_apply, wirtingerBar,
        fderiv_coordinate h1]
      ring

end SeibergWitten.PlaneVortex
