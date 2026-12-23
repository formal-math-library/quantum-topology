/-
The state integral of the figure-eight knot in two variables.
-/
import Canon.Lemmas.Checks.StateIntegral.FaddeevProduct
import Canon.Lemmas.StatementNotions.StateIntegral.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The state integral of the figure-eight knot in two variables

The integral over the logarithmic shapes of the two tetrahedra of the figure-eight knot converges
absolutely on the planes of angle structures and on no others.  The integral over the second shape
is a Fourier transform of the quantum dilogarithm, which leaves the integral of
`Φ_b(x)² exp (-πi x² + 2πl x)` along a line.

## Main results

* `StatementNotions.StateIntegral.add_lt_of_integrable` and
  `StatementNotions.StateIntegral.integrable_pairIntegrand`: absolute convergence.
* `StatementNotions.StateIntegral.integral_pairIntegrand`: one variable less.
-/

open MeasureTheory Filter Topology AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ}

/-- The inversion relation in the strip. -/
theorem faddeevPhiC_mul_neg_strip (hb : 0 < b.re) {z : ℂ} (hz : |z.im| < width b / 2) :
    Complex.faddeevPhiC b z * Complex.faddeevPhiC b (-z) =
      Complex.exp (π * Complex.I * z ^ 2 + π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12) := by
  obtain ⟨h0, hd⟩ := isHeight_default hb
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb hz,
    faddeevPhiC_eq_exp_faddeevPhiLog hb (z := -z) (by simpa using hz), ← Complex.exp_add,
    ← logPhi_sub_neg hb hd h0 hz, sub_eq_add_neg]
  congr 2
  simp only [faddeevPhiLog_eq_logPhi, logPhi]
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [kernel, Complex.ofReal_neg]
  set c : ℝ := (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹
  rw [show -(t : ℂ) + c * Complex.I = -((t : ℂ) + -c * Complex.I) by ring]
  simp only [mul_neg, neg_mul, neg_neg, neg_div, Complex.sinh_neg, div_neg]

/-- On a line in the strip the logarithm tends to `0` on the left. -/
theorem tendsto_faddeevPhiLog_atBot (hb : 0 < b.re) {e : ℂ} (he : |e.im| < width b / 2) :
    Tendsto (fun t : ℝ => Complex.faddeevPhiLog b (t + e)) atBot (𝓝 0) := by
  obtain ⟨C, c, hc, hC⟩ := Checks.FaddeevProduct.exists_norm_log_le hb he
  refine squeeze_zero_norm (fun t => hC (t + e) (by simp)) ?_
  have h : Tendsto (fun t : ℝ => 2 * ((t : ℂ) + e).re * c) atBot atBot := by
    simp only [Complex.add_re, Complex.ofReal_re]
    exact ((tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot two_pos).atBot_mul_const hc
  simpa using (Real.tendsto_exp_atBot.comp h).const_mul C

/-- Below the poles the quantum dilogarithm tends to `1` on the left. -/
theorem tendsto_faddeevPhiC_atBot (hb : 0 < b.re) {e : ℂ} (he : e.im < width b / 2) :
    Tendsto (fun t : ℝ => Complex.faddeevPhiC b (t + e)) atBot (𝓝 1) := by
  rcases le_or_gt 0 e.im with h0 | h0
  · have he' : |e.im| < width b / 2 := by rwa [abs_of_nonneg h0]
    have h := (Complex.continuous_exp.tendsto 0).comp (tendsto_faddeevPhiLog_atBot hb he')
    rw [Complex.exp_zero] at h
    exact h.congr fun t => (faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using he')).symm
  obtain ⟨hp, hle, -, hlog⟩ := faddeevPeriod_spec hb
  set β := Complex.faddeevPeriod b with hβ
  set n : ℕ := ⌊|e.im| / β.re⌋₊ with hn
  have hfun : ∀ t : ℝ, Complex.faddeevPhiC b (t + e) =
      Complex.exp (Complex.faddeevPhiLog b (t + (e + n * β * Complex.I))) *
        ∏ j ∈ Finset.range n,
          (1 + Complex.exp (2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I))) :=
    fun t => by
      have him : ((t : ℂ) + e).im = e.im := by simp
      simp only [Complex.faddeevPhiC, if_neg hb.le.not_gt, if_neg hb.not_ge, ← hβ, him,
        if_neg h0.not_ge, ← hn, add_assoc]
  have hstrip : |(e + n * β * Complex.I).im| < width b / 2 := by
    have h1 : (n : ℝ) * β.re ≤ |e.im| := (le_div_iff₀ hp).1 (Nat.floor_le (by positivity))
    have h2 : |e.im| < (n + 1) * β.re := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one _)
    have h3 : (e + n * β * Complex.I).im = e.im + n * β.re := by simp
    rw [abs_of_neg h0] at h1 h2
    rw [h3, abs_lt]
    constructor <;> linarith
  have hprod : Tendsto (fun t : ℝ => ∏ j ∈ Finset.range n,
      (1 + Complex.exp (2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I)))) atBot (𝓝 1) := by
    have hj : ∀ j ∈ Finset.range n, Tendsto (fun t : ℝ =>
        1 + Complex.exp (2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I))) atBot (𝓝 1) := by
      intro j _
      have h1 : Tendsto (fun t : ℝ =>
          Complex.exp (2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I))) atBot (𝓝 0) := by
        refine Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 ?_)
        have h2 : ∀ t : ℝ, (2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I)).re =
            (2 * π * β.re) * t + (2 * π * β * (e + (j + 1 / 2) * β * Complex.I)).re := fun t => by
          rw [show 2 * π * β * (t + e + (j + 1 / 2) * β * Complex.I) = ((2 * π * t : ℝ) : ℂ) * β +
            2 * π * β * (e + (j + 1 / 2) * β * Complex.I) by push_cast; ring, Complex.add_re,
            Complex.re_ofReal_mul]
          ring
        exact ((tendsto_id.const_mul_atBot (by positivity)).atBot_add tendsto_const_nhds).congr
          fun t => (h2 t).symm
      simpa using h1.const_add 1
    simpa using tendsto_finsetProd (Finset.range n) hj
  have h := ((Complex.continuous_exp.tendsto 0).comp
    (tendsto_faddeevPhiLog_atBot hb hstrip)).mul hprod
  rw [Complex.exp_zero, one_mul] at h
  exact h.congr fun t => (hfun t).symm

/-- The quantum dilogarithm has no zero in the strip. -/
theorem faddeevPhiC_ne_zero_strip (hb : 0 < b.re) {z : ℂ} (hz : |z.im| < width b / 2) :
    Complex.faddeevPhiC b z ≠ 0 := by
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb hz]
  exact Complex.exp_ne_zero _

/-- The integral over the second variable. -/
theorem integral_faddeevPhiC_mul_gaussian (hb : 0 < b.re) {z : ℂ} {η : ℝ} (hz : 0 < z.im)
    (hη : 0 < η) (h : z.im + η < width b / 2) :
    ∫ t : ℝ, Complex.faddeevPhiC b (centre b - (t + η * Complex.I)) *
        Complex.exp (-(π * Complex.I * ((z + (t + η * Complex.I)) ^ 2 -
          2 * centre b * (z + (t + η * Complex.I))))) =
      Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + centre b ^ 2)) *
        (Complex.faddeevPhiC b (centre b - z) *
          Complex.exp (-(π * Complex.I * (z ^ 2 - 2 * centre b * z)))) := by
  have him : (η * Complex.I - centre b).im = η - width b / 2 := by
    rw [Complex.sub_im, centre_im]; simp
  have hs : |(η * Complex.I - centre b).im| < width b / 2 := by
    rw [him, abs_lt]; constructor <;> linarith
  have key := integral_exp_div_faddeevPhiC hb (e := η * Complex.I - centre b) (M := z) hs hz
    (by rw [him]; linarith)
  have hfun : ∀ t : ℝ, Complex.faddeevPhiC b (centre b - (t + η * Complex.I)) *
        Complex.exp (-(π * Complex.I * ((z + (t + η * Complex.I)) ^ 2 -
          2 * centre b * (z + (t + η * Complex.I))))) =
      Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 12 + centre b ^ 2 - z ^ 2 +
        2 * centre b * z - 2 * z * (η * Complex.I))) *
        (Complex.exp (-(2 * π * Complex.I * z * t)) /
          Complex.faddeevPhiC b (t + (η * Complex.I - centre b))) := fun t => by
    have h1 := faddeevPhiC_mul_neg_strip hb (z := t + (η * Complex.I - centre b))
      (by simpa using hs)
    rw [show -((t : ℂ) + (η * Complex.I - centre b)) = centre b - (t + η * Complex.I) by ring] at h1
    have h2 : Complex.faddeevPhiC b (t + (η * Complex.I - centre b)) ≠ 0 :=
      faddeevPhiC_ne_zero_strip hb (by simpa using hs)
    rw [eq_div_of_mul_eq h2 ((mul_comm _ _).trans h1), div_mul_eq_mul_div, ← Complex.exp_add,
      mul_div_assoc', ← Complex.exp_add]
    congr 2
    ring
  have hexp : Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 12 + centre b ^ 2 - z ^ 2 +
        2 * centre b * z - 2 * z * (η * Complex.I))) *
      Complex.exp (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹ + 3) / 12) *
        Complex.exp (2 * π * Complex.I * z * (η * Complex.I - centre b + centre b)) =
      Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + centre b ^ 2)) *
        Complex.exp (-(π * Complex.I * (z ^ 2 - 2 * centre b * z))) := by
    simp only [← Complex.exp_add]
    congr 1
    ring
  rw [integral_congr_ae (Eventually.of_forall hfun), integral_const_mul, key,
    show -z + centre b = centre b - z by ring]
  linear_combination Complex.faddeevPhiC b (centre b - z) * hexp

/-- The integrand in two variables, with a linear factor in the first one. -/
def pairIntegrand (b l z w : ℂ) : ℂ :=
  Complex.faddeevPhiC b (centre b - z) * Complex.exp (-(2 * π * l * z)) *
    (Complex.faddeevPhiC b (centre b - w) *
      Complex.exp (-(π * Complex.I * ((z + w) ^ 2 - 2 * centre b * (z + w)))))

/-- The norm of the Gaussian factor. -/
theorem norm_gaussian (c s : ℂ) : ‖Complex.exp (-(π * Complex.I * (s ^ 2 - 2 * c * s)))‖ =
    Real.exp (2 * π * (s.re * (s.im - c.im) - c.re * s.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]
  ring

/-- A function that stays away from `0` towards one end is not integrable. -/
theorem not_integrable_of_atTop {f : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) (h : ∀ᶠ t in atTop, ε ≤ ‖f t‖) :
    ¬ Integrable f := fun hf => by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  exact (hf.measure_norm_ge_lt_top hε).ne (measure_mono_top (s₁ := Set.Ici T)
    (fun t ht => hT t ht) Real.volume_Ici)

/-- Where the integral converges absolutely the heights are those of an angle structure.  This
excludes the parameters with negative real part. -/
theorem add_lt_of_integrable (hb : b.re ≠ 0) {l : ℂ} {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : Integrable fun p : ℝ × ℝ => pairIntegrand b l (p.1 + η * Complex.I)
      (p.2 + θ * Complex.I)) : η + θ < width b / 2 := by
  by_contra! hlt
  have hlim : ∀ y : ℝ, 0 < y → Tendsto (fun t : ℝ =>
      Complex.faddeevPhiC b (t + (centre b - y * Complex.I))) atBot (𝓝 1) := fun y hy => by
    have him : (centre b - y * Complex.I).im = width b / 2 - y := by
      rw [Complex.sub_im, centre_im]; simp
    rcases lt_or_gt_of_ne hb with h1 | h1
    · have h2 : 0 < (-b).re := by simpa using h1
      have h3 : width (-b) = -width b := by simp [width]; ring
      have h4 : Complex.faddeevPhiC b = Complex.faddeevPhiC (-b) := funext fun z => by
        simp only [Complex.faddeevPhiC, if_pos h1, if_neg h2.not_gt]
      have h5 := width_pos h2
      exact h4 ▸ tendsto_faddeevPhiC_atBot h2 (by rw [him]; linarith)
    · exact tendsto_faddeevPhiC_atBot h1 (by rw [him]; linarith)
  have hright : ∀ y : ℝ, 0 < y → ∀ᶠ t : ℝ in atTop,
      (1 / 2 : ℝ) ≤ ‖Complex.faddeevPhiC b (centre b - (t + y * Complex.I))‖ := fun y hy => by
    have h1 := (hlim y hy).norm.comp tendsto_neg_atTop_atBot
    rw [norm_one] at h1
    filter_upwards [h1.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    rwa [Function.comp_apply, Complex.ofReal_neg, show -(t : ℂ) + (centre b - y * Complex.I) =
      centre b - (t + y * Complex.I) by ring] at ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hright η hη)
  obtain ⟨t, ht, hint⟩ : ∃ t : ℝ, T ≤ t ∧ Integrable fun s : ℝ =>
      pairIntegrand b l (t + η * Complex.I) (s + θ * Complex.I) := by
    have hpos : (volume.restrict (Set.Ici T)) ≠ 0 := by
      simp [Measure.restrict_eq_zero]
    obtain ⟨t, h1, h2⟩ := @Filter.Eventually.exists _ _ _ (ae_neBot.2 hpos)
      ((ae_restrict_mem measurableSet_Ici).and (ae_restrict_of_ae h.prod_right_ae))
    exact ⟨t, h1, h2⟩
  set ε : ℝ := 1 / 2 * Real.exp (-(2 * π * (l * (t + η * Complex.I)).re)) *
    (1 / 2 * Real.exp (-(2 * π * (centre b).re * (η + θ)))) with hε
  refine not_integrable_of_atTop (ε := ε) (by positivity) ?_ hint
  filter_upwards [hright θ hθ, eventually_ge_atTop (-t)] with s h1 h2
  have h3 : ‖Complex.exp (-(2 * π * l * (t + η * Complex.I)))‖ =
      Real.exp (-(2 * π * (l * (t + η * Complex.I)).re)) := by
    rw [Complex.norm_exp, Complex.neg_re, mul_assoc, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
  have h4 : ((t : ℂ) + η * Complex.I + (s + θ * Complex.I)).re = t + s ∧
      ((t : ℂ) + η * Complex.I + (s + θ * Complex.I)).im = η + θ := by simp
  simp only [pairIntegrand, norm_mul, norm_gaussian, h3, h4.1, h4.2, centre_im]
  rw [hε]
  gcongr
  · exact hT t ht
  · nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ t + s by linarith) (sub_nonneg.2 hlt)]

/-- The quantum dilogarithm along a line in the strip, times an exponential that decays faster than
it grows. -/
theorem exists_norm_faddeevPhiC_mul_exp_le (hb : 0 < b.re) {η m k : ℝ} (hη : 0 < η)
    (hη' : η < width b / 2) (hk : k ≤ -m) (hk' : m ≤ width b / 2 - η + k) :
    ∃ K : ℝ, ∀ t : ℝ,
      ‖Complex.faddeevPhiC b (centre b - (t + η * Complex.I))‖ * Real.exp (2 * π * (k * t)) ≤
        K * Real.exp (-(2 * π * m) * |t|) := by
  obtain ⟨h0, hd⟩ := isHeight_default hb
  obtain ⟨C, hC⟩ := exists_abs_re_logPhi_add_le hb hd h0 (Y := width b / 2 - η) (by linarith)
  refine ⟨Real.exp (C + 2 * π * (|(centre b).re| * (width b / 2 - η))), fun t => ?_⟩
  have him : (centre b - (t + η * Complex.I)).im = width b / 2 - η := by
    rw [Complex.sub_im, centre_im]; simp
  have hre : (centre b - (t + η * Complex.I)).re = (centre b).re - t := by simp
  have habs : |(centre b - (t + η * Complex.I)).im| = width b / 2 - η := by
    rw [him, abs_of_pos (by linarith)]
  have h1 := (abs_le.1 (hC _ habs.le)).2
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by rw [habs]; linarith), Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add, faddeevPhiLog_eq_logPhi]
  refine Real.exp_le_exp.2 ?_
  rw [him, hre] at h1
  have h2 : max (-t) 0 * (width b / 2 - η) ≤
      (max ((centre b).re - t) 0 + |(centre b).re|) * (width b / 2 - η) := by
    refine mul_le_mul_of_nonneg_right (max_le ?_ (by positivity)) (by linarith)
    linarith [neg_abs_le (centre b).re, le_max_left ((centre b).re - t) 0]
  have h3 : k * t - max (-t) 0 * (width b / 2 - η) ≤ -m * |t| := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, max_eq_left (by linarith)]
      nlinarith
    · rw [abs_of_nonneg ht, max_eq_right (by linarith)]
      nlinarith
  nlinarith [Real.pi_pos]

/-- On a line in the strip the quantum dilogarithm is continuous. -/
theorem continuous_faddeevPhiC_line (hb : 0 < b.re) {η : ℝ} (hη : 0 < η) (hη' : η < width b) :
    Continuous fun t : ℝ => Complex.faddeevPhiC b (centre b - (t + η * Complex.I)) := by
  have him : |(centre b - η * Complex.I).im| < width b / 2 := by
    rw [Complex.sub_im, centre_im, abs_lt]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    constructor <;> linarith
  refine ((continuous_faddeevPhiLog_line hb him).comp continuous_neg).cexp.congr fun t => ?_
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using him)]
  simp only [Function.comp_apply]
  congr 2
  push_cast
  ring

/-- **Absolute convergence** on the planes of angle structures. -/
theorem integrable_pairIntegrand (hb : 0 < b.re) {l : ℂ} {η θ : ℝ} (hη : 0 < η) (hl : l.re < θ)
    (h : η + θ < width b / 2) (hl' : η + θ - l.re < width b / 2) (hθ : 0 < θ) :
    Integrable fun p : ℝ × ℝ => pairIntegrand b l (p.1 + η * Complex.I)
      (p.2 + θ * Complex.I) := by
  set m := min (min η (θ - l.re)) (min (width b / 2 - η - θ) (width b / 2 - η - θ + l.re)) with hm
  have hm0 : 0 < m := lt_min (lt_min hη (by linarith)) (lt_min (by linarith) (by linarith))
  have h1 : m ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ θ - l.re := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : m ≤ width b / 2 - η - θ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : m ≤ width b / 2 - η - θ + l.re := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, hK⟩ := exists_norm_faddeevPhiC_mul_exp_le hb (η := η) (m := m)
    (k := η + θ - width b / 2 - l.re) hη (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL⟩ := exists_norm_faddeevPhiC_mul_exp_le hb (η := θ) (m := m)
    (k := η + θ - width b / 2) hθ (by linarith) (by linarith) (by linarith)
  have hd := _root_.StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * m) (by positivity)
  refine (((hd.const_mul K).mul_prod (hd.const_mul L)).const_mul
    (Real.exp (2 * π * (l.im * η - (centre b).re * (η + θ))))).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
  · unfold pairIntegrand
    exact (((continuous_faddeevPhiC_line hb hη (by linarith)).comp continuous_fst).mul
      (by fun_prop)).mul (((continuous_faddeevPhiC_line hb hθ (by linarith)).comp
        continuous_snd).mul (by fun_prop))
  · have h5 : ((p.1 : ℂ) + η * Complex.I + (p.2 + θ * Complex.I)).re = p.1 + p.2 ∧
        ((p.1 : ℂ) + η * Complex.I + (p.2 + θ * Complex.I)).im = η + θ := by simp
    have h6 : ‖Complex.exp (-(2 * π * l * (p.1 + η * Complex.I)))‖ =
        Real.exp (-(2 * π * (l.re * p.1 - l.im * η))) := by
      rw [Complex.norm_exp]
      congr 1
      simp
      ring
    simp only [pairIntegrand, norm_mul, norm_gaussian, h5.1, h5.2, centre_im, h6]
    have h7 : Real.exp (-(2 * π * (l.re * p.1 - l.im * η))) *
          Real.exp (2 * π * ((p.1 + p.2) * (η + θ - width b / 2) - (centre b).re * (η + θ))) =
        Real.exp (2 * π * (l.im * η - (centre b).re * (η + θ))) *
          (Real.exp (2 * π * ((η + θ - width b / 2 - l.re) * p.1)) *
            Real.exp (2 * π * ((η + θ - width b / 2) * p.2))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h8 := mul_le_mul (hK p.1) (hL p.2) (by positivity)
      ((by positivity : (0 : ℝ) ≤ _).trans (hK p.1))
    have h9 := mul_le_mul_of_nonneg_left h8
      (Real.exp_pos (2 * π * (l.im * η - (centre b).re * (η + θ)))).le
    refine (le_of_eq ?_).trans h9
    linear_combination (‖Complex.faddeevPhiC b (centre b - (p.1 + η * Complex.I))‖ *
      ‖Complex.faddeevPhiC b (centre b - (p.2 + θ * Complex.I))‖) * h7

/-- The integrand in one variable. -/
def lineIntegrand (b l x : ℂ) : ℂ :=
  Complex.faddeevPhiC b x ^ 2 * Complex.exp (-(π * Complex.I * x ^ 2) + 2 * π * l * x)

/-- Where the integral in one variable converges absolutely the linear factor is small. -/
theorem abs_re_lt_of_integrable (hb : 0 < b.re) {l : ℂ} {y : ℝ} (hy : 0 < y)
    (hy' : y < width b / 2) (h : Integrable fun t : ℝ => lineIntegrand b l (t + y * Complex.I)) :
    |l.re| < y := by
  have hre : ∀ t : ℝ, (-(π * Complex.I * (t + y * Complex.I) ^ 2) +
      2 * π * l * (t + y * Complex.I)).re = 2 * π * (t * (y + l.re)) - 2 * π * (y * l.im) :=
    fun t => by simp [sq]; ring
  have hleft : ∀ e : ℂ, e.im < width b / 2 → ∀ᶠ t : ℝ in atTop,
      (1 / 2 : ℝ) ≤ ‖Complex.faddeevPhiC b (-t + e)‖ ∧ ‖Complex.faddeevPhiC b (-t + e)‖ ≤ 2 :=
    fun e he => by
      have h1 := (tendsto_faddeevPhiC_atBot hb he).norm.comp tendsto_neg_atTop_atBot
      rw [norm_one] at h1
      filter_upwards [h1.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
        h1.eventually_le_const (by norm_num : (1 : ℝ) < 2)] with t h2 h3
      simp only [Function.comp_apply, Complex.ofReal_neg] at h2 h3
      exact ⟨h2, h3⟩
  rw [abs_lt]
  constructor
  · by_contra! hl
    refine not_integrable_of_atTop (f := fun t : ℝ => lineIntegrand b l ((-t : ℝ) + y * Complex.I))
      (ε := (1 / 2) ^ 2 * Real.exp (-(2 * π * (y * l.im)))) (by positivity) ?_ h.comp_neg
    filter_upwards [hleft (y * Complex.I) (by simpa using hy'), eventually_ge_atTop 0] with t h1 ht
    rw [lineIntegrand, norm_mul, norm_pow, Complex.norm_exp, hre, Complex.ofReal_neg]
    gcongr
    · exact h1.1
    · nlinarith [Real.pi_pos, mul_nonneg ht (show 0 ≤ -(y + l.re) by linarith)]
  · by_contra! hl
    set k : ℝ := (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12).re with hk
    refine not_integrable_of_atTop (ε := (1 / 2 * Real.exp k) ^ 2 *
      Real.exp (-(2 * π * (y * l.im)))) (by positivity) ?_ h
    filter_upwards [hleft (-(y * Complex.I)) (by simp; linarith [width_pos hb]),
      eventually_ge_atTop 0] with t h1 ht
    have hz : |((t : ℂ) + y * Complex.I).im| < width b / 2 := by
      simpa [abs_of_pos hy] using hy'
    have h2 := congrArg norm (faddeevPhiC_mul_neg_strip hb hz)
    have h3 : (π * Complex.I * ((t : ℂ) + y * Complex.I) ^ 2).re = -(2 * π * (t * y)) := by
      simp [sq]; ring
    rw [norm_mul, Complex.norm_exp, Complex.add_re, h3, ← hk, neg_add] at h2
    have h4 : 1 / 2 * Real.exp (-(2 * π * (t * y)) + k) ≤
        ‖Complex.faddeevPhiC b (t + y * Complex.I)‖ := by
      rw [← h2]
      nlinarith [h1.2, norm_nonneg (Complex.faddeevPhiC b (t + y * Complex.I))]
    rw [lineIntegrand, norm_mul, norm_pow, Complex.norm_exp, hre]
    calc (1 / 2 * Real.exp k) ^ 2 * Real.exp (-(2 * π * (y * l.im)))
        ≤ (1 / 2 * Real.exp (-(2 * π * (t * y)) + k)) ^ 2 *
            Real.exp (2 * π * (t * (y + l.re)) - 2 * π * (y * l.im)) := by
          simp only [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          push_cast
          nlinarith [Real.pi_pos, mul_nonneg ht (sub_nonneg.2 hl)]
      _ ≤ _ := by gcongr

/-- The constant that the integral over the second variable leaves. -/
def pairFactor (b l : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + 2 * centre b ^ 2) -
    2 * π * l * centre b)

/-- **One variable less.**  Where the integral in two variables converges absolutely it is an
integral in one variable, which converges absolutely too. -/
theorem integral_pairIntegrand (hb : 0 < b.re) {l : ℂ} {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : Integrable fun p : ℝ × ℝ => pairIntegrand b l (p.1 + η * Complex.I)
      (p.2 + θ * Complex.I)) :
    Integrable (fun t : ℝ => lineIntegrand b l (t + (width b / 2 - η : ℝ) * Complex.I)) ∧
      ∫ p : ℝ × ℝ, pairIntegrand b l (p.1 + η * Complex.I) (p.2 + θ * Complex.I) =
        pairFactor b l *
          ∫ t : ℝ, lineIntegrand b l (t + (width b / 2 - η : ℝ) * Complex.I) := by
  have hlt := add_lt_of_integrable hb.ne' hη hθ h
  have hin : ∀ t : ℝ, ∫ s : ℝ, pairIntegrand b l (t + η * Complex.I) (s + θ * Complex.I) =
      pairFactor b l *
        lineIntegrand b l (((centre b).re - t : ℝ) + (width b / 2 - η : ℝ) * Complex.I) :=
      fun t => by
    have hc : (((centre b).re - t : ℝ) : ℂ) + (width b / 2 - η : ℝ) * Complex.I =
        centre b - (t + η * Complex.I) := by
      apply Complex.ext <;> simp [centre_im]
    simp only [pairIntegrand]
    rw [integral_const_mul, integral_faddeevPhiC_mul_gaussian hb (by simpa using hη) hθ
      (by simpa using hlt), hc, lineIntegrand, pairFactor]
    set z : ℂ := t + η * Complex.I
    have hexp : Complex.exp (-(2 * π * l * z)) *
        Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + centre b ^ 2)) *
          Complex.exp (-(π * Complex.I * (z ^ 2 - 2 * centre b * z))) =
        Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + 2 * centre b ^ 2) -
          2 * π * l * centre b) * Complex.exp (-(π * Complex.I * (centre b - z) ^ 2) +
            2 * π * l * (centre b - z)) := by
      simp only [← Complex.exp_add]
      congr 1
      ring
    linear_combination Complex.faddeevPhiC b (centre b - z) ^ 2 * hexp
  have hK : pairFactor b l ≠ 0 := Complex.exp_ne_zero _
  have hint := h.integral_prod_left
  simp only [hin] at hint
  refine ⟨?_, ?_⟩
  · have h1 := (hint.const_mul (pairFactor b l)⁻¹).comp_sub_left (centre b).re
    refine h1.congr (Eventually.of_forall fun t => ?_)
    simp only [sub_sub_cancel]
    rw [inv_mul_cancel_left₀ hK]
  · refine (integral_prod _ h).trans ?_
    simp only [hin]
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun t : ℝ => lineIntegrand b l (t + (width b / 2 - η : ℝ) * Complex.I))]

end StatementNotions.StateIntegral

end
