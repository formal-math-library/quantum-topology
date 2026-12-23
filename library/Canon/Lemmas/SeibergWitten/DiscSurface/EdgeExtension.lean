/-
Continuations behind an edge of a page.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.LevelCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.RealExtension
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.DiscSurface.Walls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Behind an edge

A function on the page that is real on the edge is continued into the wall behind the edge. There
the continuation decays like the solutions of the equation of the wall, and it ends at the barrier.

## Main results

* `SeibergWitten.DiscSurface.IsWalled.lineIntegral_le`: the coefficient of a wall is large.
* `SeibergWitten.DiscSurface.exists_extension_behind_edge`: the continuation.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K κ ℓ r : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}

/-- The integral of the coefficient `m` of a wall from the edge on. -/
theorem IsWalled.lineIntegral_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U)
    (hK : 0 < K) (hκ : 0 ≤ κ) (hr : 0 < r) (hℓ : 0 < ℓ) (hUℓ : ∀ z : ℂ, z.re < ℓ → z ∈ U) {z : ℂ}
    (hz : z.re < 0) : ∫ x in 0..z.re, m (x + z.im * I) ≤ K + K ^ 2 + z.re / r ∧
      |∫ x in 0..z.re, fderiv ℝ m (x + z.im * I) I| ≤
        κ * (3 * K ^ 2 - ∫ x in 0..z.re, m (x + z.im * I)) := by
  obtain ⟨hBi, hB⟩ := integral_indicator_le h.measurableSet h.volume_le hK hr zero_le_one
  set β := B.indicator fun _ => (1 : ℝ) with hβ
  have hβ0 (x : ℝ) : 0 ≤ β x := indicator_nonneg (fun _ _ => zero_le_one) x
  replace hB := (integral_le_of_nonpos hz.le le_rfl hBi hβ0 hβ0 fun _ _ => le_rfl).trans hB
  replace hBi : IntervalIntegrable β volume z.re 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz.le]
    exact hBi.mono_set Ioo_subset_Iio_self
  rw [one_mul] at hB
  have hc (x : ℝ) (hx : x ∈ Icc z.re 0) : (x + z.im * I : ℂ) ∈ U := hUℓ _ (by
    simpa using hx.2.trans_lt hℓ)
  have hm : ContinuousOn (fun x : ℝ => m (x + z.im * I)) (Icc z.re 0) :=
    h.contDiffOn_mass.continuousOn.comp (by fun_prop) hc
  have hmi := hm.intervalIntegrable_of_Icc (μ := volume) hz.le
  have hm' : ContinuousOn (fun x : ℝ => fderiv ℝ m (x + z.im * I) I) (Icc z.re 0) :=
    ((h.contDiffOn_mass.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const).comp (by fun_prop) hc
  have hmi' := hm'.intervalIntegrable_of_Icc (μ := volume) hz.le
  have h1 (x : ℝ) (hx : x ∈ Ioo z.re 0) : r⁻¹ - (1 + K) / r * β x ≤ m (x + z.im * I) ∧
      |fderiv ℝ m (x + z.im * I) I| ≤ κ * (m (x + z.im * I) + 3 * K / r * β x) := by
    have hxU := hc x (Ioo_subset_Icc_self hx)
    have hre : (x + z.im * I : ℂ).re = x := by simp
    by_cases hxB : x ∈ B
    · obtain ⟨h1, -, h2, -⟩ := h.layer _ hxU (by rwa [hre])
      rw [hβ, indicator_of_mem hxB]
      have h3 : |m (x + z.im * I)| ≤ m (x + z.im * I) + 2 * (K / r) := by
        have : 0 ≤ K / r := by positivity
        rw [abs_le]
        constructor <;> linarith
      refine ⟨(Eq.le ?_).trans h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ)⟩
      · ring
      · linarith [show 3 * K / r * 1 = K / r + 2 * (K / r) by ring]
    · obtain ⟨h1, -, h2, -⟩ := h.mass _ hxU (by rwa [hre]) (by
        rw [hre]
        exact fun h' => hx.2.not_ge h'.1)
      rw [hβ, indicator_of_notMem hxB]
      simpa using ⟨h1, h2⟩
  have h2 : ∫ x in 0..z.re, m (x + z.im * I) = -∫ x in z.re..0, m (x + z.im * I) :=
    intervalIntegral.integral_symm _ _
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo hz.le
    (intervalIntegrable_const.sub (hBi.const_mul ((1 + K) / r))) hmi fun x hx => (h1 x hx).1
  have h4 := intervalIntegral.integral_mono_on_of_le_Ioo hz.le hmi'.abs
    ((hmi.add (hBi.const_mul (3 * K / r))).const_mul κ) fun x hx => (h1 x hx).2
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hBi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h3
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hmi (hBi.const_mul _),
    intervalIntegral.integral_const_mul] at h4
  constructor
  · have h5 : (1 + K) / r * ∫ x in z.re..0, β x ≤ (1 + K) / r * (K * r) := by gcongr
    have h6 : (1 + K) / r * (K * r) = K + K ^ 2 := by field_simp
    have h7 : (0 - z.re) • r⁻¹ = -(z.re / r) := by
      rw [smul_eq_mul]
      ring
    linarith
  · have h5 : 3 * K / r * ∫ x in z.re..0, β x ≤ 3 * K / r * (K * r) := by gcongr
    have h6 : 3 * K / r * (K * r) = 3 * K ^ 2 := by field_simp
    rw [intervalIntegral.integral_symm, abs_neg]
    refine (intervalIntegral.abs_integral_le_integral_abs hz.le).trans (h4.trans ?_)
    gcongr
    linarith

/-- Integrals of products of functions of the coordinates. -/
private theorem integral_mul_re_im {f e : ℝ → ℝ} (hf : Integrable f) (he : Integrable e) :
    Integrable (fun z : ℂ => f z.re * e z.im) ∧
      ∫ z : ℂ, f z.re * e z.im = (∫ x, f x) * ∫ y, e y := by
  have h1 := volume_preserving_equiv_real_prod
  have h2 := hf.mul_prod he
  exact ⟨(h1.integrable_comp_emb measurableEquivRealProd.measurableEmbedding).2 h2,
    (h1.integral_comp measurableEquivRealProd.measurableEmbedding fun p : ℝ × ℝ =>
      f p.1 * e p.2).trans (integral_prod_mul f e)⟩

/-- The size of the error behind an edge: it is bounded near the edge and near the end `x` of the
wall, and small between them. -/
private def edgeError (r s x : ℝ) : ℝ → ℝ :=
  (Icc 0 s).indicator (fun _ => 1) + (Iic 0).indicator (fun y => Real.exp (1 / r * y)) +
    (Icc (x - r) x).indicator (fun _ => 1)

private theorem le_edgeError (r s x y : ℝ) :
    0 ≤ edgeError r s x y ∧ (y ∈ Icc 0 s → 1 ≤ edgeError r s x y) ∧
      (y ≤ 0 → Real.exp (y / r) + (Icc (x - r) x).indicator (fun _ => 1) y ≤
        edgeError r s x y) := by
  have h1 : 0 ≤ (Icc 0 s).indicator (fun _ => (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : 0 ≤ (Iic 0).indicator (fun y => Real.exp (1 / r * y)) y :=
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have h3 : 0 ≤ (Icc (x - r) x).indicator (fun _ => (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [edgeError, Pi.add_apply]
  refine ⟨by positivity, fun hy => ?_, fun hy => ?_⟩
  · rw [indicator_of_mem hy]
    linarith
  · rw [indicator_of_mem (show y ∈ Iic 0 from hy), one_div_mul_eq_div]
    linarith

private theorem integral_edgeError_le {r s x : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    Integrable (edgeError r s x) ∧ ∫ y, edgeError r s x y ≤ 3 * s := by
  have h1 : Integrable ((Icc 0 s).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h2 : Integrable ((Icc (x - r) x).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h3 : Integrable ((Iic 0).indicator fun y => Real.exp (1 / r * y)) :=
    (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_exp_mul_Iic (by positivity) 0)
  refine ⟨(h1.add h3).add h2, ?_⟩
  rw [edgeError, integral_add' (h1.add h3) h2, integral_add' h1 h3,
    integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, integral_indicator measurableSet_Iic,
    integral_exp_mul_Iic (by positivity)]
  rw [Real.volume_real_Icc_of_le (hr.le.trans hrs), Real.volume_real_Icc_of_le (by linarith)]
  simp
  linarith

private theorem exp_mul_sub_le {k κ a σ ρ : ℝ} (hσ : σ ≤ k + ρ) (hk : 0 ≤ k) (hρ : ρ ≤ 0)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    Real.exp σ * (a - κ * σ) ≤ (a + 2 * κ) * Real.exp k * Real.exp (ρ / 2) := by
  have h1 : -σ ≤ 2 * Real.exp (-σ / 2) := by linarith [Real.add_one_le_exp (-σ / 2)]
  have h2 : Real.exp σ * (κ * -σ) ≤ 2 * κ * Real.exp (σ / 2) := by
    calc _ ≤ Real.exp σ * (κ * (2 * Real.exp (-σ / 2))) := by gcongr
      _ = 2 * κ * (Real.exp σ * Real.exp (-σ / 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp σ ≤ Real.exp k * Real.exp (ρ / 2) := by
    rw [← Real.exp_add]
    gcongr
    linarith
  have h4 : Real.exp (σ / 2) ≤ Real.exp k * Real.exp (ρ / 2) := by
    rw [← Real.exp_add]
    gcongr
    linarith
  calc Real.exp σ * (a - κ * σ) = a * Real.exp σ + Real.exp σ * (κ * -σ) := by ring
    _ ≤ a * (Real.exp k * Real.exp (ρ / 2)) + 2 * κ * (Real.exp k * Real.exp (ρ / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h3 ha)
          (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    _ = _ := by ring

/-- The operator behind an edge, at a product of a function `E` that grows like the wall and a real
function `H`. -/
private theorem norm_operator_le_of_wall {K τ c m E F E₂ b C : ℝ} {M N H H₁ H₂ : ℂ} {S : ℂ →L[ℝ] ℂ}
    (hτ : |τ| = 1) (hM : ‖M - 1‖ ≤ 1 / 8) (hN : ‖N - τ‖ ≤ 1 / 8) (hK : 0 ≤ K)
    (hS : ∀ a, ‖S a - (c * (a - 1 * conj a) - m * I * 1 * conj a)‖ ≤ K * ‖a‖) (hE : 0 ≤ E)
    (hE₂ : |E₂| ≤ E * b) (hH : H.im = 0) (hHC : ‖H‖ ≤ C) (hH₁ : ‖H₁‖ ≤ C) (hH₂ : ‖H₂‖ ≤ C) :
    ‖M * (I * (E • H₁ + (E * m + F) • H) + N * (E • H₂ + E₂ • H) + S (E • H))‖ ≤
      2 * C * (|F| + E * (3 + K + 2 * b)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hHC
  have hM' : ‖M‖ ≤ 9 / 8 := by
    have := norm_le_norm_add_norm_sub' M 1
    rw [norm_one] at this
    linarith
  have hN' : ‖N‖ ≤ 9 / 8 := by
    have := norm_le_norm_add_norm_sub' N τ
    rw [norm_real, Real.norm_eq_abs, hτ] at this
    linarith
  have hHr : conj H = H := conj_eq_iff_im.2 hH
  have h1 := hS (E • H)
  have h2 : I * (E • H₁ + (E * m + F) • H) + N * (E • H₂ + E₂ • H) + S (E • H) =
      E • (I * H₁) + F • (I * H) + N * (E • H₂ + E₂ • H) +
        (S (E • H) - (c * (E • H - 1 * conj (E • H)) - m * I * 1 * conj (E • H))) := by
    simp only [real_smul, map_mul, conj_ofReal, hHr]
    push_cast
    ring
  have hb : 0 ≤ E * b := (abs_nonneg _).trans hE₂
  have h3 : ‖E • (I * H₁)‖ ≤ E * C := by
    rw [norm_smul, norm_mul, norm_I, one_mul, Real.norm_eq_abs, abs_of_nonneg hE]
    gcongr
  have h4 : ‖F • (I * H)‖ ≤ |F| * C := by
    rw [norm_smul, norm_mul, norm_I, one_mul, Real.norm_eq_abs]
    gcongr
  have h5 : ‖N * (E • H₂ + E₂ • H)‖ ≤ 9 / 8 * (E * C + E * b * C) := by
    rw [norm_mul]
    refine mul_le_mul hN' ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hE]
      gcongr
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
  have h6 : K * ‖E • H‖ ≤ K * (E * C) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hE]
    gcongr
  rw [norm_mul, h2]
  have h7 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h3 h4)) h5)) (h1.trans h6))
  refine (mul_le_mul hM' h7 (norm_nonneg _) (by norm_num)).trans ?_
  nlinarith [mul_nonneg hE hC, mul_nonneg (abs_nonneg F) hC, mul_nonneg hb hC,
    mul_nonneg hK (mul_nonneg hE hC)]

private theorem add_sq_le_of_step {C c b d κ ι e e' : ℝ} (hι₀ : 0 ≤ ι) (hι : ι ^ 2 = ι)
    (he : e ^ 2 = e') (hd : 0 ≤ d) : C ^ 2 * d * e' + (2 * C * (c * ι + b * e)) ^ 2 ≤
      C ^ 2 * (8 * c ^ 2 + 8 * b ^ 2 + d + (2 + κ) ^ 2 + 1) * (e' + ι) := by
  have h1 := mul_le_mul_of_nonneg_left (add_sq_le (a := c * ι) (b := b * e))
    (show 0 ≤ 4 * C ^ 2 by positivity)
  have h2 : (2 * C * (c * ι + b * e)) ^ 2 = 4 * C ^ 2 * (c * ι + b * e) ^ 2 := by ring
  have h3 : 4 * C ^ 2 * (2 * ((c * ι) ^ 2 + (b * e) ^ 2)) =
      C ^ 2 * (8 * c ^ 2 * ι + 8 * b ^ 2 * e') := by
    rw [mul_pow, mul_pow, hι, he]
    ring
  have he' : 0 ≤ e' := he ▸ sq_nonneg e
  have h4 : 0 ≤ C ^ 2 * (8 * c ^ 2 * e' + (8 * b ^ 2 + d) * ι + ((2 + κ) ^ 2 + 1) * (e' + ι)) := by
    positivity
  rw [h2]
  linarith

/-- **Behind an edge** a function that is real on the edge is continued with a small error. -/
theorem exists_extension_behind_edge {K κ ℓ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (C₀ : ℝ)
    {T : Set ℝ} (hT : IsCompact T) : ∃ C r₀ : ℝ, 0 < r₀ ∧
      ∀ {a r t τ x₀ x₁ : ℝ} {B : Set ℝ} {V : Set ℂ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
        {G : ℂ → ℂ}, 0 < r → r ≤ r₀ → t ∈ Icc 0 r → IsOpen V → (∀ z : ℂ, z.re < ℓ → z ∈ V) →
      IsWallOperator K κ ℓ r τ 1 (-1) V B m c A A' Q → IsBarrier a r V B m x₀ x₁ →
      ContDiffOn ℝ ∞ G {z | z.re ∈ Ioo 0 (2 * ℓ)} →
      (∀ z : ℂ, z.re ∈ Ioo 0 (2 * ℓ) → ‖G z‖ ≤ C₀ ∧ ‖fderiv ℝ G z‖ ≤ C₀ ∧
        |(G z).im| ≤ C₀ * z.re ∧ (G z ≠ 0 → z.im ∈ T)) →
      ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g {z | z.re < ℓ} ∧
        (∀ z, g z ≠ 0 → z.im ∈ T ∧ x₁ - r ≤ z.re) ∧
        (∀ z : ℂ, √r ≤ z.re → z.re < ℓ → g z = G (z + t)) ∧
        IntegrableOn (fun z => ‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2) {z | z.re < √r} ∧
        ∫ z in {z : ℂ | z.re < √r}, (‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2) ≤ C * √r := by
  obtain ⟨C₁, s₀, hs₀, hext⟩ := exists_real_extension hℓ (max C₀ 0) (le_max_right _ _)
  obtain ⟨c₁, hc₁, hstep⟩ := exists_step
  set k := K + K ^ 2 with hk
  set b := (3 + K + 6 * κ * K ^ 2 + 4 * κ) * Real.exp k with hb
  set D := C₁ ^ 2 * (8 * c₁ ^ 2 + 8 * b ^ 2 + Real.exp (2 * k) + (2 + κ) ^ 2 + 1) with hD
  refine ⟨3 * D * volume.real T, min (1 / 2) (min (s₀ ^ 2) ((ℓ / 2) ^ 2)), by positivity, ?_⟩
  rintro a r t τ x₀ x₁ B V m c A A' Q G hr hr₀ ht hV hVℓ ⟨hτ, M, N, S, hM, hN, hS, h, hF⟩ hbar hG
    hG'
  have hr1 : r ≤ 1 / 2 := hr₀.trans (min_le_left _ _)
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hss₀ : √r ≤ s₀ := Real.sqrt_le_iff.2 ⟨hs₀.le, hr₀.trans ((min_le_right _ _).trans
    (min_le_left _ _))⟩
  have hsℓ : √r < ℓ := (Real.sqrt_le_iff.2 ⟨by positivity, hr₀.trans ((min_le_right _ _).trans
    (min_le_right _ _))⟩ : √r ≤ ℓ / 2).trans_lt (half_lt_self hℓ)
  have hrs : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨H, hH, hHG, hH'⟩ := hext hs hss₀ ⟨ht.1, ht.2.trans hrs⟩ hG fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := hG' z hz
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.1.le), h4⟩
  have hU : IsOpen {z : ℂ | z.re < ℓ} := isOpen_lt continuous_re continuous_const
  obtain ⟨hσ, hσ'⟩ := contDiffOn_lineIntegral hU (x₁ := 0) (m := m) (fun z hz x hx => by
    have h1 : x ≤ max 0 z.re := hx.2
    simpa using h1.trans_lt (max_lt hℓ hz)) (h.contDiffOn_mass.mono fun z hz => hVℓ z hz)
  set σ : ℂ → ℝ := fun z => ∫ x in 0..z.re, m (x + z.im * I)
  obtain ⟨θ, hθ, hθ01, hθ1, hθ0, hθ'⟩ := hstep (x₁ - r) hr
  rw [sub_add_cancel] at hθ0 hθ'
  classical
  let E (z : ℂ) : ℝ := (1 - θ z.re) * Real.exp (σ z)
  let g (z : ℂ) : ℂ := if z.re < ℓ then E z • H z else 0
  have hx₁ : x₁ < 0 := by
    refine (hbar.le.trans hbar.nonpos).lt_of_ne fun h0 => ?_
    have h1 := hbar.log_le_integral 0 (hVℓ 0 hℓ)
    rw [h0, intervalIntegral.integral_same] at h1
    exact h1.not_gt (Real.log_pos ((one_lt_inv₀ hr).2 (by linarith)))
  have hEc : ContDiffOn ℝ ∞ E {z | z.re < ℓ} :=
    (contDiff_const.sub (hθ.comp reCLM.contDiff)).contDiffOn.mul hσ.exp
  have hgE {z : ℂ} (hz : z.re < ℓ) : g =ᶠ[𝓝 z] fun z => E z • H z := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact if_pos hy
  have hgc : ContDiffOn ℝ ∞ g {z | z.re < ℓ} := (hEc.smul hH).congr fun z hz => if_pos hz
  have hgd {z : ℂ} (hz : z.re < ℓ) (v : ℂ) : fderiv ℝ g z v =
      E z • fderiv ℝ H z v + ((1 - θ z.re) * (Real.exp (σ z) * fderiv ℝ σ z v) -
        deriv θ z.re * v.re * Real.exp (σ z)) • H z := by
    have h1 := ((hσ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.exp
    have h2 := (((hθ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      reCLM.hasFDerivAt).const_sub 1).mul h1
    have h3 := ((hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun z => E z • H z) _ z := h2.smul h3
    rw [(hgE hz).fderiv_eq, h4.fderiv]
    change E z • fderiv ℝ H z v + ((1 - θ z.re) * (Real.exp (σ z) * fderiv ℝ σ z v) +
      Real.exp (σ z) * -(deriv θ z.re * v.re)) • H z = _
    ring_nf
  have hσ0 {z : ℂ} (hz : z.re ∈ Ico 0 ℓ) :
      σ z = 0 ∧ fderiv ℝ σ z 1 = 0 ∧ fderiv ℝ σ z I = 0 := by
    have h1 (x : ℝ) (hx : x ∈ uIcc 0 z.re) : (x + z.im * I : ℂ).re ∈ Ico 0 ℓ := by
      rw [uIcc_of_le hz.1] at hx
      simpa using ⟨hx.1, hx.2.trans_lt hz.2⟩
    refine ⟨?_, ?_, ?_⟩
    · refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      exact (h.page _ (hVℓ _ (h1 x hx).2) (Ico_subset_Icc_self (h1 x hx))).1
    · rw [(hσ' z hz.2).1]
      exact (h.page _ (hVℓ _ hz.2) (Ico_subset_Icc_self hz)).1
    · rw [(hσ' z hz.2).2]
      refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
      exact (h.fderiv_eq_zero hV (hVℓ _ (h1 x hx).2) (Ico_subset_Icc_self (h1 x hx))).1
  have hE0 {z : ℂ} (hz : z.re ∈ Ico 0 ℓ) : E z = 1 := by
    simp only [E, (hσ0 hz).1, hθ0 _ (hx₁.le.trans hz.1)]
    simp
  have hg0 (z : ℂ) (hz : g z ≠ 0) : z.im ∈ T ∧ x₁ - r ≤ z.re := by
    have h1 : z.re < ℓ := by_contra fun h1 => hz (if_neg h1)
    have h2 : g z = E z • H z := if_pos h1
    rw [h2] at hz
    refine ⟨(hH' z h1).1 (smul_ne_zero_iff.1 hz).2, ?_⟩
    by_contra! h3
    refine (smul_ne_zero_iff.1 hz).1 ?_
    simp [E, hθ1 _ h3.le]
  let P (z : ℂ) : ℝ := ‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2
  have hPO {z : ℂ} (hz : z.re < ℓ) : planeOperator A A' Q g z =
      M z * (I * fderiv ℝ g z 1 + N z * fderiv ℝ g z I + S z (g z)) := by
    obtain ⟨-, -, -, -, h1⟩ := hF z (hVℓ z hz)
    simp only [planeOperator, (h1 _).1, (h1 _).2.1, (h1 _).2.2]
    ring
  have hUV : {z : ℂ | z.re < ℓ} ⊆ V := fun z hz => hVℓ z hz
  have hPc : ContinuousOn P {z | z.re < ℓ} := by
    have h1 (v : ℂ) : ContinuousOn (fun z => fderiv ℝ g z v) {z | z.re < ℓ} :=
      (hgc.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
    refine (hgc.continuousOn.norm.pow 2).add (ContinuousOn.norm ?_ |>.pow 2)
    exact ((hM.continuousOn.mono hUV).mul (((continuousOn_const.mul (h1 1)).add
      ((hN.continuousOn.mono hUV).mul (h1 I))).add ((hS.continuousOn.mono hUV).clm_apply
        hgc.continuousOn))).congr fun z hz => hPO hz
  have hP (z : ℂ) (hz : z.re < √r) :
      P z ≤ D * (edgeError r √r x₁ z.re * T.indicator (fun _ => 1) z.im) := by
    have hzℓ := hz.trans hsℓ
    by_cases hzT : z.im ∈ T
    swap
    · have h1 : g =ᶠ[𝓝 z] 0 := by
        filter_upwards [continuous_im.continuousAt.eventually_mem (hT.isClosed.isOpen_compl.mem_nhds
          hzT)] with y hy
        by_contra h1
        exact hy (hg0 y h1).1
      have h2 : fderiv ℝ g z = 0 := by
        rw [h1.fderiv_eq]
        simp
      simp only [P, planeOperator, h2, h1.eq_of_nhds, indicator_of_notMem hzT]
      simp
    rw [indicator_of_mem hzT, mul_one]
    obtain ⟨-, hHr, hHC⟩ := hH' z hzℓ
    obtain ⟨hC₁, hC₁'⟩ := hHC hz
    have hHd (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ H z v‖ ≤ C₁ :=
      ((fderiv ℝ H z).le_opNorm v).trans (by rwa [hv, mul_one])
    obtain ⟨hM1, hN1, -, hpage, -⟩ := hF z (hVℓ z hzℓ)
    have hC0 := (norm_nonneg _).trans hC₁
    simp only [P, hPO hzℓ]
    rcases lt_or_ge z.re 0 with hz0 | hz0
    · obtain ⟨h1, h2⟩ := h.lineIntegral_le hV hK hκ hr hℓ hVℓ hz0
      rw [← (hσ' z hzℓ).2] at h2
      have hθE : 0 ≤ 1 - θ z.re ∧ 1 - θ z.re ≤ 1 :=
        ⟨sub_nonneg.2 (hθ01 _).2, sub_le_self _ (hθ01 _).1⟩
      have hE : 0 ≤ E z := mul_nonneg hθE.1 (Real.exp_pos _).le
      have hEσ : E z ≤ Real.exp (σ z) := mul_le_of_le_one_left (Real.exp_pos _).le hθE.2
      set ι := (Icc (x₁ - r) x₁).indicator (fun _ => (1 : ℝ)) z.re with hι
      have hF' : |-(deriv θ z.re * Real.exp (σ z))| ≤ c₁ * ι := by
        by_cases h3 : deriv θ z.re = 0
        · rw [h3, zero_mul, neg_zero, abs_zero]
          exact mul_nonneg hc₁.le (indicator_nonneg (fun _ _ => zero_le_one) _)
        have h4 := (hθ' _).2.2 h3
        rw [hι, indicator_of_mem h4, mul_one, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h5 : Real.exp (σ z) ≤ r := by
          have hzx : (x₁ + z.im * I : ℂ) ∈ V := hVℓ _ (by simpa using hx₁.trans hℓ)
          have hmi {u v : ℝ} (hu : u ≤ v) (hv : v ≤ 0) :
              IntervalIntegrable (fun x : ℝ => m (x + z.im * I)) volume u v :=
            (h.contDiffOn_mass.continuousOn.comp (by fun_prop) fun x hx => hVℓ _ (by
              simpa using (hx.2.trans hv).trans_lt hℓ)).intervalIntegrable_of_Icc hu
          have h6 : 0 ≤ ∫ x in z.re..x₁, m (x + z.im * I) := by
            refine intervalIntegral.integral_nonneg_of_ae_restrict h4.2 ?_
            rw [← restrict_Ioo_eq_restrict_Icc]
            refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
            have hre : (x + z.im * I : ℂ).re = x := by simp
            have hx' := hx.2.trans hx₁
            refine (inv_pos.2 hr).le.trans (h.mass _ (hVℓ _ (by rw [hre]; exact hx'.trans hℓ)) ?_
              ?_).1
            · rw [hre]
              exact fun h' => hbar.disjoint.le_bot ⟨h', hx.2.trans_le hbar.le⟩
            · rw [hre]
              exact fun h' => hx'.not_ge h'.1
          have h7 := intervalIntegral.integral_add_adjacent_intervals (hmi h4.2 hx₁.le)
            (hmi hx₁.le le_rfl)
          have h8 := hbar.log_le_integral _ hzx
          have h9 : σ z = -∫ x in z.re..0, m (x + z.im * I) := intervalIntegral.integral_symm _ _
          rw [Real.log_inv] at h8
          rw [← Real.exp_log hr, Real.exp_le_exp]
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re] at h8
          simp at h8
          linarith
        calc _ ≤ c₁ / r * r := mul_le_mul (hθ' _).2.1 h5 (Real.exp_pos _).le (by positivity)
          _ = c₁ := div_mul_cancel₀ _ hr.ne'
      have h3 := norm_operator_le_of_wall (F := -(deriv θ z.re * Real.exp (σ z)))
        (E₂ := E z * fderiv ℝ σ z I) (b := κ * (3 * K ^ 2 - σ z)) hτ hM1 hN1 hK.le
        (h.left z (hVℓ z hzℓ) hz0) hE
        (by rw [abs_mul, abs_of_nonneg hE]; exact mul_le_mul_of_nonneg_left h2 hE) (hHr hz0) hC₁
        (hHd 1 norm_one) (hHd I norm_I)
      have h4 : g z = E z • H z := if_pos hzℓ
      have h5 : fderiv ℝ g z 1 = E z • fderiv ℝ H z 1 +
          (E z * m z + -(deriv θ z.re * Real.exp (σ z))) • H z := by
        rw [hgd hzℓ, (hσ' z hzℓ).1]
        simp [E, mul_assoc, sub_eq_add_neg]
      have h6 : fderiv ℝ g z I = E z • fderiv ℝ H z I + (E z * fderiv ℝ σ z I) • H z := by
        rw [hgd hzℓ]
        simp [E, mul_assoc]
      rw [← h4, ← h5, ← h6] at h3
      have h7 : z.re / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz0.le hr.le
      have h8 : E z * (3 + K + 2 * (κ * (3 * K ^ 2 - σ z))) ≤ b * Real.exp (z.re / r / 2) := by
        have h9 := exp_mul_sub_le (a := 3 + K + 6 * κ * K ^ 2) (κ := 2 * κ) h1 (by positivity) h7
          (by positivity) (by positivity)
        have h10 : 0 ≤ κ * (3 * K ^ 2 - σ z) := (abs_nonneg _).trans h2
        calc _ ≤ Real.exp (σ z) * (3 + K + 2 * (κ * (3 * K ^ 2 - σ z))) := by gcongr
          _ = Real.exp (σ z) * (3 + K + 6 * κ * K ^ 2 - 2 * κ * σ z) := by ring
          _ ≤ _ := h9.trans_eq (by rw [hb]; ring)
      have h9 : ‖g z‖ ^ 2 ≤ C₁ ^ 2 * Real.exp (2 * k) * Real.exp (z.re / r) := by
        have h10 : ‖g z‖ ≤ Real.exp (σ z) * C₁ := by
          rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hE]
          gcongr
        have h11 : Real.exp (σ z) ^ 2 ≤ Real.exp (2 * k) * Real.exp (z.re / r) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
          push_cast
          linarith
        calc _ ≤ (Real.exp (σ z) * C₁) ^ 2 := by gcongr
          _ = C₁ ^ 2 * Real.exp (σ z) ^ 2 := by ring
          _ ≤ C₁ ^ 2 * (Real.exp (2 * k) * Real.exp (z.re / r)) := by gcongr
          _ = _ := by ring
      have h10 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add hF' h8) (by positivity))
      have h11 := pow_le_pow_left₀ (norm_nonneg _) h10 2
      have h12 : Real.exp (z.re / r / 2) ^ 2 = Real.exp (z.re / r) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h13 : ι ^ 2 = ι := by
        rw [hι, indicator_apply]
        split_ifs <;> simp
      have h14 := mul_le_mul_of_nonneg_left ((le_edgeError r √r x₁ z.re).2.2 hz0.le)
        (show 0 ≤ D by positivity)
      exact (add_le_add h9 h11).trans ((add_sq_le_of_step (indicator_nonneg (fun _ _ => zero_le_one)
        _) h13 h12 (Real.exp_pos _).le).trans h14)
    · have h1 : z.re ∈ Ico 0 ℓ := ⟨hz0, hzℓ⟩
      have h2 : deriv θ z.re = 0 := by_contra fun h2 => hx₁.not_ge (hz0.trans ((hθ' _).2.2 h2).2)
      have h3 (v : ℂ) (hv : v = 1 ∨ v = I) : fderiv ℝ g z v = fderiv ℝ H z v := by
        rw [hgd hzℓ, hE0 h1, h2]
        rcases hv with rfl | rfl
        · simp [(hσ0 h1).2.1]
        · simp [(hσ0 h1).2.2]
      have h4 : g z = H z := (if_pos hzℓ).trans (by rw [hE0 h1, one_smul])
      obtain ⟨hM2, hN2⟩ := hpage ⟨hz0, hzℓ.le⟩
      rw [h3 1 (.inl rfl), h3 I (.inr rfl), h4, hM2, hN2, one_mul]
      have h5 : ‖I * fderiv ℝ H z 1 + τ * fderiv ℝ H z I + S z (H z)‖ ≤ (2 + κ) * C₁ := by
        have h6 : ‖S z (H z)‖ ≤ κ * C₁ := ((S z).le_of_opNorm_le
          (h.page _ (hVℓ z hzℓ) ⟨hz0, hzℓ.le⟩).2.2 _).trans (by gcongr)
        have h7 : ‖(τ : ℂ) * fderiv ℝ H z I‖ ≤ C₁ := by
          rw [norm_mul, norm_real, Real.norm_eq_abs, hτ, one_mul]
          exact hHd I norm_I
        have h8 : ‖I * fderiv ℝ H z 1‖ ≤ C₁ := by
          rw [norm_mul, norm_I, one_mul]
          exact hHd 1 norm_one
        linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h8 h7)) h6)]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) hC₁ 2
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      have h8 : 0 ≤ D := by positivity
      have h9 := mul_le_mul_of_nonneg_left ((le_edgeError r √r x₁ z.re).2.1 ⟨hz0, hz.le⟩) h8
      have h10 : C₁ ^ 2 + ((2 + κ) * C₁) ^ 2 ≤ D := by
        have : 0 ≤ C₁ ^ 2 * (8 * c₁ ^ 2 + 8 * b ^ 2 + Real.exp (2 * k)) := by positivity
        rw [hD]
        linarith
      linarith
  have hTi : Integrable (T.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hT.measurableSet).2 (integrableOn_const hT.measure_lt_top.ne)
  obtain ⟨he, he'⟩ := integral_edgeError_le (x := x₁) hr hrs
  obtain ⟨h1, h2⟩ := integral_mul_re_im he hTi
  have hm : MeasurableSet {z : ℂ | z.re < √r} :=
    (isOpen_lt continuous_re continuous_const).measurableSet
  have hPi : IntegrableOn P {z | z.re < √r} := by
    refine (h1.const_mul D).integrableOn.mono' ((hPc.mono fun z hz => hz.trans
      hsℓ).aestronglyMeasurable hm) (ae_restrict_of_forall_mem hm fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hP z hz
  refine ⟨g, hgc, hg0, fun z hz hz' => ?_, hPi, ?_⟩
  · have h3 : g z = E z • H z := if_pos hz'
    rw [h3, hE0 ⟨hs.le.trans hz, hz'⟩, one_smul, hHG z hz hz']
  · have hD0 : 0 ≤ D := by positivity
    refine (setIntegral_mono_on hPi (h1.const_mul D).integrableOn hm hP).trans
      ((setIntegral_le_integral (h1.const_mul D) (.of_forall fun z => ?_)).trans ?_)
    · exact mul_nonneg hD0 (mul_nonneg (le_edgeError ..).1
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    · rw [integral_const_mul, h2, integral_indicator_const _ hT.measurableSet, smul_eq_mul, mul_one]
      calc _ ≤ D * (3 * √r * volume.real T) := by gcongr
        _ = _ := by ring

end SeibergWitten.DiscSurface
