/-
Times with small excess, and the equality cases of Cauchy-Schwarz and Jensen for a positive density.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Excess of the surface entropy

* `Riemannian.KappaSolutions.exists_tendsto_sq_mul_rate`: if `H' = -D ≤ 0`, `H` is bounded above
  on `(-∞, 0]`, `D' ≤ 2 c D / A - V` and `A` grows linearly backwards, then `A² V → 0` along some
  sequence of times tending to `-∞`.
* `Riemannian.KappaSolutions.eq_of_weighted_sq_le`: for a positive weight `R`, if
  `∫ R Q² + ∫ R E ≤ (∫ R Q)² / ∫ R` with `E ≥ 0`, then `E = 0` and `Q` is constant.
* `Riemannian.KappaSolutions.mul_log_le_integral`: `c log (c / A) ≤ ∫ R log R`, with equality only
  for constant `R`.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Riemannian.KappaSolutions

/-- **Times with small excess.** A bounded monotone `H` with derivative `-D`, where
`D' ≤ 2 c D / A - V` and `A = A₀ + c |t|`, has times tending to `-∞` at which `A² V` tends to
zero. -/
theorem exists_tendsto_sq_mul_rate {H D D' V : ℝ → ℝ} {c A₀ : ℝ} (hc : 0 < c) (hA₀ : 0 ≤ A₀)
    (hH : ∀ t < 0, HasDerivAt H (-D t) t) (hD : ∀ t < 0, HasDerivAt D (D' t) t)
    (hD0 : ∀ t < 0, 0 ≤ D t) (hV : ∀ t < 0, 0 ≤ V t)
    (hle : ∀ t < 0, D' t ≤ 2 * c / (A₀ + c * -t) * D t - V t)
    {b : ℝ} (hb : ∀ t < 0, H t ≤ b) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atBot ∧
      Tendsto (fun k => (A₀ + c * -τ k) ^ 2 * V (τ k)) atTop (𝓝 0) := by
  have hanti : AntitoneOn H (Iio 0) := antitoneOn_of_deriv_nonpos (convex_Iio 0)
    (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hH t (mem_Iio.1 (interior_subset ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hH t (mem_Iio.1 (interior_subset ht))).deriv]
      linarith [hD0 t (mem_Iio.1 (interior_subset ht))])
  set S := H '' Iio 0
  have hS : BddAbove S := ⟨b, forall_mem_image.2 hb⟩
  have key : ∀ ε, 0 < ε → ∀ N : ℝ, ∃ t, t < -N ∧ (A₀ + c * -t) ^ 2 * V t ≤ ε := by
    intro ε hε N
    set e := ε / (75 * c ^ 2) with he
    have he0 : 0 < e := by positivity
    obtain ⟨_, ⟨t₀, ht₀ : t₀ < 0, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((nonempty_Iio (a := (0 : ℝ))).image H) (sub_lt_self (sSup S) he0)
    obtain ⟨T, hT⟩ : ∃ T, T = |N| + |t₀| + A₀ / c + 1 := ⟨_, rfl⟩
    have hd : 0 ≤ A₀ / c := by positivity
    have hTA : A₀ ≤ c * T := by
      have : c * (A₀ / c) = A₀ := by field_simp
      rw [hT]
      nlinarith [abs_nonneg N, abs_nonneg t₀]
    have hT0 : 0 < T := by linarith [abs_nonneg N, abs_nonneg t₀]
    have hTN : N < T := by linarith [le_abs_self N, abs_nonneg t₀]
    have hTt : -T ≤ t₀ := by linarith [abs_nonneg N, neg_abs_le t₀]
    have hosc : ∀ s u, s ≤ u → u ≤ -T → H s - H u ≤ e := fun s u hs hu => by
      have h1 : H s ≤ sSup S := le_csSup hS (mem_image_of_mem H (show s < 0 by linarith))
      have h2 : H t₀ ≤ H u := hanti (show u < 0 by linarith) ht₀ (hu.trans hTt)
      linarith
    -- a time where `D` is small, then one where `V` is small
    obtain ⟨t₁, ht₁, heq⟩ := exists_hasDerivAt_eq_slope H (fun t => -D t)
      (show -4 * T < -3 * T by linarith)
      (fun t ht => (hH t (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht => hH t (by linarith [ht.2]))
    have hD1 : D t₁ * T ≤ e := by
      have h := hosc (-4 * T) (-3 * T) (by linarith) (by linarith)
      rw [show -3 * T - -4 * T = T by ring, eq_div_iff hT0.ne'] at heq
      linarith
    set m := 2 * c / (A₀ + c * T)
    have hm0 : 0 ≤ m := by positivity
    have hm : m * T ≤ 2 := by
      simp only [m]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨t, ht, heq'⟩ := exists_hasDerivAt_eq_slope (fun t => D t + m * H t)
      (fun t => D' t + m * -D t) (show t₁ < -T by linarith [ht₁.2])
      (fun t ht => ((hD t (by linarith [ht.2])).add
        ((hH t (by linarith [ht.2])).const_mul m)).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (by linarith [ht.2])).fun_add ((hH t (by linarith [ht.2])).const_mul m))
    have htneg : t < 0 := by linarith [ht.2]
    have hVt : V t ≤ -(D' t + m * -D t) := by
      have hmt : 2 * c / (A₀ + c * -t) ≤ m := by
        simp only [m]
        gcongr
        linarith [ht.2]
      have := mul_le_mul_of_nonneg_right hmt (hD0 t htneg)
      linarith [hle t htneg]
    have hlen : 2 * T ≤ -T - t₁ := by linarith [ht₁.2]
    have hVT : V t * (2 * T ^ 2) ≤ 3 * e := by
      rw [eq_div_iff (by linarith : (-T - t₁) ≠ 0)] at heq'
      have h1 : V t * (2 * T) ≤ D t₁ + m * e := by
        have h2 : m * (H t₁ - H (-T)) ≤ m * e :=
          mul_le_mul_of_nonneg_left (hosc _ _ (by linarith) le_rfl) hm0
        have h3 : V t * (2 * T) ≤ V t * (-T - t₁) := mul_le_mul_of_nonneg_left hlen (hV t htneg)
        have h4 := mul_le_mul_of_nonneg_right hVt (show 0 ≤ -T - t₁ by linarith)
        have h5 := hD0 (-T) (by linarith)
        linarith
      have h6 := mul_le_mul_of_nonneg_right h1 hT0.le
      have h7 := mul_le_mul_of_nonneg_left hm he0.le
      linarith
    refine ⟨t, by linarith [ht.2], ?_⟩
    have hA : A₀ + c * -t ≤ 5 * c * T := by
      have h : -t ≤ 4 * T := by linarith [ht.1, ht₁.1]
      nlinarith
    calc (A₀ + c * -t) ^ 2 * V t ≤ (5 * c * T) ^ 2 * V t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by nlinarith) hA 2) (hV t htneg)
      _ = 25 * c ^ 2 / 2 * (V t * (2 * T ^ 2)) := by ring
      _ ≤ 25 * c ^ 2 / 2 * (3 * e) := by gcongr
      _ ≤ ε := by
          rw [he]
          field_simp
          norm_num
  choose τ hτ hτV using fun k : ℕ => key (1 / (k + 1)) (by positivity) k
  refine ⟨τ, tendsto_atBot_mono (fun k => (hτ k).le)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop), ?_⟩
  refine squeeze_zero (fun k => ?_) hτV tendsto_one_div_add_atTop_nhds_zero_nat
  exact mul_nonneg (sq_nonneg _) (hV _ ((hτ k).trans_le (neg_nonpos.2 (Nat.cast_nonneg k))))

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A nonnegative continuous function with integral at most zero vanishes everywhere. -/
theorem eq_zero_of_integral_le_zero {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫ x, f x ∂μ ≤ 0) (x : X) : f x = 0 := by
  by_contra hx
  exact (integral_pos_of_integrable_nonneg_nonzero hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) h0 hx).not_ge h

/-- **Equality in Cauchy-Schwarz.** For a positive weight, `∫ R Q² + ∫ R E ≤ (∫ R Q)² / ∫ R` with
`E ≥ 0` leaves `E = 0` and `Q` constant. -/
theorem eq_of_weighted_sq_le [Nonempty X] {R Q E : X → ℝ} (hR : Continuous R) (hQ : Continuous Q)
    (hE : Continuous E) (hRpos : ∀ x, 0 < R x) (hE0 : ∀ x, 0 ≤ E x)
    (h : ∫ x, R x * Q x ^ 2 ∂μ + ∫ x, R x * E x ∂μ ≤
      (∫ x, R x * Q x ∂μ) ^ 2 / ∫ x, R x ∂μ) (x : X) :
    E x = 0 ∧ Q x = (∫ x, R x * Q x ∂μ) / ∫ x, R x ∂μ := by
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set c := ∫ x, R x ∂μ
  set q := (∫ x, R x * Q x ∂μ) / c with hq
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero hR (hi hR) (fun x => (hRpos x).le)
    (hRpos (Classical.arbitrary X)).ne'
  set F : X → ℝ := fun x => R x * (Q x - q) ^ 2 + R x * E x
  have hF0 : ∀ z, 0 ≤ R z * (Q z - q) ^ 2 ∧ 0 ≤ R z * E z := fun z =>
    ⟨mul_nonneg (hRpos z).le (sq_nonneg _), mul_nonneg (hRpos z).le (hE0 z)⟩
  have hsq : ∫ x, R x * (Q x - q) ^ 2 ∂μ =
      ∫ x, R x * Q x ^ 2 ∂μ - (∫ x, R x * Q x ∂μ) ^ 2 / c := by
    calc ∫ x, R x * (Q x - q) ^ 2 ∂μ
        = ∫ x, (R x * Q x ^ 2 - 2 * q * (R x * Q x) + q ^ 2 * R x) ∂μ := by
          congr 1
          funext x
          ring
      _ = _ := by
          rw [integral_add (f := fun x => R x * Q x ^ 2 - 2 * q * (R x * Q x))
              (g := fun x => q ^ 2 * R x) (hi (by fun_prop)) (hi (by fun_prop)),
            integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
            integral_const_mul, hq]
          field_simp
          ring
  have hint : ∫ x, F x ∂μ ≤ 0 := by
    simp only [F]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), hsq]
    linarith
  have hx := eq_zero_of_integral_le_zero μ (show Continuous F by fun_prop)
    (fun z => add_nonneg (hF0 z).1 (hF0 z).2) hint x
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hF0 x).1 (hF0 x).2).1 hx
  exact ⟨(mul_eq_zero.1 h2).resolve_left (hRpos x).ne',
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left (hRpos x).ne'))⟩

/-- **Jensen for `R log R`**, with its equality case. -/
theorem mul_log_le_integral [Nonempty X] {R : X → ℝ} (hR : Continuous R) (hRpos : ∀ x, 0 < R x) :
    (∫ x, R x ∂μ) * Real.log ((∫ x, R x ∂μ) / μ.real univ) ≤ ∫ x, R x * Real.log (R x) ∂μ ∧
      (∫ x, R x * Real.log (R x) ∂μ ≤ (∫ x, R x ∂μ) * Real.log ((∫ x, R x ∂μ) / μ.real univ) →
        ∀ x, R x = (∫ x, R x ∂μ) / μ.real univ) := by
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set c := ∫ x, R x ∂μ
  set A := μ.real univ
  have hA : 0 < A := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne'
    (measure_lt_top μ univ).ne
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero hR (hi hR) (fun x => (hRpos x).le)
    (hRpos (Classical.arbitrary X)).ne'
  set r := c / A with hr
  have hr0 : 0 < r := div_pos hc hA
  have hlogR : Continuous fun x => Real.log (R x) := hR.log fun x => (hRpos x).ne'
  set F : X → ℝ := fun x => R x * Real.log (R x) - Real.log r * R x - R x + r
  have hFeq : ∀ x, F x = r * (R x / r * Real.log (R x / r) - R x / r + 1) := fun x => by
    simp only [F, Real.log_div (hRpos x).ne' hr0.ne']
    field_simp
  have hkey : ∀ u : ℝ, 0 < u → 0 ≤ u * Real.log u - u + 1 ∧
      (u * Real.log u - u + 1 = 0 → u = 1) := fun u hu => by
    have hlog : Real.log u⁻¹ = -Real.log u := Real.log_inv u
    refine ⟨?_, fun h => by_contra fun hu1 => ?_⟩
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hu)) hu.le
      rw [hlog, mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at this
      linarith
    · have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (inv_pos.2 hu)
        (inv_eq_one.not.2 hu1)) hu
      rw [hlog, mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at this
      linarith
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hFeq]
    exact mul_nonneg hr0.le (hkey _ (div_pos (hRpos x) hr0)).1
  have hint : ∫ x, F x ∂μ = ∫ x, R x * Real.log (R x) ∂μ - c * Real.log r := by
    simp only [F]
    rw [integral_add (f := fun x => R x * Real.log (R x) - Real.log r * R x - R x)
        (g := fun _ => r) (hi (by fun_prop)) (hi continuous_const),
      integral_sub (f := fun x => R x * Real.log (R x) - Real.log r * R x) (hi (by fun_prop))
        (hi hR), integral_sub (f := fun x => R x * Real.log (R x)) (g := fun x => Real.log r * R x)
        (hi (hR.mul hlogR)) (hi (by fun_prop)), integral_const_mul,
      integral_const, smul_eq_mul, hr]
    field_simp
    ring
  refine ⟨sub_nonneg.1 (hint ▸ integral_nonneg hF0), fun hle x => ?_⟩
  have hx := eq_zero_of_integral_le_zero μ (f := F) (by fun_prop) hF0
    (hint ▸ sub_nonpos.2 hle) x
  rw [hFeq] at hx
  exact (div_eq_one_iff_eq hr0.ne').1
    ((hkey _ (div_pos (hRpos x) hr0)).2 ((mul_eq_zero.1 hx).resolve_left hr0.ne'))

end Riemannian.KappaSolutions
