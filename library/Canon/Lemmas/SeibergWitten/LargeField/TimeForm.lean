/-
The zeros of a solution hardly move if the energy is small.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LocalThick
import Canon.Lemmas.SeibergWitten.LargeField.SmallerSets

/-!
# The two-form of the zeros in the direction of the time

Let a path of pairs solve the equations with the perturbation `r v - b` over an open set of the
cylinder `ℝ × Y`, for large `r`, with a bounded mass.  If its derivative in the time has a small
energy, then the integral of the two-form of its zeros is small on planes that contain the direction
of the time.

## Main results

* `SeibergWitten.LargeField.exists_setIntegral_comp_le`: integrals in coordinates.
* `SeibergWitten.LargeField.exists_integral_abs_boxForm_le`: **the two-form and the energy**.
-/

open Manifold MeasureTheory Set
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.LargeField

open EmbeddedContact VortexSurface

private theorem mul_add_le {r δ m A B : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hm : r ≤ 4 * m) :
    √r * B + A ≤ 4 * δ * m + (A ^ 2 + r * B ^ 2) / (2 * (δ * r)) := by
  have h1 := mul_le_mul_of_nonneg_left hm hδ.le
  refine le_trans ?_ (add_le_add_left (h1.trans_eq (by ring)) _)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * (δ * r) - (√r * B + A)), sq_nonneg (√r * B - A), Real.sq_sqrt hr.le]

private theorem mul_add_div_le {c C D δ r a b e : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 < r)
    (hδ : 0 < δ) (he : 0 ≤ e) (ha : a ≤ C * |D|) (hb : b ≤ C * e) :
    c * (4 * δ * a + b / (2 * (δ * r))) ≤ c * C * (4 * |D| + 1) * (δ + e / r / δ) := by
  have h1 : b / (2 * (δ * r)) ≤ C * (e / r / δ) := by
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
    rw [show C * e / (2 * (δ * r)) = C * (e / r / δ) / 2 by field_simp]
    exact half_le_self (by positivity)
  have h2 : 0 ≤ C * (δ + 4 * |D| * (e / r / δ)) := by positivity
  rw [mul_assoc c, mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ hc
  linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * δ)]

private theorem le_mul_sqrt {a K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (h : ∀ δ > 0, a ≤ K * (δ + e / δ)) : a ≤ 2 * K * √e := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (√e + ε / (K + 1)) (by positivity)).trans ?_
  have h1 : e / (√e + ε / (K + 1)) ≤ √e := by
    rw [div_le_iff₀ (by positivity), mul_add, Real.mul_self_sqrt he]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  linarith [mul_le_mul_of_nonneg_left h1 hK]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v b : Y → Fin 3 → ℝ}
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V W : Set (ℂ × ℂ)} {U : Set Y}

/-- **Integrals in coordinates** are bounded by those over the cylinder. -/
theorem exists_setIntegral_comp_le (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) {S : ℝ} (hS : 0 ≤ S)
    (hΦU : MapsTo Φ V (Ioo (-S) S ×ˢ U)) : ∃ C, 0 ≤ C ∧ ∀ g : ℝ × Y → ℝ, Continuous g →
      (∀ x, 0 ≤ g x) → IntegrableOn (fun p => g (Φ p)) W ∧
        ∫ p in W, g (Φ p) ≤ C * ∫ t in (-S)..S, ∫ y in U, g (t, y) ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hWV' := subset_closure.trans hWV
  have hd : ContinuousOn (fun p => |(boxMatrix he Φ p).det|) (closure W) :=
    ((continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).mono hWV).abs
  obtain ⟨c, hc, h1⟩ := hWc.exists_forall_le' hd (a := 0) fun p hp =>
    abs_pos.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p (hWV hp))).ne_zero
  refine ⟨c⁻¹, by positivity, fun g hg hg0 => ?_⟩
  have hgΦ : ContinuousOn (fun p => g (Φ p)) (closure W) :=
    hg.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono hWV)
  have h2 : IntegrableOn g (Ioo (-S) S ×ˢ U) ((volume : Measure ℝ).prod (frameVolume e)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  have h3 : ∫ t in (-S)..S, ∫ y in U, g (t, y) ∂frameVolume e =
      ∫ x in Ioo (-S) S ×ˢ U, g x ∂((volume : Measure ℝ).prod (frameVolume e)) := by
    rw [setIntegral_prod g h2, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
  have h4 := setIntegral_image_eq (g := g) he hV hΦ.contMDiffOn hW.measurableSet hWV'
    (hΦ.injOn.mono hWV') (fun p hp => hΦ.injective_boxDeriv p (hWV' hp)) hg.aestronglyMeasurable
  have h5 : ∫ x in Φ '' W, g x ∂((volume : Measure ℝ).prod (frameVolume e)) ≤
      ∫ t in (-S)..S, ∫ y in U, g (t, y) ∂frameVolume e := by
    rw [h3]
    exact setIntegral_mono_set h2 (ae_of_all _ hg0)
      (image_subset_iff.2 fun p hp => hΦU (hWV' hp)).eventuallyLE
  refine ⟨(hgΦ.integrableOn_compact hWc).mono_set subset_closure, ?_⟩
  rw [h4] at h5
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => hg0 _)
    ((continuousOn_const.mul (hd.mul hgΦ)).integrableOn_compact hWc |>.mono_set subset_closure)
    (ae_restrict_of_forall_mem hW.measurableSet fun p hp => ?_)
  change g (Φ p) ≤ c⁻¹ * (|(boxMatrix he Φ p).det| * g (Φ p))
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (hg0 _) ?_
  rw [← inv_mul_cancel₀ hc.ne']
  exact mul_le_mul_of_nonneg_left (h1 p (subset_closure hp)) (by positivity)

variable {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The two-form of the zeros and the energy**: on planes that contain the direction of the time
the integral of the two-form is small if the energy is small. -/
theorem exists_integral_abs_boxForm_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : IsBox (leftMul he v) V Φ J) (hΦU : MapsTo Φ V (Ioo (-1) 1 ×ˢ U)) (hW : IsOpen W)
    (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) (D : ℝ) (hJ : IsNearlyStandard J D V)
    {x : ℂ × ℂ} (hx : ∀ p ∈ W, boxDeriv Φ p x = (1, 0)) (y : ℂ × ℂ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r →
      ∀ z τ, IsPathOn he u v b r D 1 U z → IsWindingForm he u v z τ → mass he u v r z 1 U ≤ D →
        IntegrableOn (boxForm Φ τ) W ∧ ∫ p in W, |boxForm Φ τ p ![x, y]| ≤
          C * √((∫ t in (-1)..1, ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
            r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e) / r) := by
  obtain ⟨C, hC, h1⟩ := exists_isThickCurve_of_isPathOn hdir hn hv hv1 hb hU hV hΦ hΦU hW hWc hWV D
    hJ
  obtain ⟨C₁, hC₁, h2⟩ := exists_setIntegral_comp_le hV hΦ hW hWc hWV zero_le_one hΦU
  set K := C * ‖y‖ * C₁ * (4 * |D| + 1)
  have hK : 0 ≤ K := by positivity
  refine ⟨C + 2 * K, by positivity, fun r hr z τ hz hτ hm => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases W.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · rw [Measure.restrict_empty, integral_zero_measure]
    exact ⟨integrableOn_empty, by positivity⟩
  have hp₁U := hΦU (hWV (subset_closure hp₁))
  have hzs := (hz.isPathAt _ (abs_lt.2 hp₁U.1) _ hp₁U.2).smooth
  obtain ⟨hT, -, h3⟩ := h1 r (by linarith) z τ hz hτ hm
  let m (q : ℝ × Y) : ℝ := r * |1 - ‖alphaPath he u v z q.1 q.2‖ ^ 2|
  let E (q : ℝ × Y) : ℝ := ‖imQ fun k => deriv (fun s => (z s).1 q.2 k) q.1‖ ^ 2 +
    r * ‖deriv (fun s => (z s).2 q.2) q.1‖ ^ 2
  have hm0 (q) : 0 ≤ m q := by positivity
  have hE0 (q) : 0 ≤ E q := by positivity
  obtain ⟨hmi, hmC⟩ := h2 m (continuous_const.mul (continuous_const.sub
    ((isSmoothFunctionFamily_alphaPath hdir hv hzs).continuous.norm.pow 2)).abs) hm0
  obtain ⟨hEi, hEC⟩ := h2 E (continuous_energyDensity hzs) hE0
  have hEI : 0 ≤ ∫ t in (-1)..1, ∫ y in U, E (t, y) ∂frameVolume e :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => integral_nonneg fun y => hE0 _
  set I := ∫ t in (-1)..1, ∫ y in U, E (t, y) ∂frameVolume e
  change _ ∧ _ ≤ (C + 2 * K) * √(I / r)
  have hWf : volume W < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  refine ⟨.of_bound hWf (hT.contDiffOn.continuousOn.aestronglyMeasurable hW.measurableSet) _
    (ae_restrict_of_forall_mem hW.measurableSet hT.norm_le), ?_⟩
  -- the two-form at a point
  have h4 (δ : ℝ) (hδ : 0 < δ) (p : ℂ × ℂ) (hp : p ∈ W) : |boxForm Φ τ p ![x, y]| ≤
      C * ‖y‖ * (4 * δ * m (Φ p) + E (Φ p) / (2 * (δ * r))) := by
    by_cases hpZ : Φ p ∈ smallSet he u v z
    · have k1 : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 := hpZ
      have k2 : 1 ≤ 4 * |1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2| := by
        linarith [le_abs_self (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2)]
      refine (h3 p hp x y (hx p hp)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (mul_add_le hr0 hδ
        ((le_mul_of_one_le_right hr0.le k2).trans_eq (mul_left_comm _ _ _))) (by positivity)
    · rw [hT.eq_zero p hp hpZ]
      have := hm0 (Φ p)
      have := hE0 (Φ p)
      simp
      positivity
  -- the integral
  have h5 (δ : ℝ) (hδ : 0 < δ) : ∫ p in W, |boxForm Φ τ p ![x, y]| ≤ K * (δ + I / r / δ) := by
    have k1 := hmi.const_mul (4 * δ)
    have k2 := hEi.div_const (2 * (δ * r))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((k1.add k2).const_mul (C * ‖y‖))
      (ae_restrict_of_forall_mem hW.measurableSet (h4 δ hδ))).trans ?_
    rw [integral_const_mul, integral_add' k1 k2, integral_const_mul, integral_div]
    exact mul_add_div_le (by positivity) hC₁ hr0 hδ hEI
      (hmC.trans (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self D)) hC₁)) hEC
  exact (le_mul_sqrt hK (by positivity) h5).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.sqrt_nonneg _))

end SeibergWitten.LargeField
