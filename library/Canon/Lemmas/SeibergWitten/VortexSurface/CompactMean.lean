/-
Integrals over compact sets of functions that decay away from a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroVolume

/-!
# A vortex is thin on compact sets

The zeros of a normal section `σ` are a holomorphic curve. A function that decays like
`exp (-c ρ |σ|)` has an integral of the size `ρ⁻²` over every compact set, if `σ` is normal at its
zeros there.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_integral_exp_le_of_isCompact`
-/

open Filter Manifold MeasureTheory Set SeibergWitten.LargeField
open scoped ContDiff ENNReal Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}

/-- The integral of an exponential function of `s`, if the sets `s < x` are not larger than discs of
radius `x`, up to a constant. -/
theorem integral_exp_neg_le [IsFiniteMeasure μ] (hs : Measurable s) (hs0 : ∀ p, 0 ≤ s p) {a C : ℝ}
    (ha : 0 < a) (hC : ∀ x, 0 < x → μ.real {p | s p < x} ≤ C * x ^ 2) :
    ∫ p, Real.exp (-(a * s p)) ∂μ ≤ 2 * C / a ^ 2 := by
  have hd : deriv (fun x => Real.exp (-(a * x))) = fun x => -(a * Real.exp (-a * x)) := by
    funext x
    have h1 : HasDerivAt (fun x => -(a * x)) (-(a * 1)) x := ((hasDerivAt_id' x).const_mul a).neg
    rw [h1.exp.deriv, mul_one, neg_mul]
    ring
  have h1 : IntegrableOn (fun x => -(a * Real.exp (-a * x))) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 ha).const_mul a).neg
  have h2 : Monotone fun x => μ.real {p | s p < x} := fun x y hxy =>
    measureReal_mono fun p hp => lt_of_lt_of_le hp hxy
  have h3 : IntegrableOn (fun x => -(a * Real.exp (-a * x)) * μ.real {p | s p < x}) (Ioi 0) := by
    refine Integrable.mono' (h1.norm.mul_const (μ.real univ))
      ((by fun_prop : Measurable fun x => -(a * Real.exp (-a * x))).mul
        h2.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (norm_nonneg _)
  have h4 := integral_comp_eq_neg_integral (μ := μ) (F := fun x => Real.exp (-(a * x))) hs hs0
    (fun x => measure_ne_top _ _) (by fun_prop) (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop ha)) (hd ▸ h1) (hd ▸ h3)
  have h5 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (by norm_num) one_pos ha
  have h6 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := a) (by norm_num) ha
  rw [h4, hd, ← integral_neg]
  refine (setIntegral_mono_on h3.neg (h5.const_mul (a * C)) measurableSet_Ioi
    fun x hx => ?_).trans_eq ?_
  · have h7 := mul_le_mul_of_nonneg_left (hC x hx) (mul_pos ha (Real.exp_pos (-a * x))).le
    rw [Real.rpow_one, Real.rpow_two]
    show -(-(a * Real.exp (-a * x)) * μ.real {p | s p < x}) ≤ _
    linarith
  · simp only [Real.rpow_one, neg_mul] at h6 ⊢
    rw [integral_const_mul, show (2 : ℝ) = 3 - 1 by norm_num, h6, show (3 : ℝ) = 2 + 1 by norm_num,
      Real.Gamma_add_one two_ne_zero, Real.Gamma_two, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    field_simp
    norm_num

/-- The measure of the sets `s ≤ r` in a compact set, if they are near every point not larger than
discs of radius `r`, up to a constant. -/
theorem exists_measureReal_le_of_isCompact [TopologicalSpace X] [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) (h : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧
      ∀ r, 0 ≤ r → r ≤ r₀ → μ {q ∈ U | s q ≤ r} ≤ ENNReal.ofReal (C * r ^ 2)) :
    ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → μ.real {p ∈ K | s p ≤ r} ≤ C * r ^ 2 := by
  choose! U hU C r₀ hC hr₀ h1 using h
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover U hU
  obtain ⟨m, hm⟩ := (t.image fun p => (r₀ p)⁻¹).exists_le
  have hm' (p : X) (hp : p ∈ t) : 1 / (|m| + 1) ≤ r₀ p := by
    rw [one_div]
    refine (inv_le_comm₀ (by positivity) (hr₀ p (ht p hp))).2 ?_
    linarith [hm _ (Finset.mem_image_of_mem _ hp), le_abs_self m]
  have hC0 : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg fun p hp => hC p (ht p hp)
  refine ⟨∑ p ∈ t, C p + μ.real K * (|m| + 1) ^ 2, add_nonneg hC0 (by positivity), fun r hr => ?_⟩
  rcases le_total r (1 / (|m| + 1)) with h2 | h2
  · have h3 : μ {p ∈ K | s p ≤ r} ≤ ENNReal.ofReal ((∑ p ∈ t, C p) * r ^ 2) := by
      refine (measure_mono (t := ⋃ p ∈ t, {q ∈ U p | s q ≤ r}) fun q hq => ?_).trans
        ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p hp =>
          h1 p (ht p hp) r hr (h2.trans (hm' p hp))).trans_eq ?_))
      · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hKt hq.1)
        exact mem_iUnion₂.2 ⟨p, hp, hqp, hq.2⟩
      · rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun p hp =>
          mul_nonneg (hC p (ht p hp)) (sq_nonneg r)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hC0 (sq_nonneg r)), add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · refine (measureReal_mono (fun p hp => hp.1) hK.measure_lt_top.ne).trans ?_
    have h3 : 1 ≤ (|m| + 1) * r := (div_le_iff₀' (by positivity)).1 h2
    have h4 : 1 ≤ (|m| + 1) ^ 2 * r ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ h3
    rw [add_mul, mul_assoc]
    exact le_add_of_nonneg_of_le (mul_nonneg hC0 (sq_nonneg r))
      (le_mul_of_one_le_right measureReal_nonneg h4)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω K : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hK : IsCompact K) (hKΩ : ∀ p ∈ K, σ p.1 p.2 = 0 → p ∈ Ω)

include hn hn1 hv hv1 hσ hK hKΩ

/-- The volume of thin tubes about the curve in a compact set. -/
theorem IsNormalSection.exists_measureReal_le_of_isCompact : ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r →
    (volume.prod (frameVolume e)).real {p ∈ K | ‖σ p.1 p.2‖ ≤ r} ≤ C * r ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  refine VortexSurface.exists_measureReal_le_of_isCompact hK fun p hp => ?_
  by_cases h0 : σ p.1 p.2 = 0
  · exact hσ.exists_measure_tube_le hn hn1 hv hv1 (hKΩ p hp h0) h0
  · have h2 := norm_pos_iff.2 h0
    refine ⟨_, (hσ.contMDiff.continuous.norm.tendsto p).eventually_const_lt (half_lt_self h2), 0,
      ‖σ p.1 p.2‖ / 2, le_rfl, half_pos h2, fun r _ hr => ?_⟩
    rw [zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine measure_mono_null (t := ∅) (fun q hq => ?_) measure_empty
    exact absurd hq.1 (not_lt.2 (hq.2.trans hr))

/-- **The integral over a compact set** of a function that decays away from the curve. -/
theorem IsNormalSection.exists_integral_exp_le_of_isCompact {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ∫ p in K, Real.exp (-(c * ρ * ‖σ p.1 p.2‖))
      ∂(volume.prod (frameVolume e)) ≤ C / ρ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hσ.exists_measureReal_le_of_isCompact hn hn1 hv hv1 hK hKΩ
  have := isFiniteMeasure_frameVolume he
  have : IsFiniteMeasure ((volume.prod (frameVolume e)).restrict K) := ⟨by
    simpa using hK.measure_lt_top⟩
  refine ⟨2 * C / c ^ 2, by positivity, fun ρ hρ => ?_⟩
  refine (integral_exp_neg_le (C := C) (s := fun p : ℝ × Y => ‖σ p.1 p.2‖)
    hσ.contMDiff.continuous.norm.measurable (fun _ => norm_nonneg _) (mul_pos hc hρ)
      fun x hx => ?_).trans_eq (by field_simp)
  refine le_trans ?_ (hC x hx.le)
  rw [measureReal_restrict_apply' hK.measurableSet]
  refine measureReal_mono (fun p hp => ⟨hp.2, le_of_lt hp.1⟩)
    (measure_lt_top_of_subset (fun p hp => hp.1) hK.measure_lt_top.ne).ne

end SeibergWitten.VortexSurface
