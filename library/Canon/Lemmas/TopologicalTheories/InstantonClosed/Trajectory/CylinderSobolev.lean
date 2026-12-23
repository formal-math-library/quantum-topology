/-
The Sobolev inequality with fourth powers on the cylinder over a closed framed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# The Sobolev inequality on the cylinder

Integrals over `ℝ × M` are iterated: over the slices and then over time.  For a smooth function on
the cylinder that vanishes outside a bounded interval of time the integral of the fourth power is
bounded by the square of that of the squares of it and of its first derivatives: on a slice the
fourth powers lie between third and sixth powers, one derivative in time bounds the supremum over
the slices of the third powers, and Sobolev on the slices bounds the sixth powers.

## Main results

* `FarTopology.InstantonClosed.integrable_slices`, `integral_slices_mono`: iterated integrals.
* `FarTopology.InstantonClosed.exists_integral_pow_four_cylinder_le`: the inequality.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- The integrals over the slices of a continuous function form a continuous function. -/
theorem continuous_slices {F : ℝ → M → ℝ} (hF : Continuous fun p : ℝ × M => F p.1 p.2) :
    Continuous fun t => ∫ x, F t x ∂frameVolume e.toFun := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e.toFun)
    (f := F) hF (isCompact_univ (X := M))

omit [T2Space M] in
/-- The integrals over the slices of a continuous function vanishing outside a bounded interval
of time are integrable in time. -/
theorem integrable_slices {F : ℝ → M → ℝ} (hF : Continuous fun p : ℝ × M => F p.1 p.2)
    {a b : ℝ} (h0 : ∀ t ∉ Icc a b, ∀ x, F t x = 0) :
    Integrable fun t => ∫ x, F t x ∂frameVolume e.toFun :=
  (continuous_slices hF).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc a b) isCompact_Icc fun t ht => by simp [h0 t ht])

omit [T2Space M] in
/-- Iterated integrals are monotone. -/
theorem integral_slices_mono {F G : ℝ → M → ℝ} (hF : Continuous fun p : ℝ × M => F p.1 p.2)
    (hG : Continuous fun p : ℝ × M => G p.1 p.2) {a b : ℝ}
    (hF0 : ∀ t ∉ Icc a b, ∀ x, F t x = 0) (hG0 : ∀ t ∉ Icc a b, ∀ x, G t x = 0)
    (h : ∀ t x, F t x ≤ G t x) :
    ∫ t, ∫ x, F t x ∂frameVolume e.toFun ≤ ∫ t, ∫ x, G t x ∂frameVolume e.toFun :=
  integral_mono (integrable_slices hF hF0) (integrable_slices hG hG0) fun t =>
    integral_mono (integrable_of_continuous e.isFrame (hF.comp (Continuous.prodMk_right t)))
      (integrable_of_continuous e.isFrame (hG.comp (Continuous.prodMk_right t))) (h t)

omit [T2Space M] in
/-- Iterated integrals are additive. -/
theorem integral_slices_add {F G : ℝ → M → ℝ} (hF : Continuous fun p : ℝ × M => F p.1 p.2)
    (hG : Continuous fun p : ℝ × M => G p.1 p.2) {a b : ℝ}
    (hF0 : ∀ t ∉ Icc a b, ∀ x, F t x = 0) (hG0 : ∀ t ∉ Icc a b, ∀ x, G t x = 0) :
    ∫ t, ∫ x, F t x + G t x ∂frameVolume e.toFun =
      (∫ t, ∫ x, F t x ∂frameVolume e.toFun) + ∫ t, ∫ x, G t x ∂frameVolume e.toFun := by
  rw [← integral_add (integrable_slices hF hF0) (integrable_slices hG hG0)]
  exact integral_congr_ae (ae_of_all _ fun t => integral_add
    (integrable_of_continuous e.isFrame (hF.comp (Continuous.prodMk_right t)))
    (integrable_of_continuous e.isFrame (hG.comp (Continuous.prodMk_right t))))

omit [CompactSpace M] [T2Space M] in
/-- A constant factor comes out of an iterated integral. -/
theorem integral_slices_const_mul (c : ℝ) (F : ℝ → M → ℝ) :
    ∫ t, ∫ x, c * F t x ∂frameVolume e.toFun = c * ∫ t, ∫ x, F t x ∂frameVolume e.toFun := by
  simp only [integral_const_mul]

variable (e) in
/-- **Sobolev on a slice**: one derivative in square mean bounds the sixth powers. -/
theorem exists_integral_pow_six_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ∫ x, f x ^ 6 ∂frameVolume e.toFun ≤ (C * ((∫ x, f x ^ 2
      ∂frameVolume e.toFun) + ∑ i, ∫ x, frameDeriv e.toFun i f x ^ 2
        ∂frameVolume e.toFun)) ^ 3 := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := ℝ)
    finrank_euclideanSpace_fin e.isFrame (p := 6) le_rfl
  refine ⟨8 * (C : ℝ) ^ 2, by positivity, fun f hf => ?_⟩
  have hd := fun i => memLp_two_of_continuous e.isFrame
    (contMDiff_frameDeriv' e.isFrame i hf).continuous
  have hm := memLp_two_of_continuous e.isFrame hf.continuous
  obtain ⟨h6m, h6⟩ := hC f _ hm hd fun i =>
    isWeakFrameDeriv_frameDeriv e.isFrame i (hf.of_le (by simp))
  have hne : ∀ i, eLpNorm (frameDeriv e.toFun i f) 2 (frameVolume e.toFun) ≠ ⊤ :=
    fun i => (hd i).eLpNorm_ne_top
  have hs : ∑ i, eLpNorm (frameDeriv e.toFun i f) 2 (frameVolume e.toFun) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => (hd i).eLpNorm_lt_top).ne
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hm.eLpNorm_ne_top, hs⟩)) h6
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hm.eLpNorm_ne_top hs,
    ENNReal.toReal_sum fun i _ => hne i] at h
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (6 : ℝ) ∂frameVolume e.toFun :=
    integral_nonneg fun _ => by positivity
  have hsix : (eLpNorm f 6 (frameVolume e.toFun)).toReal ^ 6 =
      ∫ x, f x ^ 6 ∂frameVolume e.toFun := by
    rw [h6m.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast,
      ← Real.rpow_mul hI]
    norm_num [(by decide : Even 6).pow_abs]
  set T := meanNorm e.toFun f + ∑ i, meanNorm e.toFun (frameDeriv e.toFun i f) with hT
  have hT2 : T ^ 2 ≤ 8 * ((∫ x, f x ^ 2 ∂frameVolume e.toFun) +
      ∑ i, ∫ x, frameDeriv e.toFun i f x ^ 2 ∂frameVolume e.toFun) := by
    have h2 : ∀ {g : M → ℝ}, Continuous g →
        meanNorm e.toFun g ^ 2 = ∫ x, g x ^ 2 ∂frameVolume e.toFun := fun hg => by
      rw [meanNorm_sq e.isFrame hg]
      simp [sq_abs]
    have hs3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => meanNorm e.toFun (frameDeriv e.toFun i f))
    simp only [Finset.card_univ, Fintype.card_fin] at hs3
    push_cast at hs3
    rw [← h2 hf.continuous,
      Finset.sum_congr rfl fun i _ => (h2 (contMDiff_frameDeriv' e.isFrame i hf).continuous).symm]
    nlinarith [sq_nonneg (meanNorm e.toFun f -
      ∑ i, meanNorm e.toFun (frameDeriv e.toFun i f)),
      sq_nonneg (meanNorm e.toFun f), Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        sq_nonneg (meanNorm e.toFun (frameDeriv e.toFun i f))]
  rw [← hsix]
  calc (eLpNorm f 6 (frameVolume e.toFun)).toReal ^ 6 ≤ ((C : ℝ) * T) ^ 6 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg h 6
    _ = ((C : ℝ) ^ 2 * T ^ 2) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hT2 (by positivity)).trans_eq (by ring)) 3

/-- The three-term mean inequality: fourth powers lie between third and sixth powers. -/
theorem pow_four_le_third_sixth {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    3 * s ^ 4 ≤ 2 * r * s ^ 3 + s ^ 6 / r ^ 2 := by
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < r ^ 2), add_mul,
    div_mul_cancel₀ _ (by positivity)]
  nlinarith [mul_nonneg (pow_nonneg hs 3) (mul_nonneg (sq_nonneg (r - s))
    (by linarith : (0 : ℝ) ≤ 2 * r + s))]

variable (e) in
/-- On a slice the fourth powers are bounded by the third powers and one derivative. -/
theorem exists_integral_pow_four_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ∀ κ > 0, ∫ x, |f x| ^ 3 ∂frameVolume e.toFun ≤ κ ^ 3 →
      ∫ x, f x ^ 4 ∂frameVolume e.toFun ≤ κ ^ 2 * (C * ((∫ x, f x ^ 2 ∂frameVolume e.toFun) +
        ∑ i, ∫ x, frameDeriv e.toFun i f x ^ 2 ∂frameVolume e.toFun)) := by
  obtain ⟨c, hc0, hc⟩ := exists_integral_pow_six_le e
  refine ⟨c, hc0, fun f hf κ hκ h3 => ?_⟩
  set S := (∫ x, f x ^ 2 ∂frameVolume e.toFun) +
    ∑ i, ∫ x, frameDeriv e.toFun i f x ^ 2 ∂frameVolume e.toFun
  have hS0 : 0 ≤ S := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ℓ := c * S + η / κ ^ 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hr : 0 < ℓ / κ := by positivity
  have h6 : ∫ x, f x ^ 6 ∂frameVolume e.toFun ≤ ℓ ^ 3 :=
    (hc f hf).trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 3)
  have i4 : Integrable (fun x => f x ^ 4) (frameVolume e.toFun) :=
    integrable_of_continuous e.isFrame (hf.continuous.pow 4)
  have i3 : Integrable (fun x => |f x| ^ 3) (frameVolume e.toFun) :=
    integrable_of_continuous e.isFrame (hf.continuous.abs.pow 3)
  have i6 : Integrable (fun x => f x ^ 6) (frameVolume e.toFun) :=
    integrable_of_continuous e.isFrame (hf.continuous.pow 6)
  have hint : 3 * ∫ x, f x ^ 4 ∂frameVolume e.toFun ≤
      2 * (ℓ / κ) * (∫ x, |f x| ^ 3 ∂frameVolume e.toFun) +
        (∫ x, f x ^ 6 ∂frameVolume e.toFun) / (ℓ / κ) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add (i3.const_mul _) (i6.div_const _)]
    refine integral_mono (i4.const_mul 3) ((i3.const_mul _).add (i6.div_const _)) fun x => ?_
    have := pow_four_le_third_sixth (abs_nonneg (f x)) hr
    rwa [(by decide : Even 4).pow_abs, (by decide : Even 6).pow_abs] at this
  have h1 : 2 * (ℓ / κ) * (∫ x, |f x| ^ 3 ∂frameVolume e.toFun) ≤ 2 * (ℓ * κ ^ 2) :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by field_simp)
  have h2 : (∫ x, f x ^ 6 ∂frameVolume e.toFun) / (ℓ / κ) ^ 2 ≤ ℓ * κ ^ 2 :=
    (div_le_div_of_nonneg_right h6 (by positivity)).trans_eq (by field_simp)
  have h4 : ℓ * κ ^ 2 = κ ^ 2 * (c * S) + η := by
    rw [hℓ, add_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  linarith

/-- On a slice the third powers are bounded by the fourth powers and the squares of the
derivative in time of the whole cylinder. -/
theorem integral_abs_pow_three_le {f : ℝ → M → ℝ} {a b : ℝ} (hf : IsSmoothFamily f)
    (h0 : ∀ t ∉ Icc a b, ∀ x, f t x = 0) {m : ℝ} (hm : 0 < m) (t : ℝ) :
    ∫ x, |f t x| ^ 3 ∂frameVolume e.toFun ≤
      3 / 2 * (m * (∫ s, ∫ x, f s x ^ 4 ∂frameVolume e.toFun) +
        (∫ s, ∫ x, deriv (fun r => f r x) s ^ 2 ∂frameVolume e.toFun) / m) := by
  set μ := frameVolume e.toFun
  set ft := fun t x => deriv (fun s => f s x) t
  have hfc : Continuous fun p : ℝ × M => f p.1 p.2 := hf.continuous
  have htc : Continuous fun p : ℝ × M => ft p.1 p.2 := (contMDiff_timeDeriv hf).continuous
  set K := fun t x => 3 * |f t x| * f t x * ft t x
  have hKc : Continuous fun p : ℝ × M => K p.1 p.2 := by fun_prop
  have hd : ∀ t, HasDerivAt (fun s => ∫ x, |f s x| ^ 3 ∂μ) (∫ x, K t x ∂μ) t := by
    refine hasDerivAt_integral_family e (fun t => ?_) hKc fun t x => ?_
    · exact ((hfc.comp (Continuous.prodMk_right t)).abs).pow 3
    · have h1 : HasDerivAt (fun y : ℝ => |y| ^ 3) (3 * |f t x| * f t x) (f t x) := by
        have := hasDerivAt_abs_rpow (f t x) (p := ((3 : ℕ) : ℝ)) (by norm_num)
        simp only [Real.rpow_natCast] at this
        convert this using 1
        norm_num
      exact h1.comp t ((contDiff_time hf x).differentiable (by simp) t).hasDerivAt
  set s₀ := min a t - 1
  have hs₀ : s₀ ∉ Icc a b := fun h => by linarith [h.1, min_le_left a t]
  have hFTC : ∫ s in s₀..t, ∫ x, K s x ∂μ = ∫ x, |f t x| ^ 3 ∂μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((continuous_slices hKc).intervalIntegrable _ _)]
    simp [h0 s₀ hs₀]
  set G := fun t x => 3 / 2 * (m * f t x ^ 4 + ft t x ^ 2 / m)
  have hGc : Continuous fun p : ℝ × M => G p.1 p.2 := by fun_prop
  have ht0 : ∀ t ∉ Icc a b, ∀ x, ft t x = 0 := fun t ht x => by
    have : (fun s => f s x) =ᶠ[𝓝 t] fun _ => 0 :=
      eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => h0 s hs x
    simp only [ft, this.deriv_eq, deriv_const]
  have hG0 : ∀ t ∉ Icc a b, ∀ x, G t x = 0 := fun t ht x => by
    simp [G, h0 t ht x, ht0 t ht x]
  have hle : ∀ s x, K s x ≤ G s x := fun s x => by
    have hm' : 0 ≤ (m * |f s x| * f s x - ft s x) ^ 2 / m := by positivity
    have e1 : (m * |f s x| * f s x - ft s x) ^ 2 / m =
        m * (|f s x| ^ 2 * f s x ^ 2) - 2 * (|f s x| * f s x * ft s x) + ft s x ^ 2 / m := by
      field_simp
      ring
    rw [e1, sq_abs] at hm'
    simp only [K, G]
    nlinarith [hm']
  have hts : s₀ ≤ t := by linarith [min_le_right a t]
  have hsplit : ∫ s, ∫ x, G s x ∂μ = 3 / 2 * (m * (∫ s, ∫ x, f s x ^ 4 ∂μ) +
      (∫ s, ∫ x, ft s x ^ 2 ∂μ) / m) := by
    simp only [G, integral_const_mul]
    rw [integral_slices_add (F := fun s x => m * f s x ^ 4) (G := fun s x => ft s x ^ 2 / m)
      (by fun_prop) (by fun_prop) (a := a) (b := b)
      (fun s hs x => by simp [h0 s hs x]) (fun s hs x => by simp [ht0 s hs x])]
    simp only [μ, integral_const_mul, integral_div]
  rw [← hFTC, ← hsplit]
  refine (intervalIntegral.integral_mono_on hts ((continuous_slices hKc).intervalIntegrable _ _)
    ((continuous_slices hGc).intervalIntegrable _ _) fun s _ =>
      integral_mono (integrable_of_continuous e.isFrame (hKc.comp (Continuous.prodMk_right s)))
        (integrable_of_continuous e.isFrame (hGc.comp (Continuous.prodMk_right s))) (hle s)).trans
          ?_
  rw [intervalIntegral.integral_of_le hts]
  exact setIntegral_le_integral (integrable_slices hGc hG0)
    (ae_of_all _ fun s => integral_nonneg fun x => by positivity)

variable (e) in
/-- **The Sobolev inequality on the cylinder.** -/
theorem exists_integral_pow_four_cylinder_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → M → ℝ) (a b : ℝ),
    IsSmoothFamily f → (∀ t ∉ Icc a b, ∀ x, f t x = 0) →
      ∫ t, ∫ x, f t x ^ 4 ∂frameVolume e.toFun ≤ C * (∫ t, ∫ x, f t x ^ 2 +
        deriv (fun s => f s x) t ^ 2 + ∑ i, frameDeriv e.toFun i (f t) x ^ 2
          ∂frameVolume e.toFun) ^ 2 := by
  obtain ⟨c, hc0, hc⟩ := exists_integral_pow_four_le e
  refine ⟨3 * (c + 1) ^ 2, by positivity, fun f a b hf h0 => ?_⟩
  set μ := frameVolume e.toFun
  set ft := fun t x => deriv (fun s => f s x) t
  have hfc : Continuous fun p : ℝ × M => f p.1 p.2 := hf.continuous
  have htc : Continuous fun p : ℝ × M => ft p.1 p.2 := (contMDiff_timeDeriv hf).continuous
  have hic : ∀ i, Continuous fun p : ℝ × M => frameDeriv e.toFun i (f p.1) p.2 := fun i =>
    (contMDiff_deriv_family e hf i).continuous
  set E := fun t x => f t x ^ 2 + ft t x ^ 2 + ∑ i, frameDeriv e.toFun i (f t) x ^ 2
  have hEc : Continuous fun p : ℝ × M => E p.1 p.2 := by fun_prop
  have ht0 : ∀ t ∉ Icc a b, ∀ x, ft t x = 0 := fun t ht x => by
    have : (fun s => f s x) =ᶠ[𝓝 t] fun _ => 0 :=
      eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => h0 s hs x
    simp only [ft, this.deriv_eq, deriv_const]
  have hi0 : ∀ t ∉ Icc a b, ∀ i x, frameDeriv e.toFun i (f t) x = 0 := fun t ht i x => by
    rw [show f t = fun _ => (0 : ℝ) from funext (h0 t ht)]
    exact frameDeriv_fun_const e.toFun i (0 : ℝ) x
  have hE0 : ∀ t ∉ Icc a b, ∀ x, E t x = 0 := fun t ht x => by
    simp [E, h0 t ht x, ht0 t ht x, hi0 t ht]
  change ∫ t, ∫ x, f t x ^ 4 ∂μ ≤ _ * (∫ t, ∫ x, E t x ∂μ) ^ 2
  set D := ∫ t, ∫ x, E t x ∂μ
  set X := ∫ t, ∫ x, f t x ^ 4 ∂μ
  have hX0 : 0 ≤ X := integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hD0 : 0 ≤ D := integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hK : ∀ m > 0, ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ 3 / 2 * (m * X + D / m) := by
    intro m hm t
    refine (integral_abs_pow_three_le (e := e) hf h0 hm t).trans ?_
    gcongr
    refine integral_slices_mono (F := fun s x => ft s x ^ 2) (htc.pow 2) hEc (a := a) (b := b)
      (fun s hs x => by simp [ht0 s hs x]) hE0 fun s x => ?_
    simp only [E, ft]
    nlinarith [sq_nonneg (f s x), Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      sq_nonneg (frameDeriv e.toFun i (f s) x)]
  have hX : ∀ κ > 0, (∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ κ ^ 3) → X ≤ κ ^ 2 * ((c + 1) * D) := by
    intro κ hκ hκK
    have hpt : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ κ ^ 2 * ((c + 1) * ∫ x, E t x ∂μ) := by
      intro t
      refine (hc (f t) (contMDiff_slice hf t) κ hκ (hκK t)).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
        (by positivity) (by positivity)) (by positivity)
      have hi : ∀ i, Integrable (fun x => frameDeriv e.toFun i (f t) x ^ 2) μ := fun i =>
        integrable_of_continuous e.isFrame (((hic i).comp (Continuous.prodMk_right t)).pow 2)
      have hf2 : Integrable (fun x => f t x ^ 2) μ :=
        integrable_of_continuous e.isFrame ((hfc.comp (Continuous.prodMk_right t)).pow 2)
      rw [← integral_finsetSum _ fun i _ => hi i,
        ← integral_add hf2 (integrable_finsetSum _ fun i _ => hi i)]
      exact integral_mono (hf2.add (integrable_finsetSum _ fun i _ => hi i))
        (integrable_of_continuous e.isFrame (hEc.comp (Continuous.prodMk_right t)))
        fun x => by simp only [E]; nlinarith [sq_nonneg (ft t x)]
    have i4 : Integrable fun t => ∫ x, f t x ^ 4 ∂μ :=
      integrable_slices (F := fun t x => f t x ^ 4) (by fun_prop) (a := a) (b := b)
        fun t ht x => by simp [h0 t ht x]
    refine (integral_mono i4 (((integrable_slices hEc hE0).const_mul _).const_mul _) hpt).trans
      (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul]
  -- the choice of the parameters
  rcases hX0.eq_or_lt with hX' | hXpos
  · rw [← hX']
    positivity
  rcases hD0.eq_or_lt with hD' | hDpos
  · obtain ⟨κ, hκ, hκ3⟩ : ∃ κ > (0 : ℝ), 3 / 2 * (1 * X + D / 1) ≤ κ ^ 3 :=
      ⟨3 / 2 * X + 1, by positivity, by
        rw [← hD']
        nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ 3 / 2 * X + 1) (three_ne_zero (α := ℕ))]⟩
    have := hX κ hκ fun t => (hK 1 one_pos t).trans hκ3
    rw [← hD', mul_zero, mul_zero] at this
    linarith
  set m := √(D / X) with hm
  have hm0 : 0 < m := by positivity
  set κ := (3 / 2 * (m * X + D / m)) ^ ((3 : ℕ) : ℝ)⁻¹
  have hκ0 : 0 < κ := by positivity
  have hκ3 : κ ^ 3 = 3 / 2 * (m * X + D / m) :=
    Real.rpow_inv_natCast_pow (by positivity) three_ne_zero
  have h1 := hX κ hκ0 fun t => (hK m hm0 t).trans hκ3.ge
  have h2 : X ^ 3 ≤ (3 / 2 * (m * X + D / m)) ^ 2 * ((c + 1) * D) ^ 3 := by
    refine (pow_le_pow_left₀ hX0 h1 3).trans_eq ?_
    rw [← hκ3]
    ring
  have hmm : m ^ 2 = D / X := Real.sq_sqrt (by positivity)
  have h3 : (3 / 2 * (m * X + D / m)) ^ 2 = 9 * D * X := by
    have hmX : m ^ 2 * X = D := by rw [hmm, div_mul_cancel₀ _ hXpos.ne']
    have : D / m = m * X := by rw [div_eq_iff hm0.ne', ← hmX]; ring
    rw [this, ← hmX]
    ring
  rw [h3] at h2
  have h4 : X ^ 2 ≤ 9 * (c + 1) ^ 3 * D ^ 4 := by
    nlinarith [h2, hXpos]
  refine (pow_le_pow_iff_left₀ hX0 (by positivity) two_ne_zero).1 (h4.trans ?_)
  rw [mul_pow, mul_pow, show (D ^ 2) ^ 2 = D ^ 4 by ring]
  gcongr ?_ * _
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ c + 1) (by norm_num : 3 ≤ 4)]

end FarTopology.InstantonClosed
