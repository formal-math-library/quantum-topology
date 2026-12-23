/-
The zeros of solutions with a large perturbation and bounded mass are thick curves.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.ManyValued.FibredCoordinates
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxVolume
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants

/-!
# Solutions with bounded mass

The mass of a solution of the Seiberg-Witten equations with the perturbation `r v` near a time is
the integral of `r (1 - |α|²)`. If it is bounded, then the two-form of the zeros of `α` is near each
point a thick curve of width `1 / √r` with bounded mass.

## Main results

* `SeibergWitten.LargeField.exists_isThickCurve_of_isPath`: near a point.
* `SeibergWitten.LargeField.isThickFormAt_of_integral_le`: for sequences of solutions.
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold NNReal Quaternion RealInnerProductSpace Matrix

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' : ℝ} {U Z Z' : Set (ℂ × ℂ)}

/-- The closed set and the two-form of a thick curve matter on `U` only. -/
theorem IsThickCurve.congr {ε : ℝ} {τ τ' : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsThickCurve J K ε U Z τ) (hU : IsOpen U) (hε : 0 ≤ K * ε) (hZ : ∀ p ∈ U, p ∈ Z' ↔ p ∈ Z)
    (hτ : EqOn τ' τ U) : IsThickCurve J K ε U Z' τ' where
  contDiffOn := h.contDiffOn.congr hτ
  extDeriv_eq_zero p hp := by
    rw [(hτ.eventuallyEq_of_mem (hU.mem_nhds hp)).extDeriv_eq, h.extDeriv_eq_zero p hp]
  eq_zero p hp hpZ := by rw [hτ hp, h.eq_zero p hp fun h1 => hpZ ((hZ p hp).2 h1)]
  norm_le p hp := hτ hp ▸ h.norm_le p hp
  neg_le p hp := hτ hp ▸ h.neg_le p hp
  abs_sub_le p hp := hτ hp ▸ h.abs_sub_le p hp
  le_integral p hp hpU := by
    rw [setIntegral_congr_fun measurableSet_ball fun q hq => congrArg norm
      (hτ (hpU (ball_subset_closedBall hq)))]
    exact h.le_integral p ((hZ p (hpU (mem_closedBall_self hε))).1 hp) hpU
  exists_integral_eq p L hLU hLZ := by
    obtain ⟨m, hm⟩ := h.exists_integral_eq p L hLU fun z hz hz' =>
      hLZ z hz ((hZ _ (hLU z hz.le)).2 hz')
    refine ⟨m, hm ▸ setIntegral_congr_fun measurableSet_ball fun z hz => ?_⟩
    simp only [hτ (hLU z (mem_ball_zero_iff.1 hz).le)]

end EmbeddedContact

namespace SeibergWitten.LargeField

open EmbeddedContact VortexSurface FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y]

/-- **The volume of the points where a function is large** is bounded by its integral. -/
theorem mul_measureReal_le_integral (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {f : ℝ → Y → ℝ} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {a b l : ℝ} (hab : a ≤ b)
    (hl : 0 ≤ l) (h : ∀ t y, -l ≤ f t y) {m : ℝ} (hm : 0 ≤ m) :
    m * ((volume : Measure ℝ).prod (frameVolume e)).real {p | p.1 ∈ Ioc a b ∧ m ≤ f p.1 p.2} ≤
      (∫ t in a..b, ∫ y, f t y ∂frameVolume e) + l * ((b - a) * (frameVolume e).real univ) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := ((volume : Measure ℝ).restrict (Ioc a b)).prod (frameVolume e)
  have hμ : μ = ((volume : Measure ℝ).prod (frameVolume e)).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h1 : Integrable (fun p : ℝ × Y => f p.1 p.2) μ := by
    rw [hμ]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self le_rfl)
  have h2 : 0 ≤ᵐ[μ] fun p => f p.1 p.2 + l := ae_of_all _ fun p => by
    change 0 ≤ f p.1 p.2 + l
    linarith [h p.1 p.2]
  have h3 := mul_meas_ge_le_integral_of_nonneg h2 (h1.add (integrable_const l)) m
  rw [integral_add h1 (integrable_const l), integral_const, integral_prod _ h1] at h3
  have h4 : μ.real univ = (b - a) * (frameVolume e).real univ := by
    rw [← univ_prod_univ, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    simp [Measure.real, hab]
  rw [h4, ← intervalIntegral.integral_of_le hab, smul_eq_mul, mul_comm _ l] at h3
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm) h3
  have h5 : MeasurableSet {p : ℝ × Y | m ≤ f p.1 p.2 + l} :=
    (isClosed_le continuous_const (hf.add continuous_const)).measurableSet
  rw [Measure.real, Measure.real, hμ, Measure.restrict_apply h5]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset (inter_subset_right.trans (prod_mono
    Ioc_subset_Icc_self le_rfl)) (isCompact_Icc.prod isCompact_univ).measure_ne_top)
    (measure_mono fun p hp => ⟨?_, hp.1, mem_univ _⟩)
  exact hp.2.trans (le_add_of_nonneg_right hl)

omit [T2Space Y] in
/-- The energy of the forms of a path. -/
theorem integral_sum_deriv_sq_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {r D : ℝ} (hr : 0 ≤ r) {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) {s : ℝ}
    (hD : ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D) :
    ∫ t in s..(s + 1), ∫ y, ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 ∂frameVolume e ≤ D := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have h1 (k : Fin 3) : Continuous fun p : ℝ × Y => deriv (fun s => (z s).1 p.2 k) p.1 :=
    ContMDiff.continuous (ha.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv
  have h2 : Continuous fun p : ℝ × Y => deriv (fun s => (z s).2 p.2) p.1 :=
    ContMDiff.continuous hφ.deriv
  have h3 (t : ℝ) (y : Y) : ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 =
      ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 := by
    rw [norm_imQ_sq]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  simp only [h3] at hD
  have h5 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
    continuous_finsetSum _ fun k _ => (h1 k).pow 2
  have h4 := integral_le_of_le_mul_add he (h := fun t y => ∑ k, deriv (fun s => (z s).1 y k) t ^ 2)
    h5 (h5.add (continuous_const.mul (h2.norm.pow 2))) (by simp) le_rfl one_pos.le le_rfl
    (fun t _ y => ?_) hD
  · simpa using h4
  · rw [one_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)

end

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y]

variable {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hb in
/-- **The zeros of solutions with bounded mass** are thick curves near a point. -/
theorem exists_isThickCurve_of_isPath (hα : IsReebFrame o he α v) (x : ℝ × Y) (D E : ℝ) :
    ∃ (K : ℝ) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      IsBox (leftMul he v) (ball 0 1) Φ J ∧ Φ 0 = x ∧ (∀ u, J 0 u = I • u) ∧
      IsNearlyStandard J K (ball 0 1) ∧ ∀ r, K ≤ r → ∀ z B τ, IsPath he u v b r z →
        (∀ t y, ‖(z t).2 y‖ ≤ B ∧
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
        (∀ s, ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
          r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) →
        IsWindingForm he u v z τ →
        (∀ s ∈ Icc (x.1 - 1) (x.1 + 1), ∫ t in (s - 2)..(s + 2), ∫ y,
          r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ E) →
        IsThickCurve J K (1 / √r) (ball 0 1) {p | Φ p ∈ smallSet he u v z} (boxForm Φ τ) ∧
          ∫ p in ball 0 1, ‖boxForm Φ τ p‖ ≤ K := by
  have hv := hα.contMDiff
  have hv1 := hα.dotProduct_self
  obtain ⟨κ₁, hκ₁, h₁⟩ :=
    exists_abs_starCurvature_path_le_of_energy (he := he) hdir hn hv hv1 hb |D|
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_norm_antiSelfDual_le_of_integral_le (he := he) hdir hn hv hv1 hb
    hκ₁.le E
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨s, hs, hs1⟩ := exists_unit_section (he := he) (u := u) hdir hn hv hv1 x.2
  have hX := Flat.isInvariantStructure_leftMul hα
  obtain ⟨C, Φ, J, hΦ, hΦW, hΦ0, hJ0, hJ, hC⟩ := hX.exists_isBox_volume_le he x
    (prod_mem_nhds (Icc_mem_nhds (sub_one_lt x.1) (lt_add_one x.1)) hs1)
  have hq : ContDiffOn ℝ ∞ (fun p => s (Φ p).2) (ball 0 3) :=
    contDiffOn_family (f := fun _ => s) (isSmoothFunctionFamily_const hs) hΦ.contMDiffOn
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have h13' : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := ball_subset_closedBall.trans h13
  have hcl : closure (ball (0 : ℂ × ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨K₂, hK₂⟩ := hΦ.exists_isNearlyStandard_of_lt hX (s := 1) (by norm_num) fun q hq v =>
    (hJ q hq v).trans (by gcongr; norm_num)
  obtain ⟨K₁, hK₁⟩ := exists_isVortexSection hdir hn hv hv1 hb (U := ball 0 1)
    (hcl ▸ isCompact_closedBall _ _) (hcl ▸ h13) isOpen_ball hΦ hq (fun p hp => (hΦW hp).2) hK₂
    (max κ₁ κ₂)
  obtain ⟨K₃, hK₃⟩ := exists_isThickCurve_of_isVortexSection (max (2 * |K₁|) K₂)
  set V := (frameVolume e).real univ
  set K₄ := 4 * K₃ * C * (E + κ₃ * (4 * V))
  obtain ⟨K, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ :
      ∃ K, K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K ∧ κ₁ ≤ K ∧ κ₂ ≤ K ∧ 1 ≤ K := by
    have a₁ := abs_nonneg K₁
    have a₂ := abs_nonneg K₂
    have a₃ := abs_nonneg K₃
    have a₄ := abs_nonneg K₄
    refine ⟨|K₁| + |K₂| + |K₃| + |K₄| + κ₁ + κ₂ + 1, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [le_abs_self K₁, le_abs_self K₂, le_abs_self K₃, le_abs_self K₄]
  refine ⟨K, Φ, J, ⟨hΦ.contMDiffOn.mono h13', hΦ.injOn.mono h13',
    fun p hp => hΦ.injective_boxDeriv p (h13' hp), hΦ.contDiffOn.mono h13',
    fun p hp => hΦ.boxDeriv_apply p (h13' hp)⟩, hΦ0, hJ0, hK₂.of_le k₂,
    fun r hr z B τ hz hB hD hτ hE => ?_⟩
  have hr1 : 1 ≤ r := k₇.trans hr
  have hr0 : 0 < r := by linarith
  have hB' t y := (hB t y).1
  have hF := h₁ r (k₅.trans hr) z B hz hB' fun s =>
    (integral_sum_deriv_sq_le he hr0.le hz.smooth (hD s)).trans (by
      rw [sq]
      exact mul_le_mul (le_abs_self D) (le_mul_of_one_le_left hr0.le hr1) hr0.le (abs_nonneg D))
  have hT := hK₃ J r (ball 0 1) (lineCoordinate he u v z Φ fun p => s (Φ p).2)
    (lineConnection he u (fun t => (z t).1) Φ fun p => s (Φ p).2) (k₃.trans hr) isOpen_ball
    (hK₂.of_le (le_max_right _ _)) (IsVortexSection.of_le (hK₁ r (k₁.trans hr) z B hz hB'
      (fun t y => (hB t y).2) (fun t y k => (hF t y k).trans (by gcongr; exact le_max_left _ _))
      fun p hp => (h₂ r (k₆.trans hr) z B hz hB' hF _ (hE _ (hΦW (h13' hp)).1) _).trans
        (by gcongr; exact le_max_right _ _)) hr0 (le_max_left _ _))
  have hK₃0 : 0 ≤ K₃ := by
    have h4 := (norm_nonneg _).trans (hT.norm_le 0 (mem_ball_self one_pos))
    rwa [le_div_iff₀ (by positivity), zero_mul] at h4
  replace hT := hT.congr (Z' := {p | Φ p ∈ smallSet he u v z}) (τ' := boxForm Φ τ) isOpen_ball
    (by positivity) (fun p hp => ?_) fun p hp => ?_
  · refine ⟨hT.of_le (by positivity) k₃, le_trans ?_ k₄⟩
    let f (t : ℝ) (y : Y) : ℝ := r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
    have hf : Continuous fun p : ℝ × Y => f p.1 p.2 := continuous_const.mul (continuous_const.sub
      (ContMDiff.continuous
        (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth))))
    have hf0 (t y) : -κ₃ ≤ f t y := by
      have h4 := h₃ r hr0 z B hz hB' t y
      rw [norm_sq_spinor_eq hn hv1 t y] at h4
      have h5 : ‖alphaPath he u v z t y‖ ^ 2 ≤ 1 + κ₃ / r := by
        linarith [sq_nonneg ‖betaPath he u v z t y‖]
      have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
      rw [mul_add, mul_div_cancel₀ _ hr0.ne'] at h6
      change -κ₃ ≤ r * (1 - _)
      linarith
    have h4 := (mul_measureReal_le_integral he hf (a := x.1 - 2) (b := x.1 + 2) (by linarith)
      hκ₃.le hf0 (m := r / 4) (by positivity)).trans
      (add_le_add_left (hE x.1 ⟨by linarith, by linarith⟩) _)
    set S := {p : ℝ × Y | p.1 ∈ Ioc (x.1 - 2) (x.1 + 2) ∧ r / 4 ≤ f p.1 p.2}
    set μ := (volume : Measure ℝ).prod (frameVolume e)
    have hS : MeasurableSet S :=
      (measurable_fst measurableSet_Ioc).inter (isClosed_le continuous_const hf).measurableSet
    have := isLocallyFiniteMeasure_frameVolume he
    have hS' : S ⊆ Icc (x.1 - 2) (x.1 + 2) ×ˢ univ := fun p hp =>
      ⟨Ioc_subset_Icc_self hp.1, mem_univ _⟩
    have hSt := measure_ne_top_of_subset (μ := μ) hS'
      (isCompact_Icc.prod isCompact_univ).measure_ne_top
    have hA : ball 0 1 ∩ Φ ⁻¹' smallSet he u v z ⊆ ball 0 1 ∩ Φ ⁻¹' S := by
      rintro p ⟨hp, hp'⟩
      have h5 := (hΦW (h13' hp)).1
      have h6 : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 := hp'
      refine ⟨hp, ⟨by linarith [h5.1], by linarith [h5.2]⟩, ?_⟩
      change r / 4 ≤ r * (1 - _)
      nlinarith
    have h5 : volume.real (ball 0 1 ∩ Φ ⁻¹' smallSet he u v z) ≤ C * μ.real S :=
      (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hSt)
        ((measure_mono hA).trans (hC S hS))).trans_eq ENNReal.toReal_mul
    have h6 : ∫ p in ball 0 1, ‖boxForm Φ τ p‖ =
        ∫ p in ball 0 1 ∩ Φ ⁻¹' smallSet he u v z, ‖boxForm Φ τ p‖ :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball inter_subset_left
        fun p hp => by rw [hT.eq_zero p hp.1 fun h => hp.2 ⟨hp.1, h⟩, norm_zero]
    have h7 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun p => ‖boxForm Φ τ p‖)
      (C := K₃ * r) ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top) fun p
        (hp : p ∈ ball (0 : ℂ × ℂ) 1 ∩ Φ ⁻¹' smallSet he u v z) => by
        rw [norm_norm]
        refine (hT.norm_le p hp.1).trans_eq ?_
        rw [div_pow, one_pow, Real.sq_sqrt hr0.le, div_div_eq_mul_div, div_one]
    rw [← h6] at h7
    refine ((le_abs_self _).trans h7).trans
      ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_)
    calc _ = 4 * K₃ * C * (r / 4 * μ.real S) := by ring
      _ ≤ K₄ := by
        refine mul_le_mul_of_nonneg_left (h4.trans_eq ?_) (by positivity)
        ring
  · change _ ↔ ‖_‖ ^ 2 < 3 / 4
    rw [norm_lineCoordinate (q := fun p => s (Φ p).2) hn hv1 (hΦW (h13' hp)).2]
    rfl
  · exact hτ Φ _ _ isOpen_ball hΦ.contMDiffOn hq (fun p hp => (hΦW hp).2) p (h13' hp)

variable {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsPath he u v b (r n) (z n))
  (hB : ∀ n, ∃ B, ∀ t y, ‖(z n t).2 y‖ ≤ B ∧
    gradientNorm he u (fun t => (z n t).1) (fun t => (z n t).2) t y ≤ B)
  {D : ℝ} (hD : ∀ n s, ∫ t in s..(s + 1), ∫ y,
    (‖imQ fun k => deriv (fun s => (z n s).1 y k) t‖ ^ 2 +
      r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r n)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsWindingForm he u v (z n) (τ n))

include hdir hn hb hr hz hB hD hτ in
/-- **Solutions with bounded mass** have thick zeros. -/
theorem isThickFormAt_of_integral_le (hα : IsReebFrame o he α v) {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, ∃ E : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, ∫ t in (a n + s)..(a n + s + 1), ∫ y,
      r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2) ∂frameVolume e ≤ E) (x : ℝ × Y) :
    IsThickFormAt (leftMul he v) (fun n => smallSet he u v (z n)) τ a x := by
  obtain ⟨E, hE⟩ := ha (|x.1| + 3)
  obtain ⟨K, Φ, J, hΦ, hΦ0, hJ0, hJ, h⟩ := exists_isThickCurve_of_isPath hdir hn hb hα x D (4 * E)
  have hr0 n : 0 < max (r n) 1 := lt_max_of_lt_right one_pos
  refine ⟨K, fun n => 1 / √(max (r n) 1), Φ, J, hΦ, hΦ0, hJ0, hJ, fun n => by
    have := hr0 n
    positivity, ?_, ?_⟩
  · simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun n => le_max_left _ _) hr))
  filter_upwards [hE, hr.eventually_ge_atTop 1, hr.eventually_ge_atTop K] with n hE h1 hK
  obtain ⟨B, hB⟩ := hB n
  have h2 := h (r n) hK (fun t => z n (t + a n)) B _ ((hz n).comp_add_const (a n))
    (fun t y => ⟨(hB (t + a n) y).1, ?_⟩) (fun s => ?_) ((hτ n).comp_raise (a n)) fun s hs => ?_
  · have h3 : boxForm Φ (fun p => τ n (raise (a n) p)) =
        boxForm (fun p => raise (a n) (Φ p)) (τ n) := funext fun p => by
      rw [boxForm, boxForm, boxDeriv_raise]
    rw [h3] at h2
    simp only [max_eq_left h1]
    exact h2
  · exact (gradientNorm_comp_add_const (fun t => (z n t).1) (fun t => (z n t).2) (a n) t y).trans_le
      (hB (t + a n) y).2
  · have h3 (t y k) : deriv (fun s => (z n (s + a n)).1 y k) t =
        deriv (fun s => (z n s).1 y k) (t + a n) :=
      deriv_comp_add_const (fun s => (z n s).1 y k) (a n) t
    have h4 (t y) : deriv (fun s => (z n (s + a n)).2 y) t =
        deriv (fun s => (z n s).2 y) (t + a n) :=
      deriv_comp_add_const (fun s => (z n s).2 y) (a n) t
    simp only [h3, h4]
    rw [intervalIntegral.integral_comp_add_right fun t => ∫ y, (‖imQ fun k =>
      deriv (fun s => (z n s).1 y k) t‖ ^ 2 + r n * ‖deriv (fun s => (z n s).2 y) t‖ ^ 2)
        ∂frameVolume e, add_right_comm]
    exact hD n (s + a n)
  · let g (t : ℝ) : ℝ := ∫ y, r n * (1 - ‖alphaPath he u v (z n) t y‖ ^ 2) ∂frameVolume e
    have hg : Continuous g := MonopoleFloer.continuous_integral_frameVolume he
      (G := fun p => r n * (1 - ‖alphaPath he u v (z n) p.1 p.2‖ ^ 2))
      (continuous_const.mul (continuous_const.sub (ContMDiff.continuous
        (isSmoothFunctionFamily_norm_sq
          (isSmoothFunctionFamily_alphaPath hdir hα.contMDiff (hz n).smooth)))))
    have h3 := intervalIntegral.sum_integral_adjacent_intervals (n := 4) (μ := volume)
      (a := fun i : ℕ => a n + (s - 2 + i)) fun i _ => hg.intervalIntegrable _ _
    have h4 : ∫ t in (s - 2)..(s + 2), g (t + a n) ≤ 4 * E := by
      rw [intervalIntegral.integral_comp_add_right g]
      refine (Eq.trans ?_ h3.symm).trans_le
        ((Finset.sum_le_card_nsmul _ _ E fun i hi => ?_).trans_eq (by simp))
      · congr 1 <;> push_cast <;> ring
      · have h5 : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hi)
        have h6 := hE (s - 2 + i) ⟨by linarith [hs.1, neg_abs_le x.1, i.cast_nonneg (α := ℝ)],
          by linarith [hs.2, le_abs_self x.1]⟩
        rwa [add_assoc, add_assoc, ← Nat.cast_succ] at h6
    exact h4

end SeibergWitten.LargeField
