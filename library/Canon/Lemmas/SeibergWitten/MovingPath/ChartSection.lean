/-
Unit sections in charts, and the mass of the zeros of a solution.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartIntegral
import Canon.Lemmas.SeibergWitten.MovingPath.LineBounds
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection

/-!
# Sections in charts

Let a field move slowly. In small charts the line bundle of its vacuum has a unit section. The zeros
of a solution, as a multiple of this section, have bounded mass if the defect has.

## Main results

* `SeibergWitten.MovingPath.norm_fderiv_comp_le_derivSize`: functions in coordinates.
* `SeibergWitten.MovingPath.exists_unit_section_of_convex`: unit sections.
* `SeibergWitten.MovingPath.exists_integral_windingForm_le`: the mass of the zeros.
-/

open EmbeddedContact Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative of a function on `ℝ × Y` in coordinates. -/
theorem norm_fderiv_comp_le_derivSize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) (x : ℂ × ℂ) :
    ‖fderiv ℝ (fun q => f (Φ q).1 (Φ q).2) p x‖ ≤
      derivSize e 1 f (Φ p).1 (Φ p).2 * ‖boxQuaternion he Φ p x‖ := by
  rw [(hasFDerivAt_comp_box he hf hΦ).fderiv, sum_apply]
  have h1 (i : Option (Fin 3)) : ‖boxComponent he Φ p i x‖ ≤ ‖boxQuaternion he Φ p x‖ := by
    rw [← inner_boxQuaternion]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [norm_pathUnit, mul_one]
  calc _ ≤ ∑ i, ‖pathDeriv e i f (Φ p).1 (Φ p).2‖ * ‖boxQuaternion he Φ p x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (h1 i) (norm_nonneg _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_derivSize_pathDeriv_le 0 f _ _) (norm_nonneg _)

section Unit

variable [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **Unit sections** of the line bundle of the vacuum exist in small charts. -/
theorem exists_unit_section_of_convex (D : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (l : ℝ → Y → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y) (C : ℝ), IsOpen V → Convex ℝ V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ x, ‖boxQuaternion he Φ p x‖ ≤ C * ‖x‖) →
    (∀ p ∈ V, ∀ p' ∈ V, C * ‖p' - p‖ ≤ c) →
    ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q V ∧ ∀ p ∈ V, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
  obtain ⟨M, hM0, hM⟩ := exists_derivSize_const_le he hdir 1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, ‖imQ w‖ ≤ N * ‖w‖ := imQCLM.bound
  refine ⟨1 / (N * (|D| + M) + 1), by positivity, fun l v V Φ C hV hVc hΦ hv hC => ?_⟩
  obtain rfl | ⟨p₀, hp₀⟩ := V.eq_empty_or_nonempty
  · exact ⟨0, contDiffOn_empty, fun p hp => hp.elim⟩
  have hv1 p (hp : p ∈ V) := (hv p hp).1.eventually_dotProduct_self.self_of_nhds
  refine exists_unit_section hdir hn (hv p₀ hp₀).1.smooth_direction hΦ hv1 hp₀ fun p hp => ?_
  have hΦ' {p} (hp : p ∈ V) := (hΦ.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans ((hv p₀ hp₀).2 (1, 0))
  have h1 {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) {B : ℝ} (hB : 0 ≤ B)
      (h : ∀ p ∈ V, derivSize e 1 f (Φ p).1 (Φ p).2 ≤ B) :
      ‖imQ (f (Φ p).1 (Φ p).2) - imQ (f (Φ p₀).1 (Φ p₀).2)‖ ≤ N * (B * (C * ‖p - p₀‖)) := by
    have h2 := hVc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun q => f (Φ q).1 (Φ q).2) (C := B * C) (fun p hp =>
        (hasFDerivAt_comp_box he hf (hΦ' hp)).differentiableAt) (fun p hp =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) hp₀ hp
    · rw [← mul_assoc B]
      refine (congrArg norm (map_sub imQCLM _ _).symm).trans_le ((hN' _).trans ?_)
      exact mul_le_mul_of_nonneg_left h2 hN.le
    · refine (norm_fderiv_comp_le_derivSize (he := he) hf (hΦ' hp) x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (h p hp) ((hv p hp).2 x) (norm_nonneg _) hB
  have h2 := h1 (hv p₀ hp₀).1.smooth_direction (abs_nonneg D) fun p hp =>
    (derivSize_mono (by norm_num) _ _ _).trans
      ((hv p hp).1.derivSize_direction_le.trans (le_abs_self D))
  have h3 := h1 (LargeField.isSmoothFunctionFamily_const hdir) hM0 fun p _ => hM _ _
  have h4 := hC p₀ hp₀ p hp
  have h5 : N * (|D| + M) * (C * ‖p - p₀‖) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

end Unit

/-- The defect is integrable in coordinates. -/
theorem integrableOn_defect {D κ r : ℝ} (hr : 1 ≤ r) {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hV2 : V ⊆ ball 0 2)
    {Φ : ℂ × ℂ → ℝ × Y} (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V)
    (hz : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) :
    IntegrableOn (fun p => r * |defect l z (Φ p).1 (Φ p).2|) V := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : ContinuousOn (fun p => r * |defect l z (Φ p).1 (Φ p).2|) V := fun p hp =>
    continuousWithinAt_const.mul (((contDiffOn_family (hz p hp).1.smooth_length
      hΦ).continuousOn.sub ((contDiffOn_family (f := fun t => (z t).2) (hz p hp).2.smooth.2
        hΦ).continuousOn.norm.pow 2)).abs p hp)
  refine IntegrableOn.of_bound ((measure_mono hV2).trans_lt measure_ball_lt_top)
    (h1.aestronglyMeasurable hV.measurableSet) (r * (|D| + |κ|))
    (ae_restrict_of_forall_mem hV.measurableSet fun p hp => ?_)
  have h2 := (hz p hp).2.defect_nonneg
  have h3 : κ / r ≤ |κ| := (div_le_div_of_nonneg_right (le_abs_self κ) hr0.le).trans
    (div_le_self (abs_nonneg κ) hr)
  have h4 : defect l z (Φ p).1 (Φ p).2 ≤ |D| := (sub_le_self _ (sq_nonneg _)).trans
    ((hz p hp).1.length_bounds.2.2.trans (le_abs_self D))
  rw [norm_mul, Real.norm_of_nonneg hr0.le, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [abs_nonneg D],
    by linarith [abs_nonneg κ]⟩) hr0.le

/-- **The mass of the zeros** of a solution is bounded if its defect is. -/
theorem exists_integral_windingForm_le (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (D κ K K' : ℝ) : ∃ C, ∀ r, 1 ≤ r → ∀ l v z V Φ J q, IsOpen V → V ⊆ ball 0 2 →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
    ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| ≤ K →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    IsVortexSection J K' r V w A → ∫ p in V, ‖windingForm w A p‖ ≤ C := by
  set a := 4 * (32 * K' ^ 2 + |K'|) * |D| with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨a * ((1 + |κ|) * |K| + κ ^ 2 * volume.real (ball (0 : ℂ × ℂ) 2)),
    fun r hr l v z V Φ J q hV hV2 hΦ hq hz hK => ?_⟩
  intro w A hw
  have hr0 : 0 < r := one_pos.trans_le hr
  have hVm : volume V < ⊤ := (measure_mono hV2).trans_lt measure_ball_lt_top
  have h1 {p} (hp : p ∈ V) : r * |1 - ‖w p‖ ^ 2| ≤
      |D| * ((1 + |κ|) * (r * |defect l z (Φ p).1 (Φ p).2|) + κ ^ 2) := by
    obtain ⟨h3, h4⟩ := hz p hp
    obtain ⟨-, hl, -⟩ := h3.length_bounds
    have hv := h3.eventually_dotProduct_self.self_of_nhds
    have h5 := norm_sq_eq (φ := (z (Φ p).1).2 (Φ p).2) hv (hn (Φ p).2)
    have h6 : 1 - ‖w p‖ ^ 2 = (defect l z (Φ p).1 (Φ p).2 +
        ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2) / l (Φ p).1 (Φ p).2 := by
      rw [norm_fieldCoordinate hn hv (hq p hp).1 (hq p hp).2, div_pow, Real.sq_sqrt hl.le,
        eq_div_iff hl.ne', sub_mul, div_mul_cancel₀ _ hl.ne', defect, h5]
      simp only [alphaField, betaField]
      ring
    have h7 := h4.norm_sq_betaField_le
    set δ := defect l z (Φ p).1 (Φ p).2
    set b := ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2
    have hb : 0 ≤ b := sq_nonneg _
    have h8 : r * (κ / r) = κ := mul_div_cancel₀ κ hr0.ne'
    have h9 : r * (|δ| + b) ≤ (1 + |κ|) * (r * |δ|) + κ ^ 2 := by
      have h10 : κ * δ ≤ |κ| * (r * |δ|) := (le_abs_self _).trans (by
        rw [abs_mul]
        gcongr
        exact le_mul_of_one_le_left (abs_nonneg δ) hr)
      have h11 : κ * (κ / r) ≤ κ ^ 2 := by
        rw [sq, mul_div_assoc']
        exact div_le_self (mul_self_nonneg κ) hr
      linarith
    have h10 : 1 ≤ |D| * l (Φ p).1 (Φ p).2 :=
      h3.one_le.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hl.le)
    rw [h6, abs_div, abs_of_pos hl, mul_div_assoc', div_le_iff₀ hl]
    calc r * |δ + b| ≤ r * (|δ| + b) := by
          gcongr
          exact (abs_add_le δ b).trans_eq (by rw [abs_of_nonneg hb])
      _ ≤ 1 * ((1 + |κ|) * (r * |δ|) + κ ^ 2) := by rwa [one_mul]
      _ ≤ |D| * l (Φ p).1 (Φ p).2 * ((1 + |κ|) * (r * |δ|) + κ ^ 2) := by gcongr
      _ = _ := by ring
  have h2 {p} (hp : p ∈ V) : ‖windingForm w A p‖ ≤
      a * ((1 + |κ|) * (r * |defect l z (Φ p).1 (Φ p).2|) + κ ^ 2) := by
    refine (hw.norm_windingForm_le_mul hV hr0 hp).trans ?_
    rw [ha, mul_assoc _ |D|]
    exact mul_le_mul (by gcongr; exact le_abs_self K') (h1 hp) (by positivity) (by positivity)
  have h3 := integrableOn_defect hr hV hV2 hΦ hz
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((h3.const_mul _).add (integrableOn_const hVm.ne)).const_mul a)
      (ae_restrict_of_forall_mem hV.measurableSet fun p => h2)).trans ?_
  rw [integral_const_mul, integral_add' (h3.const_mul _) (integrableOn_const hVm.ne),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real V)]
  gcongr
  · exact hK.trans (le_abs_self K)
  · exact measure_ball_lt_top.ne

end SeibergWitten.MovingPath
