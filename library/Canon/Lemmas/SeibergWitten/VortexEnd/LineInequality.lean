/-
An integral inequality for solutions of the linearised equation near the zeros of a field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NormalCoordinates
import Canon.Lemmas.SeibergWitten.VortexEnd.LineChart
import Canon.Lemmas.SeibergWitten.VortexEnd.RayInequality
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroCutoffs

/-!
# Bounded solutions near the zeros of a field

In flat coordinates near a zero of a field the surface is the product of the time and a line. There
the linearised equation is the Cauchy-Riemann equation with a conjugate term of
`SeibergWitten.VortexEnd.integral_ray_le`. So the mass of its bounded solutions near the zeros is
small, compared with the mass where functions cut off the zeros.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_lineFunction`: solutions along a line.
* `SeibergWitten.VortexEnd.StillSet.integral_line_le`: the inequality along the lines.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexPosition
open SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Functions that vanish off a part of a bounded set. -/
private theorem integral_mul_sq_le {β D : ℝ → ℝ} {g : ℝ × ℝ → ℂ} {U T : Set ℝ} {M c : ℝ}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) (hT : MeasurableSet (U ∩ T))
    (hβ : Continuous β) (hβi : Integrable fun t => β t ^ 2) (hg : ContinuousOn g (univ ×ˢ U))
    (hM : ∀ p, ‖g p‖ ≤ M) (hD : ∀ x ∈ U ∩ T, D x ^ 2 ≤ c) (hD0 : ∀ x ∈ U \ T, D x = 0) :
    ∫ x in U, ∫ t, (D x * β t * ‖g (t, x)‖) ^ 2 ≤
      c * ∫ x in U ∩ T, ∫ t, (β t * ‖g (t, x)‖) ^ 2 := by
  let G (x : ℝ) : ℝ := ∫ t, (β t * ‖g (t, x)‖) ^ 2
  have h1 (x : ℝ) : ∫ t, (D x * β t * ‖g (t, x)‖) ^ 2 = D x ^ 2 * G x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => by ring)
  have h2 (t x : ℝ) : ‖(β t * ‖g (t, x)‖) ^ 2‖ ≤ M ^ 2 * β t ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
    gcongr
    exact hM _
  have hG0 (x : ℝ) : 0 ≤ G x := integral_nonneg fun t => sq_nonneg _
  have hGc : ContinuousOn G U := by
    refine continuousOn_of_dominated (bound := fun t => M ^ 2 * β t ^ 2) (fun x hx => ?_)
      (fun x _ => .of_forall fun t => h2 t x) (hβi.const_mul _) (.of_forall fun t => ?_)
    · have k1 : Continuous fun t => g (t, x) := continuousOn_univ.1 (hg.comp (f := fun t => (t, x))
        (by fun_prop) fun t _ => ⟨mem_univ t, hx⟩)
      exact ((hβ.mul k1.norm).pow 2).aestronglyMeasurable
    · exact (continuousOn_const.mul (hg.comp (f := fun x => (t, x)) (by fun_prop)
        fun x hx => ⟨mem_univ t, hx⟩).norm).pow 2
  have hGi : IntegrableOn G (U ∩ T) :=
    .of_bound (hUb.subset inter_subset_left).measure_lt_top
      ((hGc.mono inter_subset_left).aestronglyMeasurable hT) (∫ t, M ^ 2 * β t ^ 2)
      (.of_forall fun x => norm_integral_le_of_norm_le (hβi.const_mul _)
        (.of_forall fun t => h2 t x))
  simp only [h1]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU (inter_subset_left (t := T))
    fun x hx => by rw [hD0 x ⟨hx.1, fun hT => hx.2 ⟨hx.1, hT⟩⟩, zero_pow two_ne_zero, zero_mul],
    ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (sq_nonneg _) (hG0 x))
    (hGi.const_mul c) ((ae_restrict_iff' hT).2 (.of_forall fun x hx =>
      mul_le_mul_of_nonneg_right (hD x hx) (hG0 x)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- The part of a quaternion across the line. -/
theorem FlatChart.norm_frame_add (p : ℂ × ℂ) :
    ‖Z.frame p + imQ Z.line * Z.frame p * imQ Z.line‖ = 2 * ‖p.2‖ := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have h2 := hf.imQ_mul_imQ
  have h3 : imQ Z.side * imQ Z.line = -(imQ Z.line * imQ Z.side) := by
    rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero,
      ← cross_anticomm Z.line]
    change _ + imQCLM (-_) = -(_ + imQCLM _)
    rw [map_neg, neg_zero, Quaternion.coe_zero, zero_add, zero_add]
  have h4 : Z.frame p + imQ Z.line * Z.frame p * imQ Z.line = (2 : ℝ) • Z.frame (0, p.2) := by
    have k1 (r : ℝ) : (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := by
      rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
    have k2 : imQ Z.line * (imQ Z.line * imQ Z.side) = -imQ Z.side := by
      rw [← mul_assoc, h1, neg_one_mul]
    rw [Z.frame_apply, Z.frame_apply, ← h2, k1, k1]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1, neg_mul,
      mul_assoc, h3, mul_neg, k2]
    simp
    module
  have h5 := Z.norm_frame_sq (0, p.2)
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at h5
  rw [h4, norm_smul, Real.norm_ofNat,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5]

/-- The derivative of the direction of the field across the line. -/
private theorem FlatChart.hasDerivAt_direction {s : ℝ} (hs : (s, 0) ∈ Z.source)
    (h0 : 0 < Z.length s) (b : ℂ) :
    let W (q : ℝ × ℂ) : Fin 3 → ℝ := (√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)
    let A := 2 * I * acrossField Z.length Z.rate (s, b) / Z.length s
    HasDerivAt (fun r : ℝ => W (s, r • b)) (A.re • Z.side + A.im • (Z.line ⨯₃ Z.side)) 0 := by
  intro W A
  have hf := Z.isFlatLine.isFlatRegion
  set η : Fin 3 → ℝ := A.re • Z.side + A.im • (Z.line ⨯₃ Z.side) with hη
  set c := Z.length s with hc
  -- the field on a line across
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, F (Z.toFun (s, r • b)) = c • (Z.line + r • η) := by
    have k1 : Tendsto (fun r : ℝ => ((s, r • b) : ℝ × ℂ)) (𝓝 0) (𝓝 (s, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [k1.eventually_mem (hf.isOpen.mem_nhds hs)] with r hr
    have k2 : 2 * I * acrossField Z.length Z.rate (s, r • b) = (c * r : ℝ) * A := by
      have k3 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
      simp only [A, acrossField, ← hc]
      simp
      field_simp
    rw [Z.isFlatLine.field_apply _ hr, k2, re_ofReal_mul, im_ofReal_mul]
    module
  have h2 : Z.line ⬝ᵥ η = 0 := by
    simp [hη, hf.dotProduct_eq_zero]
  have h3 : HasDerivAt (fun r : ℝ => (√(1 + r ^ 2 * (η ⬝ᵥ η)))⁻¹ • (Z.line + r • η)) η 0 := by
    have k1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 * (η ⬝ᵥ η)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (η ⬝ᵥ η)).const_add 1
    have k2 := ((k1.sqrt (by simp)).inv (by simp)).smul
      (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add Z.line)
    exact k2.congr_deriv (by simp)
  refine h3.congr_of_eventuallyEq (h1.mono fun r hr => ?_)
  have k1 : F (Z.toFun (s, r • b)) ⬝ᵥ F (Z.toFun (s, r • b)) =
      c ^ 2 * (1 + r ^ 2 * (η ⬝ᵥ η)) := by
    rw [hr]
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, h2,
      dotProduct_comm η, hf.dotProduct_line, smul_eq_mul]
    ring
  change (√(F (Z.toFun (s, r • b)) ⬝ᵥ F (Z.toFun (s, r • b))))⁻¹ • F (Z.toFun (s, r • b)) = _
  rw [k1, hr, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq h0.le, smul_smul, mul_inv, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]

private theorem FlatChart.injective_frame : Function.Injective Z.frame :=
  (injective_iff_map_eq_zero _).2 fun y hy => norm_le_zero_iff.1 (by
    simpa [hy] using (Z.norm_frame_bounds y).1)

/-- The linearised equation in flat coordinates. -/
private theorem FlatChart.equation {w : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)} {O : Set Y}
    {V : ℝ × Y → ℍ[ℝ]} (hV : IsNormalSolutionOver he w S O V) {x : ℝ} (hx : (x, 0) ∈ Z.source)
    (hx0 : 0 < Z.length x) (hw : ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℂ), ∀ t,
      w t (Z.toFun q) = (√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)) {h : ℝ × ℝ → ℂ}
    (hS : ∀ᶠ s in 𝓝 x, Z.toFun (s, 0) ∈ O ∧ ∀ t, (t, Z.toFun (s, 0)) ∈ S ∧
      ∃ a, Z.frame (a, h (t, s)) = V (t, Z.toFun (s, 0))) (t : ℝ) :
    ContDiffAt ℝ ∞ h (t, x) ∧ fderiv ℝ h (t, x) (0, 1) = I * fderiv ℝ h (t, x) (1, 0) +
      2 * I * Z.rate / Z.length x * conj (h (t, x)) -
        (deriv Z.length x / Z.length x * (h (t, x)).re : ℝ) := by
  have h1 : ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℂ), q ∈ Z.source ∧ (∀ t,
      w t (Z.toFun q) = (√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)) ∧
        Z.toFun (q.1, 0) ∈ O ∧ ∀ t, (t, Z.toFun (q.1, 0)) ∈ S ∧
          ∃ a, Z.frame (a, h (t, q.1)) = V (t, Z.toFun (q.1, 0)) :=
    (Z.isFlatLine.isFlatRegion.isOpen.eventually_mem hx).and (hw.and
      ((continuous_fst.tendsto ((x, 0) : ℝ × ℂ)).eventually hS))
  obtain ⟨a, ⟨K, J, hax⟩, h2, ha⟩ := ((Z.eventually_isAxisChart hx hx0).and
    ((eventually_forall_line h1 2).and self_mem_nhdsWithin)).exists
  have ha : 0 < a := ha
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h3 := hax t w {q | ∃ s, (s, 0) ∈ Z.source ∧ Z.toFun (s, 0) = q.2} fun p hp => by
    obtain ⟨k1, k2, -⟩ := h2 p (ball_subset_closedBall hp)
    refine ⟨k2 _, ?_, fun hp => ⟨x + a * p.1.im, ?_, ?_⟩⟩
    · rintro ⟨s, k3, k4⟩
      have k5 := congrArg Prod.snd (Z.isFlatLine.injOn k3 k1 k4)
      simpa [ha'] using k5.symm
    · simpa [hp] using k1
    · simp [hp, lineBox]
  have hb {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ((ζ, 0) : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_closedBall_zero_iff]
    simpa [Prod.norm_def] using (hζ.trans one_lt_two).le
  have hl (ζ : ℂ) : Z.lineBox t x a (ζ, 0) = (t + a * ζ.re, Z.toFun (x + a * ζ.im, 0)) := by
    simp [lineBox]
  obtain ⟨g, hg⟩ := hV.exists_isNormalFunction h3 fun ζ hζ => by
    obtain ⟨-, -, k3, k4⟩ := h2 _ (hb hζ)
    rw [hl]
    exact ⟨(k4 _).1, k3⟩
  -- the function in the coordinates
  have h4 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : h (t + a * ζ.re, x + a * ζ.im) = a • g ζ := by
    obtain ⟨b, hb'⟩ := hg.exists_eq ζ hζ
    obtain ⟨k1, -, -, k4⟩ := h2 _ (hb hζ)
    obtain ⟨b', k5⟩ := (k4 (t + a * ζ.re)).2
    rw [Z.boxQuaternion_lineBox (he := he) k1, hl, ← k5, smul_apply, ← map_smul] at hb'
    exact (congrArg Prod.snd (Z.injective_frame hb')).symm
  have h5 : HasFDerivAt (fun p : ℝ × ℝ => a⁻¹ • equivRealProdCLM.symm (p - (t, x)))
      (a⁻¹ • (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (t, x) :=
    ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp (t, x)
      ((hasFDerivAt_id (t, x)).sub_const (t, x))).const_smul a⁻¹
  have h6 : h =ᶠ[𝓝 (t, x)] fun p => a • g (a⁻¹ • equivRealProdCLM.symm (p - (t, x))) := by
    have k1 := h5.continuousAt.tendsto
    rw [sub_self, map_zero, smul_zero] at k1
    filter_upwards [k1.eventually_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))] with p hp
    rw [← h4 _ hp]
    congr 1
    ext <;> simp [equivRealProdCLM_symm_apply, ha.ne']
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h7 : h (t, x) = a • g 0 := by simpa using h6.self_of_nhds
  set A := 2 * I * acrossField Z.length Z.rate (x, h (t, x)) / Z.length x with hA
  have h8 : (fderiv ℝ J (0, 0) (0, g 0) (1, 0)).2 = A := by
    have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
    have k1 : HasDerivAt (fun r : ℝ => ((0, r • g 0) : ℂ × ℂ)) (0, g 0) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const (g 0))
    have k2 : HasFDerivAt J (fderiv ℝ J (0, 0)) (0, 0) :=
      ((h3.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hb0)).differentiableAt
        (by simp)).hasFDerivAt
    have k3 := Z.frame.hasFDerivAt.comp_hasDerivAt 0
      ((k2.comp_hasDerivAt_of_eq 0 k1 (by simp)).clm_apply (hasDerivAt_const 0 ((1, 0) : ℂ × ℂ)))
    have k4 := imQCLM.hasFDerivAt.comp_hasDerivAt 0 (Z.hasDerivAt_direction hx hx0 (h (t, x)))
    have k5 : ∀ᶠ r : ℝ in 𝓝 0, ((0, r • g 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 :=
      k1.continuousAt.eventually_mem (by rw [zero_smul]; exact isOpen_ball.mem_nhds hb0)
    have k6 := k3.unique (k4.congr_of_eventuallyEq (k5.mono fun r hr => by
      obtain ⟨m1, m2, -⟩ := h2 _ (ball_subset_closedBall hr)
      have m3 := h3.boxQuaternion_apply _ hr (1, 0)
      have m4 : ((x + a * ((0 : ℂ), r • g 0).1.im, a * ((0 : ℂ), r • g 0).2) : ℝ × ℂ) =
          (x, r • h (t, x)) := by
        rw [h7, smul_comm]
        simp
      have m5 := m2 (Z.lineBox t x a (0, r • g 0)).1
      rw [m4] at m5
      rw [Z.boxQuaternion_lineBox (he := he) m1, smul_apply, smul_apply, mul_smul_comm,
        show Z.frame (1, 0) = 1 by simp [frame_apply], mul_one] at m3
      refine (smul_right_injective _ ha.ne' m3).trans (congrArg imQ (Eq.trans ?_ m5))
      rw [← m4]
      rfl))
    rw [map_zero, add_zero] at k6
    have k7 : Z.frame (0, A) = imQCLM (A.re • Z.side + A.im • (Z.line ⨯₃ Z.side)) := by
      rw [frame_apply, map_add, map_smul, map_smul, zero_re, zero_im, Quaternion.coe_zero,
        zero_smul, zero_add, zero_add]
      rfl
    exact congrArg Prod.snd (Z.injective_frame (k6.trans k7.symm))
  have h9 := hg.wirtingerBar_eq 0 h0
  have h10 : ContDiffAt ℝ ∞ g 0 := hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h0)
  have h11 : a⁻¹ • equivRealProdCLM.symm ((t, x) - (t, x)) = 0 := by simp
  have h12 : HasFDerivAt h _ (t, x) := (((h11 ▸ (h10.differentiableAt (by simp)).hasFDerivAt :
    HasFDerivAt g (fderiv ℝ g 0) (a⁻¹ • equivRealProdCLM.symm ((t, x) - (t, x)))).comp (t, x)
      h5).const_smul a).congr_of_eventuallyEq h6
  refine ⟨?_, ?_⟩
  · exact (((h11 ▸ h10 : ContDiffAt ℝ ∞ g (a⁻¹ • equivRealProdCLM.symm ((t, x) - (t, x)))).comp
      (t, x) ((equivRealProdCLM.symm.contDiff.comp (contDiff_id.sub
        contDiff_const)).const_smul a⁻¹).contDiffAt).const_smul a).congr_of_eventuallyEq h6
  · rw [h12.fderiv]
    rw [h8, StableMappingClass.Moduli.wirtingerBar] at h9
    have k1 : A = 2 * I * (Z.rate * conj (h (t, x)) +
        I / 2 * (deriv Z.length x * (h (t, x)).re)) / Z.length x := by simp [A, acrossField]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_inv_smul₀ ha.ne']
    have k3 : equivRealProdCLM.symm (0, 1) = I := by simp [equivRealProdCLM_symm_apply]
    have k4 : equivRealProdCLM.symm (1, 0) = 1 := by simp [equivRealProdCLM_symm_apply]
    change fderiv ℝ g 0 (equivRealProdCLM.symm (0, 1)) =
      I * fderiv ℝ g 0 (equivRealProdCLM.symm (1, 0)) + _ - _
    rw [k3, k4]
    push_cast
    rw [k1] at h9
    linear_combination -2 * I * h9 + (fderiv ℝ g 0 I -
      2 * I * Z.rate / Z.length x * conj (h (t, x)) +
        (1 - I ^ 2) * ((deriv Z.length x : ℝ) / Z.length x * (h (t, x)).re)) * I_sq

/-- A function with support in flat coordinates, on the line. -/
private theorem FlatChart.exists_lineCutoff {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ Z.toFun '' Z.region) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x ∈ tsupport ψ, (x, 0) ∈ Z.region ∧ Z.toFun (x, 0) ∈ tsupport χ) ∧
      ∀ x, (x, 0) ∈ Z.region → ψ x = χ (Z.toFun (x, 0)) ∧
        deriv ψ x ^ 2 ≤ ∑ k, frameDeriv e k χ (Z.toFun (x, 0)) ^ 2 := by
  classical
  have hf := Z.isFlatLine.isFlatRegion
  let ψ (x : ℝ) : ℝ := if (x, 0) ∈ Z.region then χ (Z.toFun (x, 0)) else 0
  have hi : Continuous fun x : ℝ => ((x, 0) : ℝ × ℂ) := by fun_prop
  have hC : IsCompact (closure Z.region ∩ Z.toFun ⁻¹' tsupport χ) :=
    Z.isCompact_closure.of_isClosed_subset ((hf.contMDiffOn.continuousOn.mono
      Z.closure_subset).preimage_isClosed_of_isClosed isClosed_closure (isClosed_tsupport χ))
        inter_subset_left
  let K : Set ℝ := {x | (x, 0) ∈ closure Z.region ∩ Z.toFun ⁻¹' tsupport χ}
  have hK : IsCompact K := (hC.image continuous_fst).of_isClosed_subset (hC.isClosed.preimage hi)
    fun x hx => ⟨_, hx, rfl⟩
  have hKr (x : ℝ) (hx : x ∈ K) : (x, 0) ∈ Z.region := by
    obtain ⟨q, hq, hqx⟩ := hs hx.2
    rwa [← Z.isFlatLine.injOn (Z.closure_subset (subset_closure hq)) (Z.closure_subset hx.1) hqx]
  have hψK : Function.support ψ ⊆ K := fun x hx => by
    by_cases h : (x, 0) ∈ Z.region
    · have h1 : χ (Z.toFun (x, 0)) ≠ 0 := by simpa [ψ, h] using hx
      exact ⟨subset_closure h, subset_tsupport χ h1⟩
    · exact absurd (if_neg h) hx
  have hψK' : tsupport ψ ⊆ K := closure_minimal hψK hK.isClosed
  have h1 (x : ℝ) (hx : (x, 0) ∈ Z.region) : ψ =ᶠ[𝓝 x] fun x => χ (Z.toFun (x, 0)) := by
    filter_upwards [hi.continuousAt.eventually_mem (Z.isOpen_region.mem_nhds hx)] with y hy
    exact if_pos hy
  have h2 (x : ℝ) (hx : (x, 0) ∈ Z.region) : ContDiffAt ℝ ∞ (fun p => χ (Z.toFun p)) (x, 0) :=
    ((hχ _).comp _ (hf.contMDiffAt (Z.closure_subset (subset_closure hx)))).contDiffAt
  refine ⟨ψ, contDiff_iff_contDiffAt.2 fun x => ?_,
    hK.of_isClosed_subset (isClosed_tsupport ψ) hψK',
    fun x hx => ⟨hKr x (hψK' hx), (hψK' hx).2⟩, fun x hx => ⟨if_pos hx, ?_⟩⟩
  · by_cases hx : x ∈ K
    · exact (ContDiffAt.comp (g := fun p => χ (Z.toFun p)) x (h2 x (hKr x hx))
        (contDiff_prodMk_left 0).contDiffAt).congr_of_eventuallyEq (h1 x (hKr x hx))
    · refine contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 ?_)
      exact fun h => hx (hψK' h)
  · have h3 : deriv ψ x = ∑ k, Z.line k * frameDeriv e k χ (Z.toFun (x, 0)) := by
      have k1 := ((h2 x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℂ)))
      have k2 : ((1, 0) : ℝ × ℂ) =
          ∑ k, Z.line k • (Z.line k, (⟨Z.side k, (Z.line ⨯₃ Z.side) k⟩ : ℂ)) := by
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simpa [dotProduct, Prod.fst_sum] using hf.dotProduct_line.symm
        · simpa [dotProduct, Prod.snd_sum] using hf.dotProduct_eq_zero.symm
        · simpa [dotProduct, Prod.snd_sum] using (dot_self_cross Z.line Z.side).symm
      rw [(h1 x hx).deriv_eq]
      refine k1.deriv.trans ?_
      rw [k2, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, hf.frameDeriv_apply (Z.closure_subset (subset_closure hx))
        (hχ.mdifferentiableAt (by simp))]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Z.line
      fun k => frameDeriv e k χ (Z.toFun (x, 0))
    have h5 : ∑ k, Z.line k ^ 2 = 1 := by simpa [dotProduct, sq] using hf.dotProduct_line
    rwa [h5, one_mul, ← h3] at h4

variable {J : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}

/-- **Solutions of the linearised equation** along a line are functions in flat coordinates. -/
theorem StillSet.exists_lineFunction {Z' : Set (ℝ × Y)} {O : Set Y} {X : ℝ × Y → ℍ[ℝ]}
    (hX : IsNormalSolutionOver he (N.unitField v) Z' O X) (j : J)
    (h : ∀ x, (x, 0) ∈ (N.chart j).region → 0 < (N.chart j).length x →
      (N.chart j).toFun (x, 0) ∈ O ∧ ∀ t, (t, (N.chart j).toFun (x, 0)) ∈ Z') :
    let U := {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}
    ∃ g : ℝ × ℝ → ℂ,
      (∀ t x, ∃ a, (N.chart j).frame (a, g (t, x)) = X (t, (N.chart j).toFun (x, 0))) ∧
      ContDiffOn ℝ ∞ g (univ ×ˢ U) ∧ ∀ t, ∀ x ∈ U, fderiv ℝ g (t, x) (0, 1) =
        I * fderiv ℝ g (t, x) (1, 0) + 2 * I * (N.chart j).rate / (N.chart j).length x *
          conj (g (t, x)) - (deriv (N.chart j).length x / (N.chart j).length x *
            (g (t, x)).re : ℝ) := by
  intro U
  have h1 : Function.Surjective (N.chart j).frame :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (N.chart j).frame.toLinearMap)
      (by simp [Quaternion.finrank_eq_four]) |>.1 (N.chart j).injective_frame
  choose E hE using h1
  let g (p : ℝ × ℝ) : ℂ := (E (X (p.1, (N.chart j).toFun (p.2, 0)))).2
  have hUo : IsOpen U := (N.chart j).isOpen_region.preimage (by fun_prop) |>.inter
    (isOpen_lt continuous_const (N.chart j).isFlatLine.contDiff.continuous)
  have heq (t : ℝ) (x : ℝ) (hx : x ∈ U) := (N.chart j).equation hX (h := g)
    ((N.chart j).closure_subset (subset_closure hx.1)) hx.2 (by
      filter_upwards [(N.chart j).isOpen_region.mem_nhds hx.1] with q hq t
      exact N.unitField_eq (subset_closure hq) v t) (by
      filter_upwards [hUo.mem_nhds hx] with s hs
      exact ⟨(h s hs.1 hs.2).1, fun t => ⟨(h s hs.1 hs.2).2 t, _, hE _⟩⟩) t
  exact ⟨g, fun t x => ⟨_, hE _⟩, fun p hp => (heq p.1 p.2 hp.2).1.contDiffWithinAt,
    fun t x hx => (heq t x hx).2⟩

/-- **Bounded solutions along the lines** of the flat coordinates are small near the zeros: most of
their mass is where they are not cut off. -/
theorem StillSet.integral_line_le (hN : N.IsSlow (1 / 10)) {δ : ℝ} {χ : J → Y → ℝ}
    (hχ : N.AreCutoffs δ χ) {Z' : Set (ℝ × Y)} {O : Set Y} {X : ℝ × Y → ℍ[ℝ]}
    (hX : ∃ M, ∀ p, ‖X p‖ ≤ M) (hX' : IsNormalSolutionOver he (N.unitField v) Z' O X) (j : J)
    (h : ∀ x, (x, 0) ∈ (N.chart j).region → 0 < (N.chart j).length x →
      (N.chart j).toFun (x, 0) ∈ O ∧ ∀ t, (t, (N.chart j).toFun (x, 0)) ∈ Z') :
    ∃ γ > 0, ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t, |deriv β t| ≤ γ * β t) →
      (Integrable fun t => β t ^ 2) →
      let U := {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}
      let f (x t : ℝ) : ℝ := let V := X (t, (N.chart j).toFun (x, 0))
        (β t * ‖V + imQ (N.chart j).line * V * imQ (N.chart j).line‖) ^ 2
      ∫ x in U, ∫ t, χ j ((N.chart j).toFun (x, 0)) ^ 2 * f x t ≤ δ ^ 2 *
        ∫ x in U ∩ {x | (N.chart j).toFun (x, 0) ∈ tsupport (χ j) ∧
          ¬∀ᶠ y in 𝓝 ((N.chart j).toFun (x, 0)), χ j y = 1}, ∫ t, f x t := by
  obtain ⟨M, hM⟩ := hX
  have hf := (N.chart j).isFlatLine.isFlatRegion
  have hle := (N.chart j).isFlatLine.contDiff
  -- the function in the coordinates
  obtain ⟨g, hgX, hgU, heq⟩ := N.exists_lineFunction hX' j h
  have hg (x t : ℝ) : let V := X (t, (N.chart j).toFun (x, 0))
      ‖V + imQ (N.chart j).line * V * imQ (N.chart j).line‖ = 2 * ‖g (t, x)‖ := by
    obtain ⟨a, ha⟩ := hgX t x
    exact ha ▸ (N.chart j).norm_frame_add _
  have hgM (p : ℝ × ℝ) : ‖g p‖ ≤ M := by
    obtain ⟨a, ha⟩ := hgX p.1 p.2
    have k1 := ((N.chart j).norm_frame_bounds (a, g p)).1
    rw [ha] at k1
    exact (norm_snd_le _).trans (k1.trans (hM _))
  obtain ⟨ψ, hψ, hψc, hψs, hψ'⟩ := (N.chart j).exists_lineCutoff (hχ.contMDiff j)
    (hχ.tsupport_subset j)
  obtain ⟨Λ, hΛ, c₀, hc₀, hslow⟩ := hχ.exists_slow j
  refine ⟨Λ⁻¹ / 10, by positivity, fun β hβ hβ' hβi => ?_⟩
  intro U f
  have hUo : IsOpen U := (N.chart j).isOpen_region.preimage (by fun_prop) |>.inter
    (isOpen_lt continuous_const hle.continuous)
  have key := integral_ray_le (m := (N.chart j).rate) (c := (N.chart j).length) (β := β) (ψ := ψ)
    (U := U) (κ := Λ⁻¹) (h := g) (by positivity) hUo hle hψ hψc
      (fun x hx => by
        obtain ⟨k1, k2⟩ := hψs x hx
        refine ⟨fun hxU => ⟨hxU.2, ?_, ?_⟩, fun hxU => ?_⟩
        · rw [inv_mul_le_iff₀ hΛ]
          exact (le_abs_self _).trans (hslow _ k1 k2).1
        · linarith [(hN j).1 x]
        · have k3 : 0 ≤ (N.chart j).length x :=
            closure_minimal (fun y hy => hy.2.le) (isClosed_le continuous_const hle.continuous) hxU
          rcases k3.eq_or_lt with k3 | k3
          · obtain ⟨n, C, hC⟩ := N.exists_pow_le j
            have k4 := hC _ (subset_closure k1)
            rw [← k3, abs_zero, mul_zero] at k4
            obtain rfl : x = 0 := by
              by_contra hx0
              exact (pow_pos (abs_pos.2 hx0) n).not_ge k4
            exact .inr ⟨rfl, k3.symm⟩
          · exact .inl ⟨k1, k3⟩) hβ
      (fun t => by linarith [hβ' t]) hβi hgU ⟨M, hgM⟩ heq
  set T : Set ℝ := {x | (N.chart j).toFun (x, 0) ∈ tsupport (χ j) ∧
    ¬∀ᶠ y in 𝓝 ((N.chart j).toFun (x, 0)), χ j y = 1} with hT
  let G (x : ℝ) : ℝ := ∫ t, (β t * ‖g (t, x)‖) ^ 2
  have k1 : ∫ x in U, ∫ t, χ j ((N.chart j).toFun (x, 0)) ^ 2 * f x t =
      4 * ∫ x in U, ∫ t, (ψ x * β t * ‖g (t, x)‖) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hUo.measurableSet fun x hx => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [f]
    rw [hg, (hψ' x hx.1).1]
    ring
  have k2 : ∫ x in U ∩ T, ∫ t, f x t = 4 * ∫ x in U ∩ T, G x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [G]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [f]
    rw [hg]
    ring
  have k3 : ∫ x in U, ∫ t, (deriv ψ x * β t * ‖g (t, x)‖) ^ 2 ≤
      3 * (δ / Λ) ^ 2 * ∫ x in U ∩ T, G x := by
    have m1 : ContinuousOn (fun x => (N.chart j).toFun (x, 0)) U :=
      hf.contMDiffOn.continuousOn.comp (by fun_prop) fun x hx =>
        (N.chart j).closure_subset (subset_closure hx.1)
    have m2 : MeasurableSet (U ∩ T) := by
      have n1 : IsClosed (tsupport (χ j) ∩ {y | ∀ᶠ z in 𝓝 y, χ j z = 1}ᶜ) :=
        (isClosed_tsupport _).inter isOpen_setOfPred_eventually_nhds.isClosed_compl
      have n2 := hUo.measurableSet.diff (m1.isOpen_inter_preimage hUo n1.isOpen_compl).measurableSet
      rwa [preimage_compl, sdiff_self_inter, sdiff_compl] at n2
    refine integral_mul_sq_le hUo.measurableSet ?_ m2 hβ.continuous hβi
      hgU.continuousOn hgM (fun x hx => ?_) fun x hx => ?_
    · exact ((N.chart j).isCompact_closure.image continuous_fst).isBounded.subset
        fun x hx => ⟨_, subset_closure hx.1, rfl⟩
    · refine (hψ' x hx.1.1).2.trans ((Finset.sum_le_card_nsmul _ _ ((δ / Λ) ^ 2)
        fun k _ => ?_).trans_eq (by simp))
      have n1 := (hslow _ hx.1.1 hx.2.1).2 (by simpa using hc₀) hx.1.2 k
      exact sq_le_sq' (neg_le_of_abs_le n1) (le_of_abs_le n1)
    · have n1 : ∃ c, χ j =ᶠ[𝓝 ((N.chart j).toFun (x, 0))] fun _ => c := by
        by_cases n2 : (N.chart j).toFun (x, 0) ∈ tsupport (χ j)
        · exact ⟨1, not_not.1 fun n3 => hx.2 ⟨n2, n3⟩⟩
        · exact ⟨0, notMem_tsupport_iff_eventuallyEq.1 n2⟩
      obtain ⟨c, n1⟩ := n1
      have n2 (k : Fin 3) : frameDeriv e k (χ j) ((N.chart j).toFun (x, 0)) = 0 := by
        rw [frameDeriv, n1.mfderiv_eq, mfderiv_const]
        rfl
      have n3 := (hψ' x hx.1.1).2
      simp only [n2] at n3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using n3) (sq_nonneg _))
  rw [k1, k2]
  have k4 := key.trans k3
  have k5 : 3 * (δ / Λ) ^ 2 * ∫ x in U ∩ T, G x = 3 * Λ⁻¹ ^ 2 * (δ ^ 2 * ∫ x in U ∩ T, G x) := by
    ring
  linarith [le_of_mul_le_mul_left (k4.trans_eq k5) (by positivity)]

end SeibergWitten.VortexEnd
