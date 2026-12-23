/-
Coordinates along the lines of flat coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSection

/-!
# Coordinates along a line

In flat coordinates near a zero of a field there is a line on which the field has the direction of
the line or the opposite one. Where it has the direction of the line, the product of the line with
the time is a holomorphic surface. The flat coordinates on a small scale are coordinates along this
surface in the sense of `SeibergWitten.MovingPath.IsAxisChart`, with one bound for all times. A
surface that ends at the zeros of the field is this one near the zeros.

## Main definitions

* `SeibergWitten.VortexEnd.FlatChart.lineBox`: these coordinates.
* `SeibergWitten.VortexEnd.FlatChart.frame`: the frame of the flat coordinates and the time.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.mem_surface_iff`: the surface near a zero.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.eventually_isAxisChart`: coordinates along it.
-/

open Complex Filter Metric SeibergWitten.LargeField SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- Coordinates about the point `x` of the line of `Z` at the time `t`, on the scale `a`. -/
def FlatChart.lineBox (t x a : ℝ) (p : ℂ × ℂ) : ℝ × Y :=
  (t + a * p.1.re, Z.toFun (x + a * p.1.im, a * p.2))

/-- The frame of a flat chart and the time. -/
def FlatChart.frame : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  (reCLM ∘L .fst ℝ ℂ ℂ).smulRight 1 + (imCLM ∘L .fst ℝ ℂ ℂ).smulRight (imQ Z.line) +
    (reCLM ∘L .snd ℝ ℂ ℂ).smulRight (imQ Z.side) +
      (imCLM ∘L .snd ℝ ℂ ℂ).smulRight (imQ (Z.line ⨯₃ Z.side))

theorem FlatChart.frame_apply (p : ℂ × ℂ) : Z.frame p = p.1.re + p.1.im • imQ Z.line +
    p.2.re • imQ Z.side + p.2.im • imQ (Z.line ⨯₃ Z.side) := by
  have h1 : p.1.re • (1 : ℍ[ℝ]) = p.1.re := by
    rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
  simp [frame, h1]

/-- Multiplication by the line. -/
theorem FlatChart.frame_I_smul (p : ℂ × ℂ) : Z.frame (I • p) = imQ Z.line * Z.frame p := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have h2 := hf.imQ_mul_imQ
  have h3 (r : ℝ) : (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := by
    rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
  rw [frame_apply, frame_apply, ← h2]
  simp only [mul_add, mul_smul_comm, ← mul_assoc, h1, h3, mul_one, neg_one_mul]
  simp
  module

/-- The differential of the coordinates along the line. -/
theorem FlatChart.boxQuaternion_lineBox {t x a : ℝ} {p : ℂ × ℂ}
    (hp : (x + a * p.1.im, a * p.2) ∈ Z.source) :
    boxQuaternion he (Z.lineBox t x a) p = a • Z.frame := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => (x + a * q.1.im, (a : ℂ) * q.2))
      ((a • (imCLM ∘L .fst ℝ ℂ ℂ)).prod (a • .snd ℝ ℂ ℂ)) p := by
    refine (((imCLM ∘L .fst ℝ ℂ ℂ).hasFDerivAt.const_mul a).const_add x).prodMk ?_
    exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt (x := p)).const_smul a
  have h2 := mfderiv_comp p ((hf.contMDiffAt hp).mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h1.fderiv] at h2
  have h3 : HasFDerivAt (fun q : ℂ × ℂ => t + a * q.1.re) (a • (reCLM ∘L .fst ℝ ℂ ℂ)) p :=
    ((reCLM ∘L .fst ℝ ℂ ℂ).hasFDerivAt.const_mul a).const_add t
  refine ContinuousLinearMap.ext fun y => ?_
  have h4 : boxComponent he (Z.lineBox t x a) p none y = a * y.1.re :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L y) h3.fderiv
  have h5 (k : Fin 3) : boxComponent he (Z.lineBox t x a) p (some k) y =
      ((a * y.1.im) • Z.line + (a * y.2.re) • Z.side + (a * y.2.im) • (Z.line ⨯₃ Z.side)) k := by
    rw [boxComponent_some]
    set y₀ := Z.toFun (x + a * p.1.im, a * p.2)
    let C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := he.coeff k y₀
    have h6 := (congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L y) h2).trans
      (hf.mfderiv_apply _ hp (a * y.1.im, a • y.2))
    have h7 (c : Fin 3 → ℝ) (E : Fin 3 → EuclideanSpace ℝ (Fin 3))
        (hE : ∀ i, C (E i) = if i = k then 1 else 0) : C (∑ i, c i • E i) = c k := by
      simp [map_sum, hE]
    refine (congrArg C h6).trans ((h7 ((a * y.1.im) • Z.line + (a • y.2).re • Z.side +
      (a • y.2).im • (Z.line ⨯₃ Z.side)) _ fun i => he.coeff_self (mem_univ _) k i).trans ?_)
    rw [real_smul, re_ofReal_mul, im_ofReal_mul]
  have h6 : boxQuaternion he (Z.lineBox t x a) p y =
      (a * y.1.re : ℝ) + imQ ((a * y.1.im) • Z.line + (a * y.2.re) • Z.side +
        (a * y.2.im) • (Z.line ⨯₃ Z.side)) := by
    ext <;> simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK, h4, h5]
  have h7 (y : Fin 3 → ℝ) : imQ y = imQCLM y := rfl
  rw [h6, smul_apply, frame_apply, h7, map_add, map_add, map_smul, map_smul, map_smul, smul_add,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, Quaternion.smul_coe, ← add_assoc,
    ← add_assoc]
  rfl

/-- The frame preserves the length. -/
theorem FlatChart.norm_frame_sq (p : ℂ × ℂ) : ‖Z.frame p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have hf := Z.isFlatLine.isFlatRegion
  have h2 := hf.dotProduct_line
  have h3 := hf.dotProduct_plane
  have h4 := hf.dotProduct_eq_zero
  have h5 : Z.side ⬝ᵥ Z.line = 0 := by rw [dotProduct_comm, h4]
  have h6 : (Z.line ⨯₃ Z.side) ⬝ᵥ (Z.line ⨯₃ Z.side) = 1 := by
    rw [cross_dot_cross, h2, h3, h4, h5]
    norm_num
  have h1 : Z.frame p = p.1.re + imQ (p.1.im • Z.line + p.2.re • Z.side +
      p.2.im • (Z.line ⨯₃ Z.side)) := by
    refine (Z.frame_apply p).trans ?_
    change _ = (p.1.re : ℍ[ℝ]) + imQCLM _
    rw [map_add, map_add, map_smul, map_smul, map_smul, ← add_assoc, ← add_assoc]
    rfl
  have h7 (r : ℝ) (c : Fin 3 → ℝ) : ‖(r : ℍ[ℝ]) + imQ c‖ ^ 2 = r ^ 2 + c ⬝ᵥ c := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    ring
  rw [h1, h7, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h2, h3, h4, h5, h6,
    dot_self_cross, dot_cross_self, dotProduct_comm (Z.line ⨯₃ Z.side), smul_eq_mul]
  ring

theorem FlatChart.norm_frame_bounds (y : ℂ × ℂ) : ‖y‖ ≤ ‖Z.frame y‖ ∧ ‖Z.frame y‖ ≤ 2 * ‖y‖ := by
  have h2 := Z.norm_frame_sq y
  constructor
  · refine max_le (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
      linarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [norm_fst_le y, norm_snd_le y, norm_nonneg y.1, norm_nonneg y.2]

/-- Multiplication by imaginary quaternions in the frame. -/
theorem FlatChart.exists_frame_mul : ∃ T : (Fin 3 → ℝ) →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ,
    (∀ w y, Z.frame (T w y) = imQ w * Z.frame y) ∧ (∀ y, T Z.line y = I • y) ∧
      (∀ w, w ⬝ᵥ w = 1 → ∀ y, T w (T w y) = -y) ∧
        ∀ w y, ‖T w y - I • y‖ ≤ 2 * ‖imQ w - imQ Z.line‖ * ‖y‖ := by
  have h1 : Function.Injective Z.frame.toLinearMap := (injective_iff_map_eq_zero _).2 fun y hy => by
    have h3 := (Z.norm_frame_bounds y).1
    rw [show Z.frame y = 0 from hy, norm_zero] at h3
    exact norm_le_zero_iff.1 h3
  let E : (ℂ × ℂ) ≃L[ℝ] ℍ[ℝ] := (LinearMap.linearEquivOfInjective _ h1
    (by simp [Quaternion.finrank_eq_four])).toContinuousLinearEquiv
  let T : (Fin 3 → ℝ) →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] (ℂ × ℂ) (E.symm : ℍ[ℝ] →L[ℝ] ℂ × ℂ)).comp
      (((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] ℍ[ℝ]).flip (E : ℂ × ℂ →L[ℝ] ℍ[ℝ])).comp
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp imQCLM))
  have hT (w : Fin 3 → ℝ) (y : ℂ × ℂ) : Z.frame (T w y) = imQ w * Z.frame y := E.apply_symm_apply _
  refine ⟨T, hT, fun y => h1 ?_, fun w hw y => h1 ?_, fun w y => ?_⟩
  · exact (hT _ _).trans (Z.frame_I_smul y).symm
  · change Z.frame _ = Z.frame _
    rw [hT, hT, ← mul_assoc, imQ_mul_self_of_dotProduct_self hw, map_neg, neg_one_mul]
  · refine (Z.norm_frame_bounds _).1.trans ?_
    rw [map_sub, hT, Z.frame_I_smul, ← sub_mul, norm_mul, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Z.norm_frame_bounds y).2 (norm_nonneg _)

/-- The field in flat coordinates is smooth. -/
theorem FlatChart.contDiffOn_field : ContDiffOn ℝ ∞ (fun q => F (Z.toFun q)) Z.source := by
  have h1 : ContDiff ℝ ∞ (deriv Z.length) := Z.isFlatLine.contDiff.deriv'
  have h2 : ContDiff ℝ ∞ fun q => 2 * I * acrossField Z.length Z.rate q :=
    contDiff_const.mul ((contDiff_const.mul (conjCLE.contDiff.comp contDiff_snd)).add
      (contDiff_const.mul (ofRealCLM.contDiff.comp ((h1.comp contDiff_fst).mul
        (reCLM.contDiff.comp contDiff_snd)))))
  exact ((((Z.isFlatLine.contDiff.comp contDiff_fst).smul contDiff_const).add
    ((reCLM.contDiff.comp h2).smul contDiff_const)).add
      ((imCLM.contDiff.comp h2).smul contDiff_const)).contDiffOn.congr Z.isFlatLine.field_apply

/-- The direction of the field in flat coordinates. -/
theorem FlatChart.contDiffAt_direction {q : ℝ × ℂ} (hq : q ∈ Z.source) (h0 : F (Z.toFun q) ≠ 0) :
    let W (q : ℝ × ℂ) : Fin 3 → ℝ := (√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)
    ContDiffAt ℝ ∞ W q ∧ W q ⬝ᵥ W q = 1 := by
  have h1 := Z.contDiffOn_field.contDiffAt (Z.isFlatLine.isFlatRegion.isOpen.mem_nhds hq)
  have h2 : 0 < F (Z.toFun q) ⬝ᵥ F (Z.toFun q) := Matrix.dotProduct_self_star_pos_iff.2 h0
  have h3 : ContDiffAt ℝ ∞ (fun q => F (Z.toFun q) ⬝ᵥ F (Z.toFun q)) q :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.1 h1 i).mul (contDiffAt_pi.1 h1 i)
  refine ⟨((h3.sqrt h2.ne').inv (Real.sqrt_ne_zero'.2 h2)).smul h1, ?_⟩
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']

/-- The direction of the field on the line. -/
theorem FlatChart.direction_line {s : ℝ} (hs : (s, 0) ∈ Z.source) (h0 : 0 < Z.length s) :
    (√(F (Z.toFun (s, 0)) ⬝ᵥ F (Z.toFun (s, 0))))⁻¹ • F (Z.toFun (s, 0)) = Z.line := by
  have h1 : F (Z.toFun (s, 0)) = Z.length s • Z.line := by
    simp [Z.isFlatLine.field_apply _ hs, acrossField]
  rw [h1, smul_dotProduct, dotProduct_smul, Z.isFlatLine.isFlatRegion.dotProduct_line, smul_eq_mul,
    smul_eq_mul, mul_one, Real.sqrt_mul_self h0.le, inv_smul_smul₀ h0.ne']

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
/-- On a small scale the coordinates are near their centre. -/
theorem eventually_forall_line {x : ℝ} {P : ℝ × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (x, 0), P q) (R : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p ∈ closedBall (0 : ℂ × ℂ) R, P (x + a * p.1.im, a * p.2) := by
  refine nhdsWithin_le_nhds ((isCompact_closedBall 0 R).eventually_forall_of_forall_eventually
    fun p _ => ?_)
  have h1 : Continuous fun z : ℝ × ℂ × ℂ => (x + z.1 * z.2.1.im, (z.1 : ℂ) * z.2.2) := by fun_prop
  exact (h1.tendsto' (0, p) (x, 0) (by simp)).eventually h

/-- **Coordinates along the line**: the surface is the line at all times. -/
theorem FlatChart.eventually_isAxisChart {x : ℝ} (hx : (x, 0) ∈ Z.source) (hx0 : 0 < Z.length x) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (K : ℝ) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), ∀ (t : ℝ)
      (v : ℝ → Y → Fin 3 → ℝ) (S : Set (ℝ × Y)), (∀ p ∈ ball (0 : ℂ × ℂ) 2,
        (let q := Z.lineBox t x a p; v q.1 q.2 = (√(F q.2 ⬝ᵥ F q.2))⁻¹ • F q.2 ∧
          (q ∈ S ↔ p.2 = 0))) → MovingPath.IsAxisChart he v K S (Z.lineBox t x a) J := by
  have hf := Z.isFlatLine.isFlatRegion
  obtain ⟨T, hT, hTI, hTT, hTn⟩ := Z.exists_frame_mul
  let W (q : ℝ × ℂ) : Fin 3 → ℝ := (√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)
  have h1 : ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℂ), q ∈ Z.source ∧ F (Z.toFun q) ≠ 0 ∧ 0 < Z.length q.1 ∧
      ‖imQ (W q) - imQ Z.line‖ ≤ 1 / 16 := by
    have h2 : F (Z.toFun (x, 0)) ≠ 0 := fun h2 => by
      have h3 := Z.direction_line hx hx0
      have h4 := hf.dotProduct_line
      rw [h2, smul_zero] at h3
      simp [← h3] at h4
    have h3 : Tendsto (fun q => ‖imQ (W q) - imQ Z.line‖) (𝓝 (x, 0)) (𝓝 0) := by
      have h4 := ((imQCLM.continuous.continuousAt.comp
        (Z.contDiffAt_direction hx h2).1.continuousAt).sub_const (imQ Z.line)).norm
      have h5 : ‖imQ (W (x, 0)) - imQ Z.line‖ = 0 := by
        rw [show W (x, 0) = _ from Z.direction_line hx hx0, sub_self, norm_zero]
      exact h5 ▸ h4
    have h4 : Tendsto (fun q : ℝ × ℂ => Z.length q.1) (𝓝 (x, 0)) (𝓝 (Z.length x)) :=
      (Z.isFlatLine.contDiff.continuous.comp continuous_fst).continuousAt
    exact (hf.isOpen.eventually_mem hx).and (((Z.contDiffOn_field.continuousOn.continuousAt
      (hf.isOpen.mem_nhds hx)).eventually_ne h2).and ((h4.eventually_const_lt hx0).and
        (h3.eventually_le_const (by norm_num))))
  filter_upwards [eventually_forall_line h1 3, self_mem_nhdsWithin] with a h1 ha0
  have ha0 : 0 < a := ha0
  let m (p : ℂ × ℂ) : ℝ × ℂ := (x + a * p.1.im, a * p.2)
  have hmc : ContDiff ℝ ∞ m := (contDiff_const.add (contDiff_const.mul (imCLM.contDiff.comp
    contDiff_fst))).prodMk (contDiff_const.mul contDiff_snd)
  have hJ : ContDiffOn ℝ ∞ (fun p => T (W (m p))) (ball 0 3) := fun p hp => by
    have h2 := h1 p (ball_subset_closedBall hp)
    exact (T.contDiff.contDiffAt.comp p (ContDiffAt.comp (g := W) p
      (Z.contDiffAt_direction h2.1 h2.2.1).1 hmc.contDiffAt)).contDiffWithinAt
  have h23 : closedBall (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨C₁, h3⟩ : ∃ C, ∀ p ∈ closedBall (0 : ℂ × ℂ) 2,
      ‖iteratedFDeriv ℝ 2 (fun p => T (W (m p))) p‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hJ isOpen_ball (by norm_cast)).mono h23)
  obtain ⟨C₂, hC₂, h4⟩ := VortexPosition.exists_norm_sub_le_of_isCompact
    (isCompact_closedBall (0 : ℂ × ℂ) 2) h23 isOpen_ball hJ
  refine ⟨|C₁| + C₂ + a⁻¹ + 2 * a, fun p => T (W (m p)), fun t v S h => ?_⟩
  have hK : |C₁| ≤ |C₁| + C₂ + a⁻¹ + 2 * a ∧ C₂ ≤ |C₁| + C₂ + a⁻¹ + 2 * a ∧
      a⁻¹ ≤ |C₁| + C₂ + a⁻¹ + 2 * a ∧ 2 * a ≤ |C₁| + C₂ + a⁻¹ + 2 * a := by
    have h5 := abs_nonneg C₁
    have h6 := inv_pos.2 ha0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have h5 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) := h1 p (ball_subset_closedBall
    (ball_subset_ball (by norm_num) hp))
  have h6 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) :
      v (Z.lineBox t x a p).1 (Z.lineBox t x a p).2 = W (m p) := (h p hp).1
  have h7 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : boxQuaternion he (Z.lineBox t x a) p = a • Z.frame :=
    Z.boxQuaternion_lineBox (h5 hp).1
  have h8 (y : ℂ × ℂ) : ‖a • Z.frame y‖ = a * ‖Z.frame y‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
  exact {
    contMDiffOn := by
      refine ContMDiffOn.prodMk ?_ (hf.contMDiffOn.comp hmc.contMDiff.contMDiffOn fun p hp =>
        (h5 hp).1)
      exact (contDiff_const.add (contDiff_const.mul (reCLM.contDiff.comp
        contDiff_fst))).contMDiff.contMDiffOn
    injOn := fun p hp q hq hpq => by
      have h9 := Z.isFlatLine.injOn (h5 hp).1 (h5 hq).1 (congrArg Prod.snd hpq)
      have h10 : t + a * p.1.re = t + a * q.1.re := congrArg Prod.fst hpq
      have h11 : x + a * p.1.im = x + a * q.1.im := congrArg Prod.fst h9
      have h12 : (a : ℂ) * p.2 = a * q.2 := congrArg Prod.snd h9
      exact Prod.ext (Complex.ext (mul_left_cancel₀ ha0.ne' (add_left_cancel h10))
        (mul_left_cancel₀ ha0.ne' (add_left_cancel h11)))
          (mul_left_cancel₀ (ofReal_ne_zero.2 ha0.ne') h12)
    contDiffOn := hJ.mono (ball_subset_ball (by norm_num))
    isNearlyStandard := by
      refine ⟨fun p hp => hTT _ (Z.contDiffAt_direction (h5 hp).1 (h5 hp).2.1).2, fun p hp y => ?_,
        fun p q hp hq => ?_⟩
      · refine (hTn _ y).trans ?_
        rw [div_eq_inv_mul]
        gcongr
        linarith [(h5 hp).2.2.2]
      · exact (h4 q (ball_subset_closedBall hq) p (ball_subset_closedBall hp)).trans (by
          gcongr
          exact hK.2.1)
    boxQuaternion_apply := fun p hp y => by
      rw [h7 hp, h6 hp, smul_apply, smul_apply, mul_smul_comm, hT]
    norm_le := fun p hp y => by
      rw [h7 hp, smul_apply, h8]
      refine (Z.norm_frame_bounds y).1.trans (le_trans (by rw [inv_mul_cancel_left₀ ha0.ne'])
        (mul_le_mul_of_nonneg_right hK.2.2.1 (by positivity)))
    norm_iteratedFDeriv_le := fun p hp k hk => by
      have h9 : boxQuaternion he (Z.lineBox t x a) =ᶠ[𝓝 p] fun _ => a • Z.frame :=
        (isOpen_ball.eventually_mem hp).mono fun q hq => h7 hq
      rw [(h9.iteratedFDeriv ℝ k).eq_of_nhds]
      refine le_trans ?_ hK.2.2.2
      rcases eq_or_ne k 0 with rfl | hk
      · rw [norm_iteratedFDeriv_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        rw [smul_apply, h8, mul_comm 2 a, mul_assoc]
        exact mul_le_mul_of_nonneg_left (Z.norm_frame_bounds y).2 ha0.le
      · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
        positivity
    apply_eq := fun ζ hζ y => by
      have h9 : ((ζ, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by simpa [Prod.norm_def] using hζ
      have h10 : m (ζ, 0) = (x + a * ζ.im, 0) := by simp [m]
      have h11 : m (ζ, 0) ∈ Z.source ∧ 0 < Z.length (m (ζ, 0)).1 := ⟨(h5 h9).1, (h5 h9).2.2.1⟩
      rw [h10] at h11 ⊢
      rw [show W _ = _ from Z.direction_line h11.1 h11.2, hTI]
    norm_iteratedFDeriv_structure_le := fun p hp =>
      (h3 p (ball_subset_closedBall hp)).trans ((le_abs_self _).trans hK.1)
    mem_iff := fun p hp => (h p hp).2 }

/-- The field of a set near a zero. -/
theorem StillSet.unitField_eq {J : Type*} (N : StillSet he u J) {j : J} {p : ℝ × ℂ}
    (hp : p ∈ closure (N.chart j).region) (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) :
    let y := (N.chart j).toFun p
    N.unitField v t y = (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y :=
  if_pos (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩))

variable {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {T : ι → VortexLine.LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {S : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V S a a' σ) {j : J}

include h

/-- Near a zero of the field the surface is a part of the line. -/
theorem StillSet.HasSurface.mem_surface_iff {p : ℝ × ℂ} (hp : p ∈ (N.chart j).region)
    (hN : |deriv (N.chart j).length p.1| ≤ ‖(N.chart j).rate‖) (t : ℝ) :
    (t, (N.chart j).toFun p) ∈ N.surface V S ↔ p.2 = 0 ∧ 0 < (N.chart j).length p.1 := by
  have hpc := subset_closure hp
  have hps := (N.chart j).closure_subset hpc
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, s, h1, h2, h3⟩)
    · obtain ⟨h3, h4⟩ := (h.eventually_eq j p hpc h2).self_of_nhds t
      have h5 := (h.isMovingSectionAt _ h2).eventually_eq_zero_iff.self_of_nhds.2 (.inl h1)
      rw [h4, smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.2
        (N.chart j).isFlatLine.rate_ne_zero)), (N.chart j).isFlatLine.direction_eq p hps] at h5
      obtain ⟨h6, h7⟩ := (N.chart j).eq_zero_of_alphaPart_eq_zero hps hN h3 h5
      obtain ⟨c, hc, h8⟩ := h.exists_pos
      have h9 := congrArg (· ⬝ᵥ (N.chart j).line)
        (h3.symm.trans ((N.chart j).isFlatLine.field_apply p hps))
      simp [h6, h7, acrossField, (N.chart j).isFlatLine.isFlatRegion.dotProduct_line] at h9
      exact ⟨h7, h9 ▸ hc.trans_le (h8 _ _)⟩
    · have h4 := (N.chart i).closure_subset (subset_closure h1)
      obtain rfl : i = j := by
        by_contra h5
        exact (N.disjoint h5).le_bot ⟨⟨_, h4, h3⟩, p, hps, rfl⟩
      obtain rfl := (N.chart i).isFlatLine.injOn h4 hps h3
      exact ⟨rfl, h2⟩
  · rintro ⟨h1, h2⟩
    exact .inr ⟨j, p.1, by rwa [← h1], h2, by rw [← h1]⟩

/-- **Coordinates along the surface** near a zero of the field. -/
theorem StillSet.HasSurface.eventually_isAxisChart {x : ℝ} (hx : (x, 0) ∈ (N.chart j).region)
    (hx0 : 0 < (N.chart j).length x)
    (hN : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ (K : ℝ) (J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), ∀ t, MovingPath.IsAxisChart he
      (N.unitField v) K (N.surface V S) ((N.chart j).lineBox t x r) J' := by
  have h1 : Tendsto (fun q : ℝ × ℂ => (N.chart j).length q.1) (𝓝 (x, 0))
      (𝓝 ((N.chart j).length x)) :=
    ((N.chart j).isFlatLine.contDiff.continuous.comp continuous_fst).continuousAt
  filter_upwards [(N.chart j).eventually_isAxisChart ((N.chart j).closure_subset
    (subset_closure hx)) hx0, eventually_forall_line (((N.chart j).isOpen_region.eventually_mem
      hx).and (h1.eventually_const_lt hx0)) 2, self_mem_nhdsWithin] with r ⟨K, J', h2⟩ h3 hr
  refine ⟨K, J', fun t => h2 t _ _ fun p hp => ?_⟩
  obtain ⟨h4, h5⟩ := h3 p (ball_subset_closedBall hp)
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
  refine ⟨N.unitField_eq (subset_closure h4) v _, (h.mem_surface_iff h4 (hN _) _).trans ?_⟩
  simp [h5, hr']

end SeibergWitten.VortexEnd
