/-
The values of stationary pairs for near perturbations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Levels.Value
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Values for near perturbations

If a perturbation differs little from that of a datum, then its stationary pairs are near those of
the datum, up to gauge transformations, and so are the parts of order zero of the extended Hessians
there and the values of the functional.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.norm_zeroPart_sub_le`,
  `FurtherProofs.MonopoleKnot.SliceDatum.norm_zeroPart_perturb_sub_le`: the parts of order zero
  for near pairs and near perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsSmallChange.exists_isStationary_gaugeField`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsSmallChange.abs_value_sub_le`: the stationary pairs of
  near perturbations and their values, with explicit bounds.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isSmallChange`: the values at stationary
  pairs.
-/

open scoped ContDiff Manifold Quaternion Matrix Topology
open Filter Set Manifold MonopoleFloer MeasureTheory FarTopology.InstantonClosed
open SeibergWitten SeibergWitten.VortexLine

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The parts of order zero at two near pairs. -/
theorem norm_zeroPart_sub_le {c : MonopoleFloer.Field D.Slice} (hc : D.perturbation = fun _ => c)
    {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ p, ‖(x - y).1 p‖ ≤ r ∧ ‖(x - y).2 p‖ ≤ r) :
    ‖D.zeroPart x - D.zeroPart y‖ ≤ (1 + ‖imQCLM‖) * r := by
  have he := D.isLocalFrameOn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_zeroPart_sub hc hx hy f] with p hp
  set n := direction he D.field p with hn
  have hn1 : ‖imQ n‖ = 1 := LargeField.norm_imQ
    (by simpa only [dotProduct, sq] using sum_sq_direction he D.field (D.field_ne_zero p))
  have h1 : (sliceTerm D.field x he p - sliceTerm D.field y he p) (f p) =
      massTerm ((x - y).2 p * imQ n) (f p) +
        WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ ((x - y).1 p) * (f p).snd * imQ n)) := by
    have h2 : imQ ((x - y).1 p) = imQ (x.1 p) - imQ (y.1 p) := map_sub imQCLM _ _
    rw [_root_.sub_apply, sliceTerm_eq_add (f p) p (x := x), sliceTerm_eq_add (f p) p (x := y), h2,
      Prod.snd_sub, Pi.sub_apply, sub_mul, map_sub, _root_.sub_apply]
    refine (WithLp.ofLp_injective 2) (Prod.ext (by simp [hn]) ?_)
    simp [hn, sub_mul]
    module
  rw [hp, h1]
  have h2 : ‖massTerm ((x - y).2 p * imQ n) (f p)‖ = ‖(x - y).2 p‖ * ‖f p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_massTerm_sq, norm_mul, hn1, mul_one, mul_pow]
  refine (norm_add_le _ _).trans ?_
  rw [h2, WithLp.norm_toLp_snd, norm_smul, norm_mul, norm_mul, hn1, mul_one]
  have h3 : ‖imQ ((x - y).1 p)‖ ≤ ‖imQCLM‖ * r := (imQCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h p).1 (norm_nonneg _))
  have h4 := mul_le_mul h3 (WithLp.norm_snd_le _ (f p)) (norm_nonneg _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (h p).2 (norm_nonneg (f p))
  rw [Real.norm_eq_abs, abs_of_pos one_half_pos]
  nlinarith [mul_nonneg (norm_nonneg (imQ ((x - y).1 p))) (norm_nonneg (f p).snd)]

/-- The derivative of a perturbation in square mean. -/
private theorem norm_perturbationOperator_le
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : IsSmoothMap q)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ h, IsSmoothField h →
      fieldNorm D.frame 0 (fieldDerivative q ![h] x) ≤ r * fieldNorm D.frame 0 h)
    (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ‖perturbationOperator hq hx v‖ ≤ 2 * r * ‖v‖ := by
  have he := D.isLocalFrameOn
  have hw := (isSmoothExtended_symm v.contMDiff).2
  have hF := isSmoothField_fieldDerivative hq hx hw
  have h1 : ‖perturbationOperator hq hx v‖ ≤
      fieldNorm D.frame 0 (fieldDerivative q ![(extendedSection.symm ⇑v).2] x) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, sq]
    refine Eq.trans_le (integral_congr_ae (.of_forall fun y => ?_))
      ((le_abs_self _).trans (abs_fieldInner_le he hF hF))
    exact (inner_extendedSection _ _ y).trans (by simp)
  have h2 : fieldNorm D.frame 0 (extendedSection.symm ⇑v).2 ≤ 2 * ‖v‖ := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      ((fieldNorm_zero_sq_le_fieldInner he hw).trans ?_)
    rw [mul_pow, ← real_inner_self_eq_norm_sq, FrameFields.inner_def, show (2 : ℝ) ^ 2 = 4 by
      norm_num]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_frameVolume he
      (continuous_fieldInner hw hw)) (integrable_frameVolume he (v.contMDiff.continuous.inner
        v.contMDiff.continuous)) fun y => ?_) zero_le_four
    have h3 := inner_extendedSection (extendedSection.symm ⇑v) (extendedSection.symm ⇑v) y
    rw [LinearEquiv.apply_symm_apply] at h3
    exact (le_add_of_nonneg_left (mul_self_nonneg _)).trans_eq h3.symm
  linarith [mul_le_mul_of_nonneg_left h2 hr, h _ hw]

/-- The parts of order zero at one pair for two perturbations. -/
theorem norm_zeroPart_perturb_sub_le
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {r : ℝ} (hr : 0 ≤ r) (h : ∀ h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (q - D.perturbation) ![h] x) ≤ r * fieldNorm D.frame 0 h) :
    ‖(D.perturb hq).zeroPart x - D.zeroPart x‖ ≤ 2 * r := by
  have he := D.isLocalFrameOn
  have hdir := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hp : IsSmoothMap (q - D.perturbation) := fun n z hz =>
    ⟨(hq.smooth n z hz).1.sub (D.isTame.smooth n z hz).1,
      (hq.smooth n z hz).2.sub (D.isTame.smooth n z hz).2⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
    (denseRange_toLpIsometry (he := he)).induction_on f
      (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  have h1 := isZeroPart_zeroPart (D := D.perturb hq) hx v
  have h2 := isZeroPart_zeroPart (D := D) hx v
  rw [perturbed_apply, jetValue_smoothJet] at h1 h2
  have h3 : sliceOperator hdir hq.smooth hx v =
      sliceOperator hdir D.isTame.smooth hx v + perturbationOperator (he := he) hp hx v := by
    have h4 := fieldDerivative_add D.isTame.smooth hp hx (isSmoothExtended_symm v.contMDiff).2
    rw [add_sub_cancel] at h4
    rw [sliceOperator_eq_add hdir hq.smooth, sliceOperator_eq_add hdir D.isTame.smooth,
      LinearMap.add_apply, LinearMap.add_apply, add_assoc]
    refine congrArg (sliceOperator hdir isSmoothMap_zero hx v + ·) (FrameFields.ext' ?_)
    change extendedSection (0, fieldDerivative q _ x) = extendedSection _ + extendedSection _
    rw [h4, ← map_add]
    exact congrArg extendedSection (Prod.ext (add_zero _).symm rfl)
  have h4 : ((D.perturb hq).zeroPart x - D.zeroPart x) v.toLp =
      (perturbationOperator (he := he) hp hx v).toLp := by
    have h5 := (toLpIsometry SpinorPair he).map_add (sliceOperator hdir D.isTame.smooth hx v)
      (perturbationOperator hp hx v)
    rw [← h3] at h5
    refine (congrArg₂ (· - ·) (eq_sub_of_add_eq' (h1.trans h5)) (eq_sub_of_add_eq' h2)).trans ?_
    exact (sub_sub_sub_cancel_right _ _ _).trans (add_sub_cancel_left _ _)
  change ‖((D.perturb hq).zeroPart x - D.zeroPart x) v.toLp‖ ≤ 2 * r * ‖v.toLp‖
  rw [h4]
  exact ((toLpIsometry SpinorPair he).norm_map _).trans_le ((norm_perturbationOperator_le hp
    hx hr h v).trans_eq (congrArg _ ((toLpIsometry SpinorPair he).norm_map v).symm))

/-- The values of one pair for two perturbations. -/
theorem abs_value_perturb_sub_le {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, IsSmoothField x →
      fieldNorm D.frame 0 (q x - D.perturbation x) ≤
        r * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (m : ℤ) :
    |value { D with perturbation := q, isTame := hq } x m - D.value x m| ≤
      r * (fieldNorm D.frame 0 x + 1) * fieldNorm D.frame 0 x := by
  have he := D.isLocalFrameOn
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  set f := D.isTame.exists_gradient.choose
  set f' := hq.exists_gradient.choose
  have hf : IsGradientOf D.frame f D.perturbation := D.isTame.exists_gradient.choose_spec.2
  have hf' : IsGradientOf D.frame f' q := hq.exists_gradient.choose_spec.2
  have h1 : value { D with perturbation := q, isTame := hq } x m - D.value x m =
      f' (0 + (1 : ℝ) • x) - f (0 + (1 : ℝ) • x) -
        (f' (0 + (0 : ℝ) • x) - f (0 + (0 : ℝ) • x)) := by
    simp only [zero_add, one_smul, zero_smul, value, functional]
    ring
  rw [h1]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => f' (0 + s • x) -
    f (0 + s • x)) (fun s _ => ((hf'.hasDerivAt_line h0 hx s).sub
      (hf.hasDerivAt_line h0 hx s)).hasDerivWithinAt) fun s hs => ?_
  have h2 : IsSmoothField (0 + s • x) := isSmoothField_add_smul h0 hx s
  have h3 := isSmoothField_apply hq.smooth h2
  have h4 := isSmoothField_apply D.isTame.smooth h2
  rw [← fieldInner_sub_left he h3 h4 hx]
  refine (abs_fieldInner_le he ⟨h3.1.sub h4.1, h3.2.sub h4.2⟩ hx).trans
    (mul_le_mul_of_nonneg_right ((h _ h2).trans (mul_le_mul_of_nonneg_left ?_ hr))
      (Real.sqrt_nonneg _))
  have h5 := sqrt_integral_spinor_le he h2
  rw [zero_add, fieldNorm_smul he 0 hx, abs_of_nonneg hs.1] at h5
  rw [zero_add]
  exact add_le_add (h5.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2.le)) le_rfl

/-- The square mean of a field that is small everywhere. -/
theorem fieldNorm_zero_le_of_forall_norm_le {w : MonopoleFloer.Field D.Slice} (hw : IsSmoothField w)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ p, ‖w.1 p‖ ≤ r ∧ ‖w.2 p‖ ≤ r) :
    fieldNorm D.frame 0 w ≤ 2 * √((frameVolume D.frame).real univ) * r := by
  have he := D.isLocalFrameOn
  have := isFiniteMeasure_frameVolume he
  have h0 : 0 ≤ fieldNorm D.frame 0 w := Real.sqrt_nonneg _
  refine (sq_le_sq₀ h0 (by positivity)).1 ?_
  rw [fieldNorm_zero_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine (integral_mono (integrable_frameVolume he ((hw.2.continuous.norm.pow 2).add
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw.1.continuous).pow 2)))
      (integrable_const (4 * r ^ 2)) fun p => ?_).trans_eq ?_
  · have h1 (i : Fin 3) : w.1 p i ^ 2 ≤ r ^ 2 :=
      sq_le_sq' (abs_le.1 ((norm_le_pi_norm (w.1 p) i).trans (h p).1)).1
        (abs_le.1 ((norm_le_pi_norm (w.1 p) i).trans (h p).1)).2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h p).2 2
    change ‖w.2 p‖ ^ 2 + ∑ i, w.1 p i ^ 2 ≤ _
    rw [Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2]
  · rw [integral_const, smul_eq_mul]
    ring

/-- The unperturbed gradient at a stationary pair. -/
theorem fieldNorm_gradient_zero_eq {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {x : MonopoleFloer.Field D.Slice} (hx : IsStationary D.isLocalFrameOn D.field q x)
    (hq : IsSmoothField (q x)) : fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field
      (fun _ => 0) x) = fieldNorm D.frame 0 (q x) := by
  have h := hx.gradient_eq_zero
  rw [gradient_eq_add] at h
  rw [eq_neg_of_add_eq_zero_left h, ← neg_one_smul ℝ, fieldNorm_smul D.isLocalFrameOn 0 hq]
  simp

namespace IsSmallChange

variable {c : D.Slice → Fin 3 → ℝ} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {hq : IsTame D.isLocalFrameOn D.field q} {δ : ℝ} {x x₀ : MonopoleFloer.Field D.Slice}

/-- The parts of order zero at near pairs. -/
theorem norm_zeroPart_sub_le (h : D.IsSmallChange δ q) (hc : D.perturbation = fun _ => (c, 0))
    (hx : IsStationary D.isLocalFrameOn D.field q x) (hx₀ : IsSmoothField x₀) (hδ : 0 ≤ δ)
    (hxx₀ : ∀ p, ‖(x - x₀).1 p‖ ≤ δ ∧ ‖(x - x₀).2 p‖ ≤ δ) :
    ‖(D.perturb hq).zeroPart x - D.zeroPart x₀‖ ≤ (3 + ‖imQCLM‖) * δ := by
  obtain ⟨c', hc', h1⟩ := h.exists_fieldDerivative_le hx
  have h2 := norm_zeroPart_perturb_sub_le hq hx.smooth hδ fun h hh =>
    (h1 h hh).trans (mul_le_mul_of_nonneg_right hc'.le (Real.sqrt_nonneg _))
  have h3 := SliceDatum.norm_zeroPart_sub_le hc hx.smooth hx₀ hδ hxx₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.zeroPart x) _).trans ?_
  linarith

/-- The values at near pairs. -/
theorem abs_value_sub_le (h : D.IsSmallChange δ q) (hc : D.perturbation = fun _ => (c, 0))
    (hx : IsStationary D.isLocalFrameOn D.field q x)
    (hx₀ : IsStationary D.isLocalFrameOn D.field D.perturbation x₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hxx₀ : ∀ p, ‖(x - x₀).1 p‖ ≤ δ ∧ ‖(x - x₀).2 p‖ ≤ δ) {R : ℝ}
    (hR : fieldNorm D.frame 0 x₀ + 2 * √((frameVolume D.frame).real univ) +
      fieldNorm D.frame 0 (c, 0) + 1 ≤ R) (m : ℤ) :
    |(D.perturb hq).value x m - D.value x₀ m| ≤ 4 * R ^ 2 * δ := by
  have he := D.isLocalFrameOn
  have hcs : IsSmoothField ((c, 0) : MonopoleFloer.Field D.Slice) := by
    have h := isSmoothField_apply D.isTame.smooth hx₀.smooth
    rwa [hc] at h
  have hs : IsSmoothField (x - x₀) := ⟨hx.smooth.1.sub hx₀.smooth.1, hx.smooth.2.sub hx₀.smooth.2⟩
  have hqs := isSmoothField_apply hq.smooth hx.smooth
  obtain ⟨c', hc', h1⟩ := h.exists_fieldNorm_sub_le
  set V := √((frameVolume D.frame).real univ)
  set B := fieldNorm D.frame 0 (c, 0)
  set N := fieldNorm D.frame 0 (x - x₀)
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hx0 : 0 ≤ fieldNorm D.frame 0 x := Real.sqrt_nonneg _
  have hx₀0 : 0 ≤ fieldNorm D.frame 0 x₀ := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have h2 : N ≤ 2 * V * δ := fieldNorm_zero_le_of_forall_norm_le hs hδ hxx₀
  have hVδ : V * δ ≤ V := mul_le_of_le_one_right hV0 hδ1
  have hN : N ≤ R * δ := h2.trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
  have h3 : fieldNorm D.frame 0 x ≤ fieldNorm D.frame 0 x₀ + 2 * V := by
    have h4 := fieldNorm_add_le he 0 hs hx₀.smooth
    rw [sub_add_cancel] at h4
    linarith
  have h4 : fieldNorm D.frame 0 (q x) ≤ R := by
    have h5 := h1 x hx.smooth
    rw [hc] at h5
    have h6 := fieldNorm_add_le he 0 (x := q x - (c, 0)) ⟨hqs.1.sub hcs.1, hqs.2.sub hcs.2⟩ hcs
    rw [sub_add_cancel] at h6
    have h7 := sqrt_integral_spinor_le he hx.smooth
    have h8 : c' * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) ≤
      √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1 :=
      mul_le_of_le_one_left (by positivity) (hc'.le.trans hδ1)
    linarith
  -- the perturbation
  have h5 := abs_value_perturb_sub_le hq hδ (fun x hx => (h1 x hx).trans
    (mul_le_mul_of_nonneg_right hc'.le (by positivity))) hx.smooth m
  -- the trapezoid rule
  have h6 := chernSimonsDirac_sub_eq he D.field D.contMDiff_field D.field_ne_zero hx₀.smooth hs
  rw [add_sub_cancel] at h6
  have hdir := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have h7 := abs_fieldInner_le he (isSmoothField_gradient he hdir hx₀.smooth) hs
  have h8 := abs_fieldInner_le he (isSmoothField_gradient he hdir hx.smooth) hs
  rw [fieldNorm_gradient_zero_eq hx₀ (isSmoothField_apply D.isTame.smooth hx₀.smooth), hc] at h7
  rw [fieldNorm_gradient_zero_eq hx hqs] at h8
  have h9 := abs_fieldInner_quadraticPart_le he D.field D.field_ne_zero hs
  have h10 : √(∫ y, ‖(x - x₀).2 y‖ ^ 4 ∂frameVolume D.frame) ≤ V := by
    have := isFiniteMeasure_frameVolume he
    refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun y => by positivity)
      (integrable_const 1) (.of_forall fun y => pow_le_one₀ (norm_nonneg _)
        ((hxx₀ y).2.trans hδ1))).trans_eq (by simp))
  have h11 : |fieldInner D.frame (c, 0) x - fieldInner D.frame (c, 0) x₀| ≤ B * N := by
    rw [fieldInner_comm, fieldInner_comm _ x₀, ← fieldInner_sub_left he hx.smooth hx₀.smooth hcs,
      mul_comm]
    exact abs_fieldInner_le he hs hcs
  have key {a : ℝ} (ha : a ≤ R) : a * N ≤ R ^ 2 * δ := (mul_le_mul ha hN hN0 hR0).trans_eq (by ring)
  have h12 : δ * (fieldNorm D.frame 0 x + 1) * fieldNorm D.frame 0 x ≤ R ^ 2 * δ := by
    have h13 : (fieldNorm D.frame 0 x + 1) * fieldNorm D.frame 0 x ≤ R * R :=
      mul_le_mul (by linarith) (by linarith) hx0 hR0
    linarith [mul_le_mul_of_nonneg_left h13 hδ]
  have h13 := h7.trans (key (by linarith))
  have h14 := h8.trans (key h4)
  have h15 := h9.trans ((mul_comm _ _).trans_le (key (h10.trans (by linarith))))
  have h16 := h11.trans (key (by linarith))
  have h17 := h5.trans h12
  have h18 : D.value x m - D.value x₀ m =
      chernSimonsDirac he D.field x - chernSimonsDirac he D.field x₀ +
        (fieldInner D.frame (c, 0) x - fieldInner D.frame (c, 0) x₀) := by
    rw [value_eq hc hx.smooth, value_eq hc hx₀.smooth]
    ring
  rw [h6] at h18
  rw [abs_le] at h13 h14 h15 h16 h17 ⊢
  constructor <;> linarith

/-- A stationary pair of a near perturbation is near one of the datum, in a gauge where the latter
is bounded. -/
theorem exists_isStationary_gaugeField (h : D.IsSmallChange δ q) {R : ℝ}
    (hR : ∀ x₁, IsStationary D.isLocalFrameOn D.field D.perturbation x₁ → ∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x₁) ≤ R)
    (hx : IsStationary D.isLocalFrameOn D.field q x) {k : ℤ} (hk : (D.perturb hq).HasDegree x k) :
    ∃ x₀, IsStationary D.isLocalFrameOn D.field D.perturbation x₀ ∧ fieldNorm D.frame 0 x₀ ≤ R ∧
      ∃ g ∈ gaugeGroup D.Slice, let z := gaugeField D.isLocalFrameOn D.field g x
        IsStationary D.isLocalFrameOn D.field q z ∧
        (∀ p, ‖(z - x₀).1 p‖ ≤ δ ∧ ‖(z - x₀).2 p‖ ≤ δ) ∧ ∃ l, (D.perturb hq).HasDegree z l ∧
          (D.perturb hq).value z l = (D.perturb hq).value x k := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := contMDiff_direction he D.field hu hu0
  obtain ⟨x₁, hx₁, g, hg, hgx⟩ := h.exists_isStationary hx
  obtain ⟨f, hf, hfx⟩ := hR x₁ hx₁
  have hfg := mul_mem_gaugeGroup hg hf
  refine ⟨gaugeField he D.field f x₁, ⟨isSmoothField_gaugeField hdir hf hx₁.smooth,
    (gradient_gaugeField_eq_zero_iff hu hu0 D.isTame hf hx₁.smooth).2 hx₁.gradient_eq_zero⟩, hfx,
      _, hfg, ⟨isSmoothField_gaugeField hdir hfg hx.smooth,
        (gradient_gaugeField_eq_zero_iff hu hu0 hq hfg hx.smooth).2 hx.gradient_eq_zero⟩,
          fun p => ?_, hk.gaugeField hx.smooth hfg⟩
  have h1 := gaugeField_add_smul (he := he) (u := D.field) (g := f) x₁
    (gaugeField he D.field g x - x₁) 1
  rw [one_smul, one_smul, add_sub_cancel, ← sub_eq_iff_eq_add'] at h1
  rw [← gaugeField_gaugeField hu0 hf hg, h1]
  exact ⟨(hgx p).1.le, (norm_spinorSMul (direction_sq_add_sq_add_sq he D.field (hu0 p)) (hf.2 p)
    _).trans_le (hgx p).2.le⟩

end IsSmallChange

/-- **The values of near perturbations** are near those of the datum.  The stationary pairs are near
each other, up to gauge transformations. -/
theorem exists_forall_isSmallChange {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ q (hq : IsTame D.isLocalFrameOn D.field q), D.IsSmallChange δ q →
      ∀ x, IsStationary D.isLocalFrameOn D.field q x → ∀ k, (D.perturb hq).HasDegree x k →
        ∃ x₀, IsStationary D.isLocalFrameOn D.field D.perturbation x₀ ∧
          (∃ g ∈ gaugeGroup D.Slice, ∀ p,
            ‖(gaugeField D.isLocalFrameOn D.field g x - x₀).1 p‖ ≤ η) ∧
          ∃ T ∈ symmOps _, ‖T - D.zeroPart x₀‖ ≤ η ∧ ∃ m, D.HasFlow T m ∧
            |(D.perturb hq).value x k - D.value x₀ m| ≤ η := by
  obtain ⟨R, hR⟩ := exists_fieldNorm_gaugeField_le_of_gradient (he := D.isLocalFrameOn)
    D.contMDiff_field D.field_ne_zero (fieldNorm D.frame 0 (c, 0))
  set S := R + 2 * √((frameVolume D.frame).real univ) + fieldNorm D.frame 0 (c, 0) + 1
  have hlim (Q : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q * δ ≤ η :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds |>.eventually_le_const hη
  obtain ⟨δ, ⟨h1, h2, h3⟩, hδ, hδ1⟩ := (((hlim (3 + ‖imQCLM‖)).and
    ((hlim (4 * S ^ 2)).and (hlim 1))).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨δ, hδ, fun q hq hch x hx k hk => ?_⟩
  obtain ⟨x₀, hx₀, hR₀, g, hg, hz, hzx, l, hl, hl'⟩ :=
    hch.exists_isStationary_gaugeField (hq := hq) (fun x₁ hx₁ => hR x₁ hx₁.smooth (by
      rw [fieldNorm_gradient_zero_eq hx₁ (isSmoothField_apply D.isTame.smooth hx₁.smooth), hc]))
      hx hk
  refine ⟨x₀, hx₀, ⟨g, hg, fun p => (hzx p).1.trans (by linarith)⟩, (D.perturb hq).zeroPart _,
    zeroPart_mem_symmOps (D := D.perturb hq) hz.smooth,
    (hch.norm_zeroPart_sub_le hc hz hx₀.smooth hδ.le hzx).trans h1, l, hl, ?_⟩
  rw [← hl']
  exact (hch.abs_value_sub_le hc hz hx₀ hδ.le hδ1 hzx (R := S)
    (by simp only [S]; linarith) l).trans h2

end FurtherProofs.MonopoleKnot.SliceDatum
