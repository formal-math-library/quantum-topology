/-
The discs about a hyperbolic crossing of the torus brane, and their pieces near it.
-/
import Canon.Lemmas.SkeinCount.Axial.TorusChart
import Canon.Lemmas.SkeinCount.Axial.TorusDisc
import Canon.Lemmas.SkeinCount.UnionTransverse

/-!
# The curves about a hyperbolic crossing

The disc `z ↦ (z, i, 0)` and the disc `z ↦ (-i, -z, -t)` meet for `t = 0` in the point `(-i, i, 0)`
of the torus. The discs `z ↦ (z, fold r z, 0)` with the parameter `r > 0` are the smoothings of the
pair. In the chart about the point they are the branches and the smoothings of the hyperbolic model.

## Main definitions and results

* `SkeinsOnBranes.Hyperbolic.branches`, `SkeinsOnBranes.Hyperbolic.smoothing`: the curves.
* `SkeinsOnBranes.Hyperbolic.isModelPiece_branches`,
  `SkeinsOnBranes.Hyperbolic.isModelPiece_smoothing`: their pieces.
-/

noncomputable section

open Set Filter Topology
open SkeinsOnBranes.Torus
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Hyperbolic

/-! ### The curves -/

/-- Two holomorphic maps of the disc and a real constant. -/
theorem isDisc_of {f g : ℂ → ℂ} (hf : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ f z)
    (hg : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ g z) (hd : ∀ z, ‖z‖ ≤ 1 → deriv f z ≠ 0 ∨ deriv g z ≠ 0)
    (h1 : ∀ z, ‖z‖ = 1 → ‖f z‖ = 1 ∧ ‖g z‖ = 1) (h0 : ∀ z, ‖z‖ < 1 → ‖f z‖ < 1 ∨ ‖g z‖ < 1)
    (c : ℝ) :
    IsDisc fun z => ![f z, g z, (c : ℂ)] := by
  have ha (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (fun z => ![f z, g z, (c : ℂ)]) z := by
    refine AnalyticAt.pi fun k => ?_
    fin_cases k
    exacts [hf z hz, hg z hz, analyticAt_const]
  refine ⟨ha, fun z hz => ?_, fun z hz => ⟨h1 z hz, Complex.ofReal_im c⟩, fun z hz h => ?_⟩
  · rw [deriv_pi fun k => differentiableAt_pi.1 (ha z hz).differentiableAt k]
    exact hd z hz
  · rcases h0 z hz with h0 | h0
    exacts [h0.ne h.1, h0.ne h.2]

theorem isDisc_first : IsDisc fun z => ![z, Complex.I, ((0 : ℝ) : ℂ)] :=
  isDisc_of (f := id) (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const)
    (fun _ _ => .inl (by simp)) (fun _ hz => ⟨hz, Complex.norm_I⟩) (fun _ hz => .inl hz) 0

theorem isDisc_second (t : ℝ) : IsDisc fun z => ![-Complex.I, -z, ((-t : ℝ) : ℂ)] :=
  isDisc_of (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id.neg)
    (fun _ _ => .inr (by simp)) (fun _ hz => ⟨by simp, (norm_neg _).trans hz⟩)
    (fun _ hz => .inr ((norm_neg _).trans_lt hz)) (-t)

/-- The second coordinate of the smoothing. -/
def fold (r : ℝ) (z : ℂ) : ℂ :=
  (Complex.I * (4 + r ^ 2) * z - (4 - r ^ 2)) / ((4 - r ^ 2) * z + Complex.I * (4 + r ^ 2))

theorem norm_sq_fold (r : ℝ) (z : ℂ) :
    ‖((4 - r ^ 2) * z + Complex.I * (4 + r ^ 2) : ℂ)‖ ^ 2 =
      ‖(Complex.I * (4 + r ^ 2) * z - (4 - r ^ 2) : ℂ)‖ ^ 2 + 16 * r ^ 2 * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [← Complex.ofReal_pow]
  ring

theorem denom_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((4 - r ^ 2) * z + Complex.I * (4 + r ^ 2) : ℂ) ≠ 0 := by
  intro h
  have h1 := norm_sq_fold r z
  rw [h, norm_zero] at h1
  have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have h3 : 0 ≤ 16 * r ^ 2 * (1 - ‖z‖ ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h4 : (Complex.I * (4 + r ^ 2) * z - (4 - r ^ 2) : ℂ) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖(Complex.I * (4 + r ^ 2) * z - (4 - r ^ 2) : ℂ)‖]
  have h5 : (16 * r ^ 2 : ℂ) = 0 := by
    linear_combination -Complex.I * (4 + r ^ 2) * h + (4 - r ^ 2) * h4 +
      (4 + (r : ℂ) ^ 2) ^ 2 * Complex.I_sq
  simp [hr.ne'] at h5

theorem norm_fold {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (‖z‖ = 1 → ‖fold r z‖ = 1) ∧ ‖fold r z‖ ≤ 1 := by
  have h0 := norm_pos_iff.2 (denom_ne_zero hr hz)
  have h1 := norm_sq_fold r z
  have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  rw [fold, norm_div, div_eq_one_iff_eq h0.ne', div_le_one h0, ← sq_eq_sq₀ (norm_nonneg _) h0.le,
    ← sq_le_sq₀ (norm_nonneg _) h0.le, h1]
  exact ⟨fun h => by rw [h]; ring,
    le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))⟩

theorem isDisc_smoothing {r : ℝ} (hr : 0 < r) : IsDisc fun z => ![z, fold r z, ((0 : ℝ) : ℂ)] :=
  isDisc_of (f := id) (fun _ _ => analyticAt_id)
    (fun z hz => ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) (denom_ne_zero hr hz))
    (fun _ _ => .inl (by simp)) (fun _ hz => ⟨hz, (norm_fold hr hz.le).1 hz⟩)
    (fun _ hz => .inl hz) 0

/-- The pair of discs with the parameter `t`. -/
abbrev branches (t : ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  (disc isDisc_first).union (disc (isDisc_second t))

/-- The disc with the parameter `r`. -/
abbrev smoothing {r : ℝ} (hr : 0 < r) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  disc (isDisc_smoothing hr)

/-! ### The pieces -/

theorem add_ne_zero_of_nonneg {w : ℂ} (hw : 0 ≤ w.im) : w + 2 * Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The Cayley transform takes the closed disc without `i` to the upper half-plane. -/
theorem norm_cayInv_le {w : ℂ} (hw : 0 ≤ w.im) : ‖cayInv w‖ ≤ 1 := by
  have h := norm_pos_iff.2 (add_ne_zero_of_nonneg hw)
  rw [cayInv, norm_div, norm_mul, Complex.norm_I, one_mul, div_le_one h,
    ← sq_le_sq₀ (norm_nonneg _) h.le,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem unfold_cayInv {w : ℂ} (hw : 0 ≤ w.im) : unfold (cayInv w) = w := by
  rw [unfold_of_norm_le (norm_cayInv_le hw), (cay_cayInv (add_ne_zero_of_nonneg hw)).2]

theorem hasDerivAt_cayInv {w : ℂ} (hw : 0 ≤ w.im) :
    HasDerivAt cayInv (-4 / (w + 2 * Complex.I) ^ 2) w := by
  refine ((((hasDerivAt_id w).sub_const (2 * Complex.I)).const_mul Complex.I).div
    ((hasDerivAt_id w).add_const (2 * Complex.I)) (add_ne_zero_of_nonneg hw)).congr_deriv ?_
  simp only [id]
  congr 1
  linear_combination 4 * Complex.I_sq

theorem analyticAt_cayInv {w : ℂ} (hw : 0 ≤ w.im) : AnalyticAt ℂ cayInv w :=
  (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_id.add analyticAt_const)
    (add_ne_zero_of_nonneg hw)

theorem injOn_cayInv : InjOn cayInv upperPlane := fun z hz w hw h => by
  rw [← unfold_cayInv hz, h, unfold_cayInv hw]

theorem im_cay_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (cay z).im := by
  rw [im_cay]
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem image_cayInv : cayInv '' upperPlane = {z | ‖z‖ ≤ 1 ∧ z.im < 1} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨norm_cayInv_le hw, im_cayInv_lt (by linarith [show (0 : ℝ) ≤ w.im from hw])⟩
  · exact fun ⟨h1, h2⟩ => ⟨cay z, im_cay_nonneg h1, cayInv_cay (ne_I_of_im_lt h2)⟩

theorem unfold_base : unfold (-Complex.I) = 0 := by
  rw [unfold_of_norm_le (by simp)]
  simp [cay]

/-- The piece of the pair of discs is the pair of branches. -/
theorem isModelPiece_branches (t : ℝ) :
    (branches t).IsModelPiece region chart upperPlane (hyperbolicBranches t) := by
  have hG (z : ℂ) (hz : z ∈ upperPlane) : AnalyticAt ℂ cayInv z ∧ deriv cayInv z ≠ 0 := by
    refine ⟨analyticAt_cayInv hz, ?_⟩
    rw [(hasDerivAt_cayInv hz).deriv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (add_ne_zero_of_nonneg hz))
  refine NodalMap.IsModelPiece.union (isModelPiece_disc _ hG injOn_cayInv ?_ fun z hz => ?_)
    (isModelPiece_disc _ hG injOn_cayInv ?_ fun z hz => ?_)
  · rw [image_cayInv]
    ext z
    simp [region]
  · funext k
    fin_cases k
    · exact unfold_cayInv hz
    · exact (congrArg Neg.neg unfold_base).trans neg_zero
    · exact Complex.ofReal_zero
  · rw [image_cayInv]
    ext z
    simp [region]
  · funext k
    fin_cases k
    · exact unfold_base
    · exact congrArg Neg.neg ((congrArg unfold (neg_neg _)).trans (unfold_cayInv hz))
    · exact Complex.ofReal_neg t

theorem im_neg_sq_div_nonneg (r : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (-((r : ℂ) ^ 2 / w)).im := by
  rw [← Complex.ofReal_pow, Complex.neg_im, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, zero_div, zero_sub, neg_neg]
  exact div_nonneg (mul_nonneg (sq_nonneg r) hw) (Complex.normSq_nonneg w)

/-- In the chart the second coordinate of the smoothing is inverse to the first. -/
theorem neg_fold_cayInv {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) :
    -fold r (cayInv w) = cayInv (-(r ^ 2 / w)) := by
  have h1 := add_ne_zero_of_nonneg hw
  have ha : cayInv w * (w + 2 * Complex.I) = Complex.I * (w - 2 * Complex.I) := div_mul_cancel₀ _ h1
  have hb : cayInv (-(r ^ 2 / w)) * (-(r ^ 2 / w) + 2 * Complex.I) =
    Complex.I * (-(r ^ 2 / w) - 2 * Complex.I) :=
      div_mul_cancel₀ _ (add_ne_zero_of_nonneg (im_neg_sq_div_nonneg r hw))
  have h3 : (r : ℂ) ^ 2 / w * w = r ^ 2 := div_mul_cancel₀ _ hw0
  generalize cayInv (-(r ^ 2 / w)) = b at hb ⊢
  have hb' : b * (-r ^ 2 + 2 * Complex.I * w) = Complex.I * (-r ^ 2 - 2 * Complex.I * w) := by
    linear_combination w * hb + (b - Complex.I) * h3
  rw [fold, ← neg_div, div_eq_iff (denom_ne_zero hr (norm_cayInv_le hw))]
  refine mul_right_cancel₀ h1 ?_
  linear_combination (-Complex.I * (4 + r ^ 2) - b * (4 - r ^ 2)) * ha - 4 * hb' +
    (-4 * b * r ^ 2 - (4 + r ^ 2) * (w - 2 * Complex.I) + 8 * w) * Complex.I_sq

theorem fold_base {r : ℝ} (hr : 0 < r) : fold r (-Complex.I) = -Complex.I := by
  rw [fold, div_eq_iff (denom_ne_zero hr (by simp))]
  linear_combination -(4 - (r : ℂ) ^ 2) * Complex.I_sq

/-- The exponential takes the strip to the upper half-plane without the origin. -/
theorem bijOn_exp {r : ℝ} (hr : 0 < r) :
    BijOn (fun z => (r : ℂ) * Complex.exp z) hyperbolicDomain {w | 0 ≤ w.im ∧ w ≠ 0} := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hpi := neg_neg_of_pos Real.pi_pos
  refine ⟨fun z hz => ⟨?_, mul_ne_zero hr' (Complex.exp_ne_zero z)⟩, fun z hz y hy h => ?_,
    fun w hw => ⟨Complex.log (w / r), ?_, ?_⟩⟩
  · rw [Complex.im_ofReal_mul, Complex.exp_im]
    exact mul_nonneg hr.le (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hz))
  · exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (hpi.trans_le hz.1) hz.2 (hpi.trans_le hy.1) hy.2
      (mul_left_cancel₀ hr' h)
  · rw [hyperbolicDomain, mem_ofPred_eq, Complex.log_im]
    refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
    rw [Complex.div_ofReal_im]
    exact div_nonneg hw.1 hr.le
  · show (r : ℂ) * Complex.exp (Complex.log (w / r)) = w
    rw [Complex.exp_log (div_ne_zero hw.2 hr'), mul_div_cancel₀ _ hr']

/-- The piece of the disc with the parameter `r` is the hyperbolic smoothing. -/
theorem isModelPiece_smoothing {r : ℝ} (hr : 0 < r) : (smoothing hr).IsModelPiece region chart
    hyperbolicDomain fun _ : Unit => hyperbolicSmoothing r := by
  have hb := bijOn_exp hr
  refine isModelPiece_disc _ (G := fun z => cayInv (r * Complex.exp z)) (fun z hz => ⟨?_, ?_⟩)
    (injOn_cayInv.comp hb.injOn fun z hz => (hb.mapsTo hz).1) ?_ fun z hz => ?_
  · exact AnalyticAt.fun_comp (analyticAt_cayInv (hb.mapsTo hz).1)
      (analyticAt_const.mul analyticAt_cexp)
  · have h :=
      (hasDerivAt_cayInv (hb.mapsTo hz).1).comp z ((Complex.hasDerivAt_exp z).const_mul (r : ℂ))
    exact h.deriv.trans_ne (mul_ne_zero (div_ne_zero (by norm_num)
      (pow_ne_zero 2 (add_ne_zero_of_nonneg (hb.mapsTo hz).1))) (hb.mapsTo hz).2)
  · rw [← image_image cayInv, hb.image_eq]
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      have h (v : ℂ) (hv : 0 ≤ v.im) : (cayInv v).im < 1 := im_cayInv_lt (by linarith)
      refine ⟨norm_cayInv_le hw, h w hw, neg_lt.1 ?_⟩
      exact (congrArg Complex.im (neg_fold_cayInv hr hw hw0)).trans_lt
        (h _ (im_neg_sq_div_nonneg r hw))
    · rintro ⟨h1, h2, h3⟩
      have h4 : cayInv (cay z) = z := cayInv_cay (ne_I_of_im_lt h2)
      refine ⟨cay z, ⟨im_cay_nonneg h1, fun h0 => ?_⟩, h4⟩
      have h5 : cayInv 0 = -Complex.I := by
        rw [← cayInv_cay (z := -Complex.I) (ne_I_of_im_lt (by simp))]
        simp [cay]
      have h6 : -1 < (fold r z).im := h3
      rw [← h4, h0, h5, fold_base hr] at h6
      exact lt_irrefl _ (h6.trans_eq (by simp))
  · funext k
    fin_cases k
    · exact unfold_cayInv (hb.mapsTo hz).1
    · refine congrArg Neg.neg ((congrArg unfold (neg_fold_cayInv hr (hb.mapsTo hz).1
        (hb.mapsTo hz).2)).trans (unfold_cayInv (im_neg_sq_div_nonneg r (hb.mapsTo hz).1))) |>.trans
        ?_
      rw [neg_neg]
      show _ = (r : ℂ) * Complex.exp (-z)
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      rw [Complex.exp_neg]
      field_simp
    · exact Complex.ofReal_zero

end SkeinsOnBranes.Hyperbolic
