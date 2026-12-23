import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SaddleEquation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The saddle as a function of the shape

The saddle is unique in the strip between the least lower and the largest upper mark, is invariant
under the renumberings of the edges, and moves differentiably with the shape.
-/

noncomputable section

open Complex Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {a b : Fin 6 → ℝ} {w w' : ℂ}

/-- The phase derivative of the marks of `a`, as a function of both arguments. -/
def shapeDeriv (a : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  Real.pi * I - ∑ i, sinLog (w - markTau a i) + ∑ i, sinLog ((markKappa a i : ℂ) - w)

/-- A stationary point of the phase above the interval spanned by the marks. -/
structure IsSaddle (a : Fin 6 → ℝ) (w : ℂ) : Prop where
  left : ∃ i, markTau a i < w.re
  right : ∃ i, w.re < markKappa a i
  im_pos : 0 < w.im
  deriv_eq : shapeDeriv a w = 0

open scoped Classical in
/-- The saddle of a shape. -/
def saddlePoint (a : Fin 6 → ℝ) : ℂ := if h : ∃ w, IsSaddle a w then h.choose else 0

theorem IsSaddle.mem_domain (h : IsShape a) (hw : IsSaddle a w) : w ∈ h.marks.domain := by
  obtain ⟨i, hi⟩ := hw.left
  obtain ⟨j, hj⟩ := hw.right
  simpa [re_add_im] using
    MarkConfig.mem_domain_of_between (C := h.marks) (y := w.im) ⟨i, hi.le⟩ ⟨j, hj.le⟩

/-- The exponential of the derivative of the phase. -/
theorem exp_shapeDeriv (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    exp (shapeDeriv a w) = -((∏ i, sin (Real.pi * ((markKappa a i : ℂ) - w))) /
      ∏ i, sin (Real.pi * (w - markTau a i))) := by
  have hτ : ∀ i, exp (sinLog (w - markTau a i)) = sin (Real.pi * (w - markTau a i)) := fun i =>
    exp_sinLog (MarkConfig.offsets_mem hw hi i).1.1
      (slitPlane_ne_zero (MarkConfig.offsets_mem hw hi i).1.2)
  have hκ : ∀ i, exp (sinLog ((markKappa a i : ℂ) - w)) = sin (Real.pi * ((markKappa a i : ℂ) - w)) :=
    fun i => exp_sinLog (MarkConfig.offsets_mem hw hi i).2.1
      (slitPlane_ne_zero (MarkConfig.offsets_mem hw hi i).2.2)
  rw [shapeDeriv, exp_add, exp_sub, exp_pi_mul_I, exp_sum, exp_sum]
  simp only [hτ, hκ]
  ring

theorem prod_sin_tau_ne_zero (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    ∏ i, sin (Real.pi * (w - markTau a i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => exp_sinLog (MarkConfig.offsets_mem hw hi i).1.1
    (slitPlane_ne_zero (MarkConfig.offsets_mem hw hi i).1.2) ▸ exp_ne_zero _

theorem IsSaddle.sineSum_eq_zero (h : IsShape a) (hw : IsSaddle a w) : sineSum a w = 0 := by
  have e := exp_shapeDeriv h (hw.mem_domain h) hw.im_pos
  rw [hw.deriv_eq, Complex.exp_zero] at e
  rw [sineSum]
  field_simp [prod_sin_tau_ne_zero h (hw.mem_domain h) hw.im_pos] at e
  linear_combination e

/-- The saddle is unique. -/
theorem IsSaddle.unique (h : IsShape a) (hw : IsSaddle a w) (hw' : IsSaddle a w') : w = w' := by
  have e := (h.root_eq hw.im_pos (hw.sineSum_eq_zero h)).1.trans
    (h.root_eq hw'.im_pos (hw'.sineSum_eq_zero h)).1.symm
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  have hI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e' : w = w' + n := mul_left_cancel₀ hI (by linear_combination hn)
  obtain ⟨i, hi⟩ := hw.left
  obtain ⟨j, hj⟩ := hw.right
  obtain ⟨i', hi'⟩ := hw'.left
  obtain ⟨j', hj'⟩ := hw'.right
  have h1 : w.re = w'.re + n := by simpa using congrArg Complex.re e'
  have h2 : markKappa a j < markTau a i' + 1 := h.marks.lt_add_one i' j
  have h3 : markKappa a j' < markTau a i + 1 := h.marks.lt_add_one i j'
  have h4 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have h5 : -1 < n ∧ n < 1 := by exact_mod_cast h4
  rw [e', show n = 0 by omega]
  simp

namespace IsShape

theorem exists_isSaddle (h : IsShape a) : ∃ w, IsSaddle a w ∧ (h.marks.phaseDeriv2 w).re < 0 := by
  obtain ⟨xL, xs, xR, hL, hR, ⟨i, hi⟩, -, -, ⟨j, hj⟩, hrc, -, h0, -⟩ :=
    MarkConfig.exists_saddle h.hasGap
  obtain ⟨hr, hc⟩ := hrc xs ⟨hL, hR⟩
  obtain ⟨hy, hy0⟩ := MarkConfig.height_spec hc
  refine ⟨xs + h.marks.height xs * I, ⟨⟨i, ?_⟩, ⟨j, ?_⟩, by simpa using hy, h0⟩, hr.2 _ hy hy0⟩
  · simpa [IsShape.marks] using lt_of_le_of_lt hi hL
  · simpa [IsShape.marks] using lt_of_lt_of_le hR hj

theorem saddlePoint_spec (h : IsShape a) : IsSaddle a (saddlePoint a) := by
  have hex : ∃ w, IsSaddle a w := h.exists_isSaddle.imp fun _ => And.left
  rw [saddlePoint, dif_pos hex]
  exact hex.choose_spec

theorem phaseDeriv2_saddlePoint_re_neg (h : IsShape a) :
    (h.marks.phaseDeriv2 (saddlePoint a)).re < 0 := by
  obtain ⟨w, hw, hneg⟩ := h.exists_isSaddle
  rwa [h.saddlePoint_spec.unique h hw]

theorem saddlePoint_eq (h : IsShape a) (hw : IsSaddle a w) : saddlePoint a = w :=
  h.saddlePoint_spec.unique h hw

theorem saddlePoint_mem_domain (h : IsShape a) : saddlePoint a ∈ h.marks.domain :=
  h.saddlePoint_spec.mem_domain h

theorem exp_saddlePoint (h : IsShape a) :
    exp (2 * Real.pi * saddlePoint a * I) = saddleUnit a :=
  (h.root_eq h.saddlePoint_spec.im_pos (h.saddlePoint_spec.sineSum_eq_zero h)).1

end IsShape

theorem markTau_comp_edgeCycle (a : Fin 6 → ℝ) :
    markTau (a ∘ edgeCycle) = markTau a ∘ ![0, 2, 3, 1] := by
  funext i
  fin_cases i <;> simp [markTau, edgeCycle] <;> ring

theorem markKappa_comp_edgeCycle (a : Fin 6 → ℝ) :
    markKappa (a ∘ edgeCycle) = markKappa a ∘ ![2, 0, 1, 3] := by
  funext i
  fin_cases i <;> simp [markKappa, edgeCycle] <;> ring

theorem markTau_comp_edgeSwap (a : Fin 6 → ℝ) :
    markTau (a ∘ edgeSwap) = markTau a ∘ ![3, 2, 1, 0] := by
  funext i
  fin_cases i <;> simp [markTau, edgeSwap]

theorem markKappa_comp_edgeSwap (a : Fin 6 → ℝ) : markKappa (a ∘ edgeSwap) = markKappa a := by
  funext i
  fin_cases i <;> simp [markKappa, edgeSwap] <;> ring

/-- A permutation of the marks of each kind keeps the saddle. -/
theorem IsSaddle.congr {p q : Fin 4 → Fin 4} (hp : p.Bijective) (hq : q.Bijective)
    (hτ : markTau b = markTau a ∘ p) (hκ : markKappa b = markKappa a ∘ q) (hw : IsSaddle a w) :
    IsSaddle b w := by
  obtain ⟨i, hi⟩ := hw.left
  obtain ⟨j, hj⟩ := hw.right
  obtain ⟨i', rfl⟩ := hp.2 i
  obtain ⟨j', rfl⟩ := hq.2 j
  refine ⟨⟨i', by rwa [hτ]⟩, ⟨j', by rwa [hκ]⟩, hw.im_pos, ?_⟩
  rw [shapeDeriv, hτ, hκ]
  simp only [Function.comp_apply]
  rw [hp.sum_comp fun k => sinLog (w - markTau a k),
    hq.sum_comp fun k => sinLog ((markKappa a k : ℂ) - w)]
  exact hw.deriv_eq

namespace IsShape

theorem saddlePoint_comp_edgeCycle (h : IsShape a) :
    saddlePoint (a ∘ edgeCycle) = saddlePoint a :=
  h.comp_edgeCycle.saddlePoint_eq
    (h.saddlePoint_spec.congr (by decide) (by decide) (markTau_comp_edgeCycle a)
      (markKappa_comp_edgeCycle a))

theorem saddlePoint_comp_edgeSwap (h : IsShape a) :
    saddlePoint (a ∘ edgeSwap) = saddlePoint a :=
  h.comp_edgeSwap.saddlePoint_eq
    (h.saddlePoint_spec.congr (by decide) (q := id) (by decide) (markTau_comp_edgeSwap a)
      (markKappa_comp_edgeSwap a))

theorem saddlePoint_comp_edgeMove (h : IsShape a) (e : Fin 6) :
    saddlePoint (a ∘ edgeMove e) = saddlePoint a :=
  (edgeMove_induction (P := fun b => IsShape b ∧ saddlePoint b = saddlePoint a)
    (fun _ hb => ⟨hb.1.comp_edgeCycle, hb.1.saddlePoint_comp_edgeCycle.trans hb.2⟩)
    (fun _ hb => ⟨hb.1.comp_edgeSwap, hb.1.saddlePoint_comp_edgeSwap.trans hb.2⟩) ⟨h, rfl⟩ e).2

theorem differentiableAt_saddleUnit (h : IsShape a) : DifferentiableAt ℝ saddleUnit a := by
  have hu : ∀ i, DifferentiableAt ℝ (fun b : Fin 6 → ℝ => shapeUnit b i) a := fun i => by
    unfold shapeUnit
    exact ((((ofRealCLM.differentiableAt.comp a (differentiableAt_apply i a)).const_mul
      _).mul_const _).cexp : _)
  have hui : ∀ i, DifferentiableAt ℝ (fun b : Fin 6 → ℝ => (shapeUnit b i)⁻¹) a := fun i =>
    (hu i).inv (shapeUnit_ne_zero a i)
  have hdet : DifferentiableAt ℝ (fun b => (shapeGram b).det) a := by
    simp only [det_shapeGram, gramPoly]
    fun_prop
  have hsum : DifferentiableAt ℝ (fun b => markSum (shapeUnit b)) a := by
    unfold markSum; fun_prop
  have hpairs : DifferentiableAt ℝ (fun b => markPairs (shapeUnit b)) a := by
    unfold markPairs; fun_prop
  have hnum : DifferentiableAt ℝ
      (fun b => (∏ i, shapeUnit b i) * (2 * (starRingEnd ℂ) (markSum (shapeUnit b)))) a :=
    ((by simp only [Fin.prod_univ_six]; fun_prop :
        DifferentiableAt ℝ (fun b => ∏ i, shapeUnit b i) a)).mul
      ((conjCLE.differentiableAt.comp a hsum).const_mul 2)
  have hden : DifferentiableAt ℝ
      (fun b => markPairs (shapeUnit b) - 4 * (Real.sqrt (shapeGram b).det : ℂ)) a :=
    hpairs.sub ((ofRealCLM.differentiableAt.comp a (hdet.sqrt h.det_pos.ne')).const_mul 4)
  unfold saddleUnit
  simp only [div_eq_mul_inv]
  exact hnum.mul (hden.inv h.denominator_ne_zero)

theorem continuousAt_shapeDeriv (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    ContinuousAt (fun p : (Fin 6 → ℝ) × ℂ => shapeDeriv p.1 p.2) (a, w) := by
  have hsub : ∀ i, ContinuousAt
      (fun p : (Fin 6 → ℝ) × ℂ => sinLog (p.2 - markTau p.1 i)) (a, w) := fun i =>
    (differentiableAt_sinLog (MarkConfig.offsets_mem hw hi i).1.1
      (MarkConfig.offsets_mem hw hi i).1.2).continuousAt.comp
        (f := fun p : (Fin 6 → ℝ) × ℂ => p.2 - markTau p.1 i) (x := (a, w))
        (by fin_cases i <;> simp only [markTau] <;> fun_prop)
  have hadd : ∀ i, ContinuousAt
      (fun p : (Fin 6 → ℝ) × ℂ => sinLog ((markKappa p.1 i : ℂ) - p.2)) (a, w) := fun i =>
    (differentiableAt_sinLog (MarkConfig.offsets_mem hw hi i).2.1
      (MarkConfig.offsets_mem hw hi i).2.2).continuousAt.comp
        (f := fun p : (Fin 6 → ℝ) × ℂ => (markKappa p.1 i : ℂ) - p.2) (x := (a, w))
        (by fin_cases i <;> simp only [markKappa] <;> fun_prop)
  exact (continuousAt_const.sub (tendsto_finsetSum _ fun i _ => hsub i)).add
    (tendsto_finsetSum _ fun i _ => hadd i)

/-- Near a shape the saddle is given by the logarithm of its exponential. -/
theorem saddlePoint_eventually_eq (h : IsShape a) : ∀ᶠ b in 𝓝 a, saddlePoint b =
    saddlePoint a + log (saddleUnit b / saddleUnit a) / (2 * Real.pi * I) := by
  set w₀ := saddlePoint a with hw₀
  have hs := h.saddlePoint_spec
  have hI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hU : saddleUnit a ≠ 0 := h.exp_saddlePoint ▸ exp_ne_zero _
  set W := fun b => w₀ + log (saddleUnit b / saddleUnit a) / (2 * Real.pi * I) with hW
  have hcU : ContinuousAt saddleUnit a := h.differentiableAt_saddleUnit.continuousAt
  have hcW : ContinuousAt W a := by
    have h1 : saddleUnit a / saddleUnit a ∈ slitPlane := by simp [div_self hU]
    exact continuousAt_const.add (((hcU.div_const _).clog h1).div_const _)
  have hWa : W a = w₀ := by simp [hW, div_self hU]
  have hcd : ContinuousAt (fun b => shapeDeriv b (W b)) a := by
    have := h.continuousAt_shapeDeriv h.saddlePoint_mem_domain hs.im_pos
    rw [← hw₀, ← hWa] at this
    exact this.comp (f := fun b => (b, W b)) (x := a) (continuousAt_id.prodMk hcW)
  have hshape : ∀ᶠ b in 𝓝 a, IsShape b := isOpen_setOf_isShape.mem_nhds h
  have hre := (continuous_re.continuousAt.comp hcW)
  obtain ⟨i, hi⟩ := hs.left
  obtain ⟨j, hj⟩ := hs.right
  have hτ : ContinuousAt (fun b => markTau b i) a := by
    fin_cases i <;> simp only [markTau] <;> fun_prop
  have hκ : ContinuousAt (fun b => markKappa b j) a := by
    fin_cases j <;> simp only [markKappa] <;> fun_prop
  have h1 : ∀ᶠ b in 𝓝 a, 0 < (W b).re - markTau b i := (hre.sub hτ).eventually
    (eventually_gt_nhds (show 0 < (W a).re - markTau a i by rw [hWa]; exact sub_pos.2 hi))
  have h2 : ∀ᶠ b in 𝓝 a, 0 < markKappa b j - (W b).re := (hκ.sub hre).eventually
    (eventually_gt_nhds (show 0 < markKappa a j - (W a).re by rw [hWa]; exact sub_pos.2 hj))
  have h3 : ∀ᶠ b in 𝓝 a, 0 < (W b).im := (continuous_im.continuousAt.comp hcW).eventually
    (eventually_gt_nhds (show 0 < (W a).im by rw [hWa]; exact hs.im_pos))
  have h4 := (hcd.norm).eventually (eventually_lt_nhds (b := 2 * Real.pi)
    (by simpa [hWa, hw₀, hs.deriv_eq] using Real.two_pi_pos))
  have h5 := hcU.eventually_ne hU
  filter_upwards [hshape, h1, h2, h3, h4, h5] with b hb h1 h2 h3 h4 h5
  refine hb.saddlePoint_eq ⟨⟨i, sub_pos.1 h1⟩, ⟨j, sub_pos.1 h2⟩, h3, ?_⟩
  have hd : W b ∈ hb.marks.domain := by
    simpa [re_add_im] using MarkConfig.mem_domain_of_between (C := hb.marks) (y := (W b).im)
      ⟨i, (sub_pos.1 h1).le⟩ ⟨j, (sub_pos.1 h2).le⟩
  have hexp : exp (2 * Real.pi * W b * I) = saddleUnit b := by
    rw [show (2 * Real.pi * W b * I : ℂ) =
      2 * Real.pi * w₀ * I + log (saddleUnit b / saddleUnit a) by
        simp only [hW]; field_simp, exp_add, exp_log (div_ne_zero h5 hU), hw₀, h.exp_saddlePoint]
    field_simp
  have h0 : sineSum b (W b) = 0 := by
    rw [sineSum_eq, hexp, ← hb.exp_saddlePoint, ← sineSum_eq]
    exact hb.saddlePoint_spec.sineSum_eq_zero hb
  have he := exp_shapeDeriv hb hd h3
  rw [sineSum, ← eq_neg_iff_add_eq_zero] at h0
  rw [h0, neg_div, div_self (prod_sin_tau_ne_zero hb hd h3), neg_neg] at he
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 he
  rw [hn, norm_mul, norm_intCast] at h4
  simp only [norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_eq_abs, norm_I, mul_one,
    abs_of_pos Real.pi_pos] at h4
  have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simpa [hn0] using hn

/-- The saddle moves differentiably with the shape. -/
theorem differentiableAt_saddlePoint (h : IsShape a) : DifferentiableAt ℝ saddlePoint a := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h.saddlePoint_eventually_eq
  have hU : saddleUnit a ≠ 0 := h.exp_saddlePoint ▸ exp_ne_zero _
  have h1 : saddleUnit a / saddleUnit a ∈ slitPlane := by simp [div_self hU]
  have h2 : DifferentiableAt ℝ (fun b => saddleUnit b / saddleUnit a) a := by
    simpa only [div_eq_mul_inv] using h.differentiableAt_saddleUnit.mul_const (saddleUnit a)⁻¹
  have h3 : DifferentiableAt ℝ (fun b => log (saddleUnit b / saddleUnit a)) a :=
    DifferentiableAt.comp (f := fun b => saddleUnit b / saddleUnit a) (g := log) a
      ((differentiableAt_log h1).restrictScalars ℝ) h2
  simpa only [div_eq_mul_inv] using
    (h3.mul_const ((2 * Real.pi * I : ℂ))⁻¹).const_add (saddlePoint a)

theorem continuousAt_saddlePoint (h : IsShape a) : ContinuousAt saddlePoint a :=
  h.differentiableAt_saddlePoint.continuousAt

end IsShape

end QuantumGroup.SixJAsymptotic
