/-
Sections over the cylinder cut off by functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSplit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels

/-!
# Cutting off in time

The operators over the cylinder commute with cut-offs which depend slowly on the time, up to a small
error.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsTimeCutoff`: functions of the time with a small derivative.
* `FurtherProofs.MonopoleKnot.IsTimeCutoff.cut`: cutting off.

## Main results

* `FurtherProofs.MonopoleKnot.IsTimeCutoff.exists_norm_line_cut_le`: two operators which are near
  each other where the cut-off lives.
* `FurtherProofs.MonopoleKnot.IsTimeCutoff.cut_add_cut`: sections are sums of their parts.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The function `θ` of the time is a cut-off whose derivative is at most `δ`. -/
structure IsTimeCutoff (δ : ℝ) (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  abs_le (t : ℝ) : |θ t| ≤ 1
  abs_deriv_le (t : ℝ) : |deriv θ t| ≤ δ

/-- A slow step in the direction `s` of the time. -/
theorem isTimeCutoff_step {s T δ : ℝ} (hs : |s| = 1) (hδ : 0 < δ) (hT : 4 / δ ≤ T) :
    IsTimeCutoff δ fun t => Real.smoothTransition (2 / T * (s * t) - 1) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop), fun t => ?_, fun t => ?_⟩
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have h1 := HasDerivAt.comp t ((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero _).hasDerivAt ((((hasDerivAt_id t).const_mul s).const_mul (2 / T)).sub_const 1)
    have h2 : 0 < 2 / T := by positivity
    rw [show deriv (fun t => Real.smoothTransition (2 / T * (s * t) - 1)) t = _ from h1.deriv,
      mul_one, abs_mul, abs_mul, hs, mul_one, abs_of_pos h2,
      abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    refine (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _) h2.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hT0, ← div_le_iff₀' hδ]
    norm_num
    exact hT

namespace IsTimeCutoff

variable {δ δ' : ℝ} {θ θ' : ℝ → ℝ}

/-- What two cut-offs with disjoint supports leave over. -/
theorem one_sub_sub (h : IsTimeCutoff δ θ) (h' : IsTimeCutoff δ' θ') (h0 : ∀ t, 0 ≤ θ t)
    (h0' : ∀ t, 0 ≤ θ' t) (hθ : ∀ t, θ t = 0 ∨ θ' t = 0) :
    IsTimeCutoff (δ + δ') fun t => 1 - θ t - θ' t := by
  refine ⟨(contDiff_const.sub h.contDiff).sub h'.contDiff, fun t => ?_, fun t => ?_⟩
  · have h1 := (_root_.abs_le.1 (h.abs_le t)).2
    have h2 := (_root_.abs_le.1 (h'.abs_le t)).2
    rw [_root_.abs_le]
    rcases hθ t with h3 | h3 <;> constructor <;> linarith [h0 t, h0' t]
  · have h1 := ((h.contDiff.differentiable (by simp) t).hasDerivAt.const_sub 1).sub
      (h'.contDiff.differentiable (by simp) t).hasDerivAt
    rw [show deriv (fun t => 1 - θ t - θ' t) t = _ from h1.deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (h.abs_deriv_le t) (h'.abs_deriv_le t)

variable (D : SliceDatum)

theorem isSharedCutoff (h : IsTimeCutoff δ θ) : D.metric.cylinder.IsSharedCutoff D.metric.cylinder
    (.refl _) δ (fun p => θ p.1) fun p => θ p.1 where
  toIsIdentification := MetricFrame.isIdentification_refl_iff.2 rfl
  contMDiff := h.contDiff.contMDiff.comp contMDiff_fst
  contMDiff' := h.contDiff.contMDiff.comp contMDiff_fst
  tsupport_subset := subset_univ _
  tsupport_subset' := subset_univ _
  apply_eq _ _ := rfl
  abs_le p := h.abs_le p.1
  nonneg := (abs_nonneg _).trans (h.abs_deriv_le 0)
  sum_sq_frameDeriv_le p := by
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
        (fun q : ℝ × D.Slice => θ q.1) p :=
      ((h.contDiff.contMDiff.comp contMDiff_fst).mdifferentiable (by simp)) p
    have h2 : frameDeriv D.metric.cylinder.frame 0 (fun q : ℝ × D.Slice => θ q.1) p =
        deriv θ p.1 := frameDeriv_cylinderFrame_zero h1
    have h3 (i : Fin 3) :
        frameDeriv D.metric.cylinder.frame i.succ (fun q : ℝ × D.Slice => θ q.1) p = 0 :=
      (frameDeriv_cylinderFrame_succ h1 i).trans
        (frameDeriv_fun_const _ _ (θ p.1) _ : frameDeriv D.metric.frame i (fun _ => θ p.1) p.2 = 0)
    rw [Fin.sum_univ_succ, h2]
    simp only [h3]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h.abs_deriv_le p.1) 2

/-- **Cutting off in time.** -/
def cut (h : IsTimeCutoff δ θ) : D.spinc.pairs.jets →L[ℝ] D.spinc.pairs.jets :=
  (h.isSharedCutoff D).cutJets (MetricBundle.isIdentification_refl _)

/-- **Operators over the cylinder on parts of sections**, where two operators are near each other
on the part. -/
theorem exists_norm_line_cut_le : ∃ C, 0 ≤ C ∧ ∀ {δ : ℝ} {θ : ℝ → ℝ} (h : IsTimeCutoff δ θ) {ε : ℝ}
    {b b' : ℝ →ᵇ D.ZeroTerm}, 0 ≤ ε → (∀ t, θ t ≠ 0 → ‖b' t - b t‖ ≤ ε) → ∀ v,
      ‖D.line b' (h.cut D v)‖ ≤ ‖D.line b v‖ + C * (δ + ε) * ‖v‖ := by
  set a := ‖symbolMap pairSymbol‖
  set c := ‖(slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace)‖ *
    ‖(slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair)‖
  refine ⟨a + c, by positivity, fun {δ θ} h {ε b b'} hε hb v => ?_⟩
  have h1 : (h.isSharedCutoff D).Intertwines (MetricBundle.isIdentification_refl _) (D.line b)
      (D.line b') (a * δ + ‖(slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace)‖ *
        ε * ‖(slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair)‖) :=
    (MetricFrame.IsSharedCutoff.intertwines_symbol _ _ (symbolMap pairSymbol)).add
      ((h.isSharedCutoff D).intertwines_sliceTerm (c := 0) (θ := θ)
        (MetricBundle.isIdentification_refl _) (fun p _ => by rw [add_zero]; rfl)
        h.contDiff.continuous h.abs_le (fun _ => rfl) hε _ _ _ fun t ht => by
          rw [add_zero]
          exact hb t ht)
  have h2 := (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add ((h.isSharedCutoff D).norm_cutLp_le (D.line b v)) (h1.comm_cut v))
  refine h2.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) _)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h.abs_deriv_le 0)
  have ha : 0 ≤ a := norm_nonneg _
  have hc : 0 ≤ c := by positivity
  nlinarith

variable {D} in
theorem coeFn_jetValue_cut (h : IsTimeCutoff δ θ) (v : D.spinc.pairs.jets) :
    D.spinc.pairs.jetValue (h.cut D v) =ᵐ[D.metric.cylinder.volume]
      fun p => θ p.1 • D.spinc.pairs.jetValue v p := by
  rw [cut, MetricFrame.IsSharedCutoff.jetValue_cutJets]
  exact (h.isSharedCutoff D).coeFn_cutLp _

variable {D} in
theorem cut_zero (h : IsTimeCutoff δ fun _ => 0) (v : D.spinc.pairs.jets) : h.cut D v = 0 := by
  refine MetricBundle.injective_jetValue _ (Lp.ext ?_)
  rw [map_zero]
  filter_upwards [h.coeFn_jetValue_cut v, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume]
    with p h1 h2
  rw [h1, h2, zero_smul]
  rfl

variable {D} in
/-- **Sections are sums of their parts.** -/
theorem cut_add_cut (h : IsTimeCutoff δ θ) (h' : IsTimeCutoff δ' θ') {δ'' : ℝ} {θ'' : ℝ → ℝ}
    (h'' : IsTimeCutoff δ'' θ'') (hs : ∀ t, θ t + θ' t + θ'' t = 1) (v : D.spinc.pairs.jets) :
    h.cut D v + h'.cut D v + h''.cut D v = v := by
  refine MetricBundle.injective_jetValue _ (Lp.ext ?_)
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (D.spinc.pairs.jetValue (h.cut D v) +
    D.spinc.pairs.jetValue (h'.cut D v)) (D.spinc.pairs.jetValue (h''.cut D v)),
    Lp.coeFn_add (D.spinc.pairs.jetValue (h.cut D v)) (D.spinc.pairs.jetValue (h'.cut D v)),
    h.coeFn_jetValue_cut v, h'.coeFn_jetValue_cut v, h''.coeFn_jetValue_cut v]
    with p h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, ← add_smul, ← add_smul, hs, one_smul]

end IsTimeCutoff

end FurtherProofs.MonopoleKnot
