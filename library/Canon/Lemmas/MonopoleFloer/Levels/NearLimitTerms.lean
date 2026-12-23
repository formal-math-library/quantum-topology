/-
The terms of pairs at near times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits
import Canon.Lemmas.MonopoleFloer.Lines.NearDegrees
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms

/-!
# The terms of pairs at near times

The part of order zero of the extended Hessian at a pair changes little if the pair and the metric
move a little, and if the perturbation is near a one-form.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_arrowCongr_limitTerm_sub_le`.
-/

open scoped ContDiff Manifold
open Filter MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot


/-- The values of an operator at near places are near each other. -/
private theorem exists_forall_norm_apply_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ {x y : E} {z : F}, ‖x - y‖ ≤ η → ‖A y - z‖ ≤ ε / 2 →
      ‖A x - z‖ ≤ ε := by
  refine ⟨ε / (2 * (‖A‖ + 1)), by positivity, fun {x y z} h h' => ?_⟩
  have h1 : ‖A (x - y)‖ ≤ ε / 2 := (A.le_opNorm_of_le h).trans <| by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 := norm_add_le_of_le h1 h'
  rwa [map_sub, sub_add_sub_cancel, add_halves] at h2

/-- Near pairs have near terms for a one-form. -/
private theorem SliceDatum.exists_norm_limitTerm_sub_le {D : SliceDatum} {c : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = fun _ => (c, 0)) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ {x' : MonopoleFloer.Field D.Slice} (hx' : IsSmoothField x'),
      fieldNorm D.frame 2 (x' - x) ≤ r → ‖D.limitTerm hx' - D.limitTerm hx‖ ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  obtain ⟨M, hM, h2⟩ := D.exists_norm_isPairTerm_sub_le
  refine ⟨ε / (M * C + 1), by positivity, fun {x'} hx' h => ?_⟩
  refine (h2 (isPairTerm_limitTerm hx') (isPairTerm_limitTerm hx) (r := C * (ε / (M * C + 1)))
    (by positivity) (fun y => ?_) fun v _ => ?_).trans ?_
  · have h3 := h1 _ (isSmoothField_sub hx' hx) y
    have h4 := mul_le_mul_of_nonneg_left h hC
    exact ⟨h3.1.trans h4, h3.2.trans h4⟩
  · rw [hD, fieldDerivative_const_succ, fieldDerivative_const_succ, sub_zero,
      fieldNorm_zero_field D.isLocalFrameOn]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- Perturbations near a one-form do not change the terms of bounded pairs much. -/
private theorem eventually_norm_limitTerm_sub_le {s : ℝ} {w : Y → Fin 3 → ℝ}
    {q : ℕ → MonopoleFloer.Field (P.datum s).Slice → MonopoleFloer.Field (P.datum s).Slice}
    (hq : (P.datum s).TendsToForm q w) (t R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {c : (P.datum s).Change}, c.perturbation = q n →
      ∀ {x : MonopoleFloer.Field (P.datum s).Slice} (hx : IsSmoothField x),
        fieldNorm (P.datum t).frame 7 (P.transfer s t x) ≤ R →
          let β : (P.datum s).ZeroTerm := c.datum.limitTerm hx
          ‖β - (P.datum s).limitTerm hx‖ ≤ η := by
  obtain ⟨C, hC, h1⟩ := (P.datum s).exists_norm_isPairTerm_sub_le
  have hη' : 0 < η / (C + 1) := by positivity
  filter_upwards [P.eventually_fieldNorm_fieldDerivative_le hq t R hη'] with n hn c hc x hx hxR
  have h2 : (P.datum s).IsPairTerm c.perturbation x (c.datum.limitTerm hx) :=
    SliceDatum.isPairTerm_limitTerm (D := c.datum) hx
  have h3 := SliceDatum.isPairTerm_limitTerm (D := P.datum s) hx
  refine (h1 h2 h3 hη'.le (fun p => ?_) fun v hv => ?_).trans ?_
  · rw [sub_self]
    exact ⟨norm_zero.trans_le hη'.le, norm_zero.trans_le hη'.le⟩
  · have h4 : fieldDerivative (P.datum s).perturbation ![v] x = 0 := fieldDerivative_const_succ ..
    rw [h4, sub_zero, hc]
    refine hn x hx ⟨1, const_mem_gaugeGroup norm_one, ?_⟩ v hv
    exact (congrArg (fieldNorm (P.datum t).frame 7) (gaugeField_one _)).trans_le hxR
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- Pairs at a near time whose components are near those of `x`. -/
private theorem exists_fieldNorm_le_and_sub_le (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ {s : ℝ}, |s - t| ≤ δ →
      ∀ {x' : MonopoleFloer.Field Y}, IsSmoothField x' →
        fieldNorm (P.datum t).frame 7 (P.transfer s t x' - x) ≤ δ →
          fieldNorm (P.datum t).frame 7 (P.transfer s t x') ≤ fieldNorm (P.datum t).frame 7 x + 1 ∧
            fieldNorm (P.datum t).frame 2 (x' - x) ≤ r := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ, hρ, h2⟩ := P.exists_fieldNorm_sub_le_of_transfer t 2 hx hr
  refine ⟨min ρ 1, lt_min hρ one_pos, fun {s} hs {x'} hx' h => ⟨?_, ?_⟩⟩
  · have h3 := fieldNorm_add_le (P.isLocalFrameOn t) 7
      (isSmoothField_sub (isSmoothField_transfer (P := P) (s := s) (t := t) hx') hx) hx
    rw [sub_add_cancel] at h3
    exact h3.trans ((add_comm _ _).trans_le (add_le_add_right (h.trans (min_le_right _ _)) _))
  · exact h2 s (hs.trans (min_le_left _ _)) x' hx'
      ((fieldNorm_mono (by norm_num) _).trans (h.trans (min_le_left _ _)))

/-- **The term of a pair near `x`** at a near time, for a perturbation near a one-form. -/
theorem exists_norm_arrowCongr_limitTerm_sub_le (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s : ℝ}, |s - t| ≤ δ → ∀ {w : Y → Fin 3 → ℝ}
      {q : ℕ → MonopoleFloer.Field (P.datum s).Slice → MonopoleFloer.Field (P.datum s).Slice},
      (P.datum s).TendsToForm q w → ∀ᶠ n in atTop, ∀ {c : (P.datum s).Change},
      c.perturbation = q n → ∀ {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x'),
        fieldNorm (P.datum t).frame 7 (P.transfer s t x' - x) ≤ δ →
          ‖(P.sliceChange s t).arrowCongr (P.sliceChange s t) (c.datum.limitTerm hx') -
            (P.datum t).limitTerm hx‖ ≤ ε := by
  have h1 := SliceDatum.exists_norm_limitTerm_sub_le (D := P.datum t) rfl hx (half_pos hε)
  obtain ⟨r, hr, h1⟩ := h1
  have h2 := P.exists_fieldNorm_le_and_sub_le t hx hr
  obtain ⟨δ, hδ, h2⟩ := h2
  refine ⟨δ, hδ, fun {s} hs {w q} hq => ?_⟩
  have h3 := exists_forall_norm_apply_sub_le
    ((P.sliceChange s t).arrowCongr (P.sliceChange s t)).toContinuousLinearMap hε
  obtain ⟨η, hη, h3⟩ := h3
  refine (P.eventually_norm_limitTerm_sub_le hq t (fieldNorm (P.datum t).frame 7 x + 1) hη).mono
    fun n hn c hc x' hx' hxx' => ?_
  have h4 := h2 hs hx' hxx'
  exact h3 (hn hc hx' h4.1)
    (le_of_eq_of_le (congrArg (‖· - _‖) (P.arrowCongr_limitTerm s t hx')) (h1 hx' h4.2))

end DataPath

end FurtherProofs.MonopoleKnot
