import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profiles of a slide

Along a slide the first coordinate runs slowly through the finger and then to the edge, and the
height is squeezed into a thin band about the interval from the edge to a given height.

## Main results

* `Canon.Sutured.exists_slideProgress`
* `Canon.Sutured.exists_bandCap`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Sutured

/-- An increasing function that is linear of slope `ε` about its zero `r₀` up to `3 / 2`, is `r`
at `2` and grows with slope `ε` from there. -/
theorem exists_slideProgress {ε r r₀ : ℝ} (hε : 0 < ε) (hr : ε * (2 - r₀) ≤ r) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y, 0 < deriv κ y) ∧ StrictMono κ ∧
      (∀ y ≤ 3 / 2, κ y = ε * (y - r₀)) ∧ (∀ y, 2 ≤ y → κ y = r + ε * (y - 2)) := by
  set κ : ℝ → ℝ :=
    fun y => ε * (y - r₀) + (r - ε * (2 - r₀)) * Real.smoothTransition (2 * y - 3)
  have hS : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (2 * y - 3) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hd : ∀ y, 0 < deriv κ y := fun y => by
    have h : HasDerivAt κ
        (ε + (r - ε * (2 - r₀)) * deriv (fun y => Real.smoothTransition (2 * y - 3)) y) y := by
      simpa [κ] using ((hasDerivAt_id y).sub_const r₀).const_mul ε |>.fun_add
        (((hS.differentiable (by simp) y).hasDerivAt).const_mul (r - ε * (2 - r₀)))
    rw [h.deriv]
    have hm : Monotone fun y : ℝ => Real.smoothTransition (2 * y - 3) :=
      Real.smoothTransition.monotone.comp fun a b h => by linarith
    have := mul_nonneg (sub_nonneg.2 hr) (hm.deriv_nonneg (x := y))
    linarith
  refine ⟨κ, (contDiff_const.mul (contDiff_id.sub contDiff_const)).add (contDiff_const.mul hS),
    hd, strictMono_of_deriv_pos hd, fun y hy => ?_, fun y hy => ?_⟩
  · simp [κ, Real.smoothTransition.zero_of_nonpos (show 2 * y - 3 ≤ 0 by linarith)]
  · simp only [κ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * y - 3 by linarith)]
    ring

/-- The identity on the non-positive reals, increasing, below `η`. -/
private def satAbove (η u : ℝ) : ℝ := η * boundedPush (u / η)

private theorem satAbove_spec {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (satAbove η) ∧ (∀ u, u ≤ 0 → satAbove η u = u) ∧
      (∀ u, 0 < u → 0 < satAbove η u) ∧ (∀ u, satAbove η u < η) ∧
      ∀ u, 0 < deriv (satAbove η) u := by
  refine ⟨contDiff_const.mul (contDiff_boundedPush.comp (contDiff_id.div_const η)),
    fun u hu => ?_, fun u hu => mul_pos hη (boundedPush_pos (div_pos hu hη)), fun u => ?_,
    fun u => ?_⟩
  · rw [satAbove, boundedPush_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hη.le),
      mul_div_cancel₀ _ hη.ne']
  · calc η * boundedPush (u / η) < η * (1 / 10) := mul_lt_mul_of_pos_left (boundedPush_lt _) hη
      _ < η := by linarith
  · have h : HasDerivAt (satAbove η) (η * (deriv boundedPush (u / η) * (1 / η))) u :=
      (((contDiff_boundedPush.differentiable (by simp) _).hasDerivAt).comp u
        ((hasDerivAt_id u).div_const η)).const_mul η
    rw [h.deriv]
    have := deriv_boundedPush_pos (u / η)
    positivity

/-- For every positive `m` an increasing map of the line that keeps the sign, is the identity on
`[0, m]` and has its values in `(-η, m + η)`, smooth in both variables. -/
theorem exists_bandCap {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry Q) ∧ ∀ m, 0 < m →
      (∀ x, 0 < deriv (Q m) x) ∧ (∀ x, (0 < Q m x ↔ 0 < x) ∧ (Q m x = 0 ↔ x = 0)) ∧
      (∀ x, Q m x ∈ Ioo (-η) (m + η)) ∧ (∀ x ∈ Icc 0 m, Q m x = x) ∧ ∀ x, m < x → m < Q m x := by
  obtain ⟨hc, hid, hpos, hlt, hd⟩ := satAbove_spec hη
  set θ : ℝ → ℝ := fun x => -satAbove η (-x)
  have hθc : ContDiff ℝ ∞ θ := (hc.comp contDiff_neg).neg
  have hθid : ∀ x, 0 ≤ x → θ x = x := fun x hx => by simp [θ, hid (-x) (by linarith)]
  have hθneg : ∀ x, x < 0 → θ x < 0 ∧ -η < θ x := fun x hx =>
    ⟨neg_neg_of_pos (hpos _ (by linarith)), neg_lt_neg (hlt _)⟩
  have hθd : ∀ x, HasDerivAt θ (deriv (satAbove η) (-x)) x := fun x => by
    simpa [θ, comp_def, Pi.neg_def] using (((hc.differentiable (by simp) (-x)).hasDerivAt).comp x
      (hasDerivAt_neg x)).neg
  refine ⟨fun m x => m + satAbove η (θ x - m), ?_, fun m hm => ⟨fun x => ?_, fun x => ?_,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · exact contDiff_fst.add (hc.comp ((hθc.comp contDiff_snd).sub contDiff_fst))
  · have h := (((hc.differentiable (by simp) (θ x - m)).hasDerivAt).comp x
      ((hθd x).sub_const m)).const_add m
    rw [show deriv (fun x => m + satAbove η (θ x - m)) x = _ from h.deriv]
    exact mul_pos (hd _) (hd _)
  · rcases lt_trichotomy x 0 with h | h | h
    · obtain ⟨h1, -⟩ := hθneg x h
      simp only [hid _ (by linarith : θ x - m ≤ 0), add_sub_cancel]
      exact ⟨iff_of_false h1.not_gt h.not_gt, iff_of_false h1.ne h.ne⟩
    · subst h
      simp [hθid 0 le_rfl, hid (-m) (by linarith)]
    · have h1 : 0 < m + satAbove η (θ x - m) := by
        rcases le_or_gt (θ x - m) 0 with h2 | h2
        · rw [hid _ h2, add_sub_cancel, hθid x h.le]; exact h
        · linarith [hpos _ h2]
      exact ⟨iff_of_true h1 h, iff_of_false h1.ne' h.ne'⟩
  · show -η < m + satAbove η (θ x - m) ∧ m + satAbove η (θ x - m) < m + η
    refine ⟨?_, by linarith [hlt (θ x - m)]⟩
    rcases le_or_gt (θ x - m) 0 with h2 | h2
    · rw [hid _ h2, add_sub_cancel]
      rcases lt_or_ge x 0 with h | h
      · exact (hθneg x h).2
      · rw [hθid x h]; linarith
    · linarith [hpos _ h2]
  · simp only [hθid x hx.1, hid (x - m) (by linarith [hx.2]), add_sub_cancel]
  · simp only [hθid x (hm.trans hx).le]
    linarith [hpos (x - m) (by linarith)]

end Canon.Sutured

end
