import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The swell, continued by constants

The swell of the drawn strands is flat at both ends of the unit interval, so its continuation by
`0` before and by `1` after is smooth.

## Main results

* `Canon.SlicedTangle.contDiff_swellStep`
-/

noncomputable section

open Set Real Filter
open scoped Topology ContDiff

namespace Canon

/-- A smooth function that vanishes on the negative axis, composed with a function that is not
positive at `c`, may be replaced by zero before `c`. -/
lemma contDiff_ite_comp {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {c : ℝ} (hc : k c ≤ 0) (n : ℕ)
    {F g : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF0 : ∀ x ≤ 0, F x = 0) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ n fun u => if u ≤ c then 0 else F (k u) * g u := by
  have hd : ∀ G h : ℝ → ℝ, ContDiff ℝ ∞ G → (∀ x ≤ 0, G x = 0) → ContDiff ℝ ∞ h →
      (∀ x ≤ 0, deriv G x = 0) ∧ ∀ u, HasDerivAt (fun u => if u ≤ c then 0 else G (k u) * h u)
        ((if u ≤ c then 0 else deriv G (k u) * (deriv k u * h u)) +
          if u ≤ c then 0 else G (k u) * deriv h u) u := by
    intro G h hG hG0 hh
    have hG' : ∀ x ≤ 0, deriv G x = 0 := fun x hx => by
      have h1 : HasDerivWithinAt G 0 (Iic x) x :=
        (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr (fun y hy => hG0 y (hy.trans hx))
          (hG0 x hx)
      exact ((uniqueDiffWithinAt_Iic x).eq_deriv _
        ((hG.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) h1)
    refine ⟨hG', fun u => ?_⟩
    have hp : HasDerivAt (fun u => G (k u) * h u)
        (deriv G (k u) * (deriv k u * h u) + G (k u) * deriv h u) u := by
      refine (((hG.differentiable (by simp) (k u)).hasDerivAt.comp u
        (hk.differentiable (by simp) u).hasDerivAt).mul
          (hh.differentiable (by simp) u).hasDerivAt).congr_deriv ?_
      simp [mul_assoc]
    rcases lt_trichotomy u c with hu | rfl | hu
    · rw [if_pos hu.le, if_pos hu.le, add_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds hu).mono fun v hv => if_pos hv.le)
    · rw [if_pos le_rfl, if_pos le_rfl, add_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := u)]
      refine HasDerivWithinAt.union
        ((hasDerivWithinAt_const u (Iic u) (0 : ℝ)).congr (fun v hv => if_pos hv)
          (if_pos le_rfl)) ?_
      have h0 : G (k u) = 0 := hG0 _ hc
      refine ((hp.congr_deriv (by simp [h0, hG' _ hc])).hasDerivWithinAt).congr (fun v hv => ?_) ?_
      · rcases eq_or_lt_of_le (mem_Ici.1 hv) with rfl | hv
        exacts [by simp [h0], if_neg hv.not_ge]
      · simp [h0]
    · rw [if_neg hu.not_ge, if_neg hu.not_ge]
      exact hp.congr_of_eventuallyEq ((eventually_gt_nhds hu).mono fun v hv => if_neg hv.not_ge)
  induction n generalizing F g with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u =>
      ((hd F g hF hF0 hg).2 u).continuousAt)
  | succ n ih =>
    obtain ⟨hF', hder⟩ := hd F g hF hF0 hg
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2
      ⟨fun u => (hder u).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [funext fun u => (hder u).deriv]
    exact (ih (contDiff_infty_iff_deriv.1 hF).2 hF'
      ((contDiff_infty_iff_deriv.1 hk).2.mul hg)).add
        (ih hF hF0 (contDiff_infty_iff_deriv.1 hg).2)

namespace SlicedTangle

/-- The swell, continued by `0` before and by `1` after the unit interval. -/
def swellStep (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then (if u ≤ 0 then 0 else swell u)
  else 1 - if 1 - u ≤ 0 then 0 else swell (1 - u)

lemma swell_one_sub (u : ℝ) : swell (1 - u) = 1 - swell u := by
  rw [swell, swell, show π * (1 - u) = π - π * u by ring, cos_pi_sub]
  rw [show (1 - -cos (π * u)) / 2 = 1 - (1 - cos (π * u)) / 2 by ring, smoothTransition_one_sub]

lemma swellStep_of_nonpos {u : ℝ} (h : u ≤ 0) : swellStep u = 0 := by
  rw [swellStep, if_pos (show u ≤ 1 / 2 by linarith), if_pos h]

lemma swellStep_of_one_le {u : ℝ} (h : 1 ≤ u) : swellStep u = 1 := by
  rw [swellStep, if_neg (show ¬u ≤ 1 / 2 by linarith), if_pos (show 1 - u ≤ 0 by linarith),
    sub_zero]

lemma swellStep_of_mem {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) : swellStep u = swell u := by
  rcases h.1.eq_or_lt with rfl | h0
  · simp [swellStep, swell]
  rcases h.2.eq_or_lt with rfl | h1
  · norm_num [swellStep, swell]
  unfold swellStep
  rw [if_neg (not_le.2 h0), if_neg (show ¬(1 - u ≤ 0) by linarith), swell_one_sub, sub_sub_cancel,
    ite_self]

lemma swellStep_one_sub (u : ℝ) : swellStep (1 - u) = 1 - swellStep u := by
  rcases le_or_gt u 0 with h | h
  · rw [swellStep_of_nonpos h, swellStep_of_one_le (by linarith), sub_zero]
  rcases le_or_gt 1 u with h1 | h1
  · rw [swellStep_of_one_le h1, swellStep_of_nonpos (by linarith), sub_self]
  rw [swellStep_of_mem ⟨h.le, h1.le⟩, swellStep_of_mem ⟨by linarith, by linarith⟩, swell_one_sub]

lemma contDiff_swellStep : ContDiff ℝ ∞ swellStep := by
  have hA : ContDiff ℝ ∞ fun u => if u ≤ 0 then 0 else swell u := by
    refine contDiff_infty.2 fun n => ?_
    have := contDiff_ite_comp (k := fun u => (1 - cos (π * u)) / 2) (c := 0)
      ((contDiff_const.sub (contDiff_const.mul contDiff_id).cos).div_const _) (by simp) n
      (F := smoothTransition) smoothTransition.contDiff
      (fun x hx => smoothTransition.zero_of_nonpos hx) (contDiff_const (c := (1 : ℝ)))
    simpa only [mul_one, swell] using this
  refine contDiff_ite_le hA (contDiff_const.sub (hA.comp (contDiff_const.sub contDiff_id))) ?_
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)]
    with u hu
  show (if u ≤ 0 then 0 else swell u) = 1 - if 1 - u ≤ 0 then 0 else swell (1 - u)
  rw [if_neg (not_le.2 hu.1), if_neg (show ¬(1 - u ≤ 0) by linarith [hu.2]), swell_one_sub,
    sub_sub_cancel]

end SlicedTangle

end Canon

end
