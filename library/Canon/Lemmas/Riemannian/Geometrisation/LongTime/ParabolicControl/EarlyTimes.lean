/-
Bubbling-off solutions have no surgery at early times.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Truncation
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.OfSequences

/-!
# Early times

A bubbling-off solution starts with `|Rm| ≤ 1`, so its scalar curvature needs a universal time to
pass a bound below `e⁴`.  With a threshold `Θ ≥ e⁴` no surgery happens before that time, and every
trajectory reaches back to the time `0`.

* `Riemannian.Surgery.exists_scalLEBack_zero_of_finish_le`: the time and the bound.

Route: high curvature needs a definite time.
-/

open scoped Manifold ContDiff
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

/-- **Early times.** Up to a universal time `t₁` a bubbling-off solution with `Θ ≥ e⁴` has no
surgery and scalar curvature at most a universal `K` along every trajectory back to the time
`0`. -/
theorem exists_scalLEBack_zero_of_finish_le :
    ∃ t₁ K : ℝ, 0 < t₁ ∧ ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S),
      H.IsBubblingOff P → Real.exp 4 ≤ P.Θ → S.finish ≤ t₁ →
        ∀ x, H.ScalLEBack 0 (fun _ => K) x := by
  obtain ⟨c, hc, B, hB4, hB⟩ := History.exists_le_finish_of_lt_scal.{u}
  refine ⟨c / 2, max B 9, half_pos hc, fun P S H => ?_⟩
  induction H with
  | start S =>
    rintro ⟨h0, hval, hnorm⟩ - hle x
    refine ⟨h0.le, fun t ht => ?_⟩
    by_contra! hlt
    rcases ht.1.eq_or_lt with rfl | htpos
    · have h1 := (le_abs_self _).trans (Global.abs_scal_le (S.metric 0) x)
      rw [show ((3 : ℕ) : ℝ) ^ 2 = 9 by norm_num] at h1
      linarith [hnorm x, le_max_right B 9]
    · have hst : S.start < t := h0.trans_lt htpos
      have := hB (H := History.start (S.truncate t hst ht.2)) ⟨h0, hval.truncate hst ht.2, hnorm⟩ x
        ((le_max_left B 9).trans_lt hlt)
      exact not_le.2 (by linarith) (this.trans ht.2)
  | @surgery A H C old _ =>
    rintro ⟨hA, hsurg, -⟩ hΘ hle x
    obtain ⟨y, hy⟩ := hsurg.exists_scal_eq
    have := hB hA y (hy ▸ hB4.trans_le hΘ)
    linarith [hsurg.time_eq, C.start_lt_finish]

end Riemannian.Surgery
