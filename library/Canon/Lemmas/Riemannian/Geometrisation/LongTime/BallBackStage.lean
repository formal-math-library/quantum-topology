/-
Seeing an earlier time of a history in the stage that exists then.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack

/-!
# An earlier time of a history

Dropping the stages after a time `t ≥ a` leaves a history whose last stage contains `t`.  A point
unscathed back to `a` has a trajectory in it, with the same conditions and the same values at the
times up to `t`.

* `Riemannian.Surgery.History.exists_stage`: the shorter history.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams} {S : Stage.{u}}

namespace History

variable {H : History S} {a : ℝ} {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}

/-- **The stage of an earlier time.** For `t` from `a` to the end there is a history whose last
stage contains `t` and in which the point, unscathed back to `a`, has the same trajectory at the
times up to `t`. -/
theorem exists_stage {x : S.space.carrier} (hH : H.IsBubblingOff P) (hu : H.IsUnscathed a x)
    (h : H.ForallBack p a x) {t : ℝ} (ht : t ∈ Icc a S.finish) :
    ∃ (S' : Stage.{u}) (H' : History S') (x' : S'.space.carrier),
      H'.IsBubblingOff P ∧ t ∈ Icc S'.start S'.finish ∧ H'.IsUnscathed a x' ∧
      H'.ForallBack p a x' ∧
      ∀ (f : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop), ∀ u ≤ t,
        H.valueBack f u x ↔ H'.valueBack f u x' := by
  induction H with
  | start S =>
    exact ⟨S, .start S, x, hH, ⟨(show S.start ≤ a from hu).trans ht.1, ht.2⟩, hu, h,
      fun _ _ _ => Iff.rfl⟩
  | @surgery A H B old ih =>
    rcases le_or_gt B.start t with hBt | hBt
    · exact ⟨B, .surgery H B old, x, hH, ⟨hBt, ht.2⟩, hu, h, fun _ _ _ => Iff.rfl⟩
    obtain ⟨hHA, hsurg, -⟩ := hH
    have haB : a < B.start := ht.1.trans_lt hBt
    obtain ⟨hx, hu'⟩ := hu.resolve_left haB.not_ge
    obtain ⟨S', H', x', h1, h2, h3, h4, h5⟩ :=
      ih hHA hu' (h.2 haB hx) ⟨ht.1, hBt.le.trans_eq hsurg.time_eq⟩
    refine ⟨S', H', x', h1, h2, h3, h4, fun f u hu => ?_⟩
    rw [valueBack, if_neg (hu.trans_lt hBt).not_ge]
    exact h5 f u hu

end History

end Riemannian.Surgery
