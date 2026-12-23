import Canon.Lemmas.Links3.Proofs.RicciFlow.WithSurgery
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints

/-!
# New points of a history of Ricci flows

A point of the last stage of a history is new at a time exactly if it is new there in the official
Ricci flow with surgery.

## Main results

* `Published3.Links.NewPoints.isNewAt_iff`: the comparison.
-/

open Riemannian.Surgery

namespace Published3.Links.NewPoints

universe u

/-- **The new points** of a history are those of the official Ricci flow with surgery. -/
theorem isNewAt_iff (s : ℝ) : {S : Stage.{u}} → (H : History S) → (h : WithSurgery.IsHistory H) →
    (x : S.space.carrier) →
    (H.IsNewAt s x ↔ RicciFlow.WithSurgery.IsNewAt s (WithSurgery.ofHistory H h) x)
  | _, .start _, _, _ => Iff.rfl
  | _, .surgery (A := A) H B old, h, x => by
    have hr : x ∈ Set.range (WithSurgery.ofSurgery old h.2).embed ↔ x ∈ old.source :=
      ⟨fun ⟨y, hy⟩ => hy ▸ old.map_target y.2, fun hx => ⟨⟨old x, old.map_source hx⟩,
        old.left_inv hx⟩⟩
    refine or_congr (and_congr eq_comm (not_congr hr.symm)) ⟨fun ⟨_, hx, hn⟩ =>
      ⟨⟨old x, old.map_source hx⟩, old.left_inv hx, (isNewAt_iff s H h.1 _).1 hn⟩, ?_⟩
    rintro ⟨y, rfl, hn⟩
    have hn' := (isNewAt_iff s H h.1 y.1).2 hn
    refine ⟨?_, old.map_target y.2, ?_⟩
    · exact h.2.time_eq ▸ hn'.le_start.trans_lt A.start_lt_finish
    · exact (old.right_inv y.2).symm ▸ hn'

end Published3.Links.NewPoints
