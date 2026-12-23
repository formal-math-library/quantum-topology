import Canon.Lemmas.Links3.Proofs.RicciFlow.WithSurgery

/-!
# Unscathed points

A point of the last stage of a history that no surgery has removed or made since the time `s` is
unscathed in the Ricci flow with surgery that belongs to the history.

## Main result

* `Published3.Links.UnscathedPoints.isUnscathed_iff`: the two notions agree.
-/

open Riemannian.Surgery

namespace Published3.Links.UnscathedPoints

open WithSurgery

universe u

/-- A point is unscathed in a history exactly when it is in the Ricci flow with surgery. -/
theorem isUnscathed_iff {s : ℝ} : {S : Stage.{u}} → (H : History S) → (h : IsHistory H) →
    (x : S.space.carrier) → (H.IsUnscathed s x ↔ (ofHistory H h).IsUnscathed s x)
  | _, .start _, _, _ => Iff.rfl
  | _, .surgery H _ old, h, x => or_congr_right <| by
    constructor
    · rintro ⟨hx, hu⟩
      exact ⟨⟨old x, old.map_source hx⟩, old.left_inv hx, (isUnscathed_iff H h.1 _).1 hu⟩
    · rintro ⟨⟨y, hy⟩, rfl, hu⟩
      refine ⟨old.map_target hy, ?_⟩
      change H.IsUnscathed s (old (old.symm y))
      rw [old.right_inv hy]
      exact (isUnscathed_iff H h.1 y).2 hu

end Published3.Links.UnscathedPoints
