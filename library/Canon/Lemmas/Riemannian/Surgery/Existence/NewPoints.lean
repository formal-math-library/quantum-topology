/-
Points made by surgeries.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory

/-!
# Points made by surgeries

A point of the last stage that is not unscathed back to a time comes from a point that one of the
surgeries in between made.

* `Riemannian.Surgery.History.IsNewAt`: the trajectory of a point begins at a surgery.
* `Riemannian.Surgery.History.IsNewAt.isUnscathed`, `IsNewAt.not_isUnscathed`: it begins there.
* `Riemannian.Surgery.History.isUnscathed_or_exists_isNewAt`: the dichotomy.
-/

open Set

noncomputable section

namespace Riemannian.Surgery.History

universe u

/-- The surgery at the time `s` made the point where the trajectory of `x` begins. -/
def IsNewAt (s : ℝ) : {S : Stage.{u}} → History S → S.space.carrier → Prop
  | _, .start _, _ => False
  | _, .surgery H B old, x => (s = B.start ∧ x ∉ old.source) ∨
      (s < B.start ∧ x ∈ old.source ∧ H.IsNewAt s (old x))

/-- Points are made at the starts of stages. -/
theorem IsNewAt.le_start {s : ℝ} : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
    H.IsNewAt s x → s ≤ S.start
  | _, .start _, _, h => h.elim
  | _, .surgery _ _ _, _, h => Or.elim h (fun h => h.1.le) fun h => h.1.le

/-- A point is unscathed back to the time at which it was made. -/
theorem IsNewAt.isUnscathed {s : ℝ} : ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
    H.IsNewAt s x → H.IsUnscathed s x
  | _, .start _, _, h => h.elim
  | _, .surgery _ _ _, _, h =>
      Or.imp (fun h => h.1.ge) (fun h => ⟨h.2.1, h.2.2.isUnscathed⟩) h

/-- A point is not unscathed back to a time before it was made. -/
theorem IsNewAt.not_isUnscathed {s s' : ℝ} (hs : s' < s) :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.IsNewAt s x → ¬ H.IsUnscathed s' x
  | _, .start _, _, h => h.elim
  | _, .surgery _ _ _, _, h => fun hu => by
    rcases h with ⟨rfl, hx⟩ | ⟨hlt, -, h⟩ <;> rcases hu with hB | ⟨hx', hu⟩
    · linarith
    · exact hx hx'
    · linarith
    · exact IsNewAt.not_isUnscathed hs h hu

/-- **The dichotomy.** A point of a bubbling-off solution is unscathed back to a time `s ≥ 0`, or
was made after it. -/
theorem isUnscathed_or_exists_isNewAt {P : SurgeryParams} {s : ℝ} (hs : 0 ≤ s) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → ∀ x : S.space.carrier,
      H.IsUnscathed s x ∨ ∃ s' ∈ Ioc s S.finish, H.IsNewAt s' x
  | _, .start S, hH, _ => .inl (hH.1.le.trans hs)
  | _, .surgery (A := A) H B old, hH, x => by
    by_cases hB : B.start ≤ s
    · exact .inl (.inl hB)
    push Not at hB
    by_cases hx : x ∈ old.source
    · refine (isUnscathed_or_exists_isNewAt hs hH.1 (old x)).imp (fun h => .inr ⟨hx, h⟩)
        fun ⟨s', hs', h⟩ => ?_
      have hlt : s' < B.start :=
        hH.2.1.time_eq ▸ h.le_start.trans_lt A.start_lt_finish
      exact ⟨s', ⟨hs'.1, hlt.le.trans B.start_lt_finish.le⟩, Or.inr ⟨hlt, hx, h⟩⟩
    · exact .inr ⟨B.start, ⟨hB, B.start_lt_finish.le⟩, Or.inl ⟨rfl, hx⟩⟩

end Riemannian.Surgery.History

end
