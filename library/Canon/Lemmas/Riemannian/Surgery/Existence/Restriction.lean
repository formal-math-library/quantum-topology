/-
Histories truncated at an earlier time of the last stage.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Truncate
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory

/-!
# Histories up to an earlier time

A history truncated to a time `t` of its last stage is a history that ends at `t`, with the same
properties: bubbling off, conditions at all times and conditions along trajectories.

* `Riemannian.Surgery.Stage.truncate`, `History.truncate`: the truncation.
* `Riemannian.Surgery.History.IsBubblingOff.truncate`, `ForallTimes.truncate`,
  `ForallBack.truncate`, `IsUnscathed.truncate`, `ScalLEBack.truncate`: what passes to it.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

namespace History

/-- The history up to the time `t` of its last stage. -/
def truncate : {S : Stage.{u}} → History S → {t : ℝ} → (ht : t ∈ Ioc S.start S.finish) →
    History (S.truncate t ht.1 ht.2)
  | _, .start S, _, ht => .start (S.truncate _ ht.1 ht.2)
  | _, .surgery H B old, _, ht => .surgery H (B.truncate _ ht.1 ht.2) old

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S} {t : ℝ}
  {ht : t ∈ Ioc S.start S.finish}

/-- The truncation of a bubbling-off solution is one. -/
theorem IsBubblingOff.truncate (h : H.IsBubblingOff P) (ht : t ∈ Ioc S.start S.finish) :
    (H.truncate ht).IsBubblingOff P := by
  cases H with
  | start S => exact ⟨h.1, h.2.1.truncate ht.1 ht.2, h.2.2⟩
  | surgery H B old =>
    obtain ⟨hH, hsurg, hB⟩ := h
    refine ⟨hH, ?_, hB.truncate ht.1 ht.2⟩
    -- the conditions on a surgery only see the start of the new stage
    cases hsurg
    constructor <;> assumption

/-- Conditions at all times pass to the truncation, for conditions that do not see the end of
the stage. -/
theorem ForallTimes.truncate {p : Stage.{u} → ℝ → Prop} (h : H.ForallTimes p)
    (hp : ∀ (S : Stage.{u}) r, ∀ ht : t ∈ Ioc S.start S.finish, p S r → p (S.truncate t ht.1 ht.2) r)
    (ht : t ∈ Ioc S.start S.finish) : (H.truncate ht).ForallTimes p := by
  cases H with
  | start S => exact fun r hr => hp S r ht (h r ⟨hr.1, hr.2.trans ht.2⟩)
  | surgery H B old => exact ⟨h.1, fun r hr => hp _ r ht (h.2 r ⟨hr.1, hr.2.trans ht.2⟩)⟩

/-- Conditions along trajectories pass to the truncation. -/
theorem ForallBack.truncate {q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {s : ℝ}
    {x : S.space.carrier} (h : H.ForallBack q s x)
    (hq : ∀ (S : Stage.{u}) r, ∀ ht : t ∈ Ioc S.start S.finish, ∀ x,
      q S r x → q (S.truncate t ht.1 ht.2) r x)
    (ht : t ∈ Ioc S.start S.finish) : (H.truncate ht).ForallBack q s x := by
  cases H with
  | start S => exact fun r hr => hq S r ht x (h r ⟨hr.1, hr.2.trans ht.2⟩)
  | surgery H B old => exact ⟨fun r hr => hq _ r ht x (h.1 r ⟨hr.1, hr.2.trans ht.2⟩), h.2⟩

/-- A point unscathed back to a time is so in the truncation. -/
theorem IsUnscathed.truncate {s : ℝ} {x : S.space.carrier} (h : H.IsUnscathed s x)
    (ht : t ∈ Ioc S.start S.finish) : (H.truncate ht).IsUnscathed s x := by
  cases H with
  | start S => exact h
  | surgery H B old => exact h

/-- A bound along a trajectory holds in the truncation. -/
theorem ScalLEBack.truncate {s : ℝ} {B : ℝ → ℝ} {x : S.space.carrier} (h : H.ScalLEBack s B x)
    (ht : t ∈ Ioc S.start S.finish) : (H.truncate ht).ScalLEBack s B x := by
  cases H with
  | start S => exact ⟨h.1, fun r hr => h.2 r ⟨hr.1, hr.2.trans ht.2⟩⟩
  | surgery H S' old => exact ⟨fun r hr => h.1 r ⟨hr.1, hr.2.trans ht.2⟩, h.2⟩

/-- The family of the truncation is that of the history. -/
theorem family_truncate (ht : t ∈ Ioc S.start S.finish) (φ : Space 3 → S.space.carrier) :
    (H.truncate ht).family φ = H.family φ := by
  cases H <;> rfl

end History

end Riemannian.Surgery
