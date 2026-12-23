/-
Histories cut off at an earlier time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Truncate

/-!
# Truncation of a history

A bubbling-off solution on `[0, T]` restricts to one on `[0, t]` for `0 < t ≤ T`: the last stage
that has started strictly before `t` is shortened and the later ones are dropped.  At a time of
surgery this is the manifold before the surgery, whose volume is at least that of the one after it.

## Main results

* `Riemannian.Surgery.History.IsTruncationStable`: a property that passes to truncations.
* `Riemannian.Surgery.History.IsBubblingOff.exists_truncation`: the truncated history.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams} {d : ℝ}

namespace History

/-- A property of histories that passes to the history without its last stage and to the one with
that stage shortened. -/
structure IsTruncationStable (p : ∀ S : Stage.{u}, History S → Prop) : Prop where
  /-- The last stage may be dropped. -/
  drop_last : ∀ {A : Stage.{u}} (H : History A) (B : Stage.{u})
    (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
    p B (.surgery H B old) → p A H
  /-- A single stage may be shortened. -/
  shorten_start : ∀ (S : Stage.{u}) (t : ℝ) (h : S.start < t) (h' : t ≤ S.finish),
    p S (.start S) → p (S.truncate t h h') (.start _)
  /-- The stage after a surgery may be shortened. -/
  shorten_surgery : ∀ {A : Stage.{u}} (H : History A) (B : Stage.{u})
    (old : OpenPartialHomeomorph B.space.carrier A.space.carrier) (t : ℝ) (h : B.start < t)
    (h' : t ≤ B.finish), p B (.surgery H B old) → p (B.truncate t h h') (.surgery H _ old)

/-- Conjunctions of stable properties are stable. -/
theorem IsTruncationStable.and {p q : ∀ S : Stage.{u}, History S → Prop}
    (hp : IsTruncationStable p) (hq : IsTruncationStable q) :
    IsTruncationStable fun S H => p S H ∧ q S H where
  drop_last H B old h := ⟨hp.drop_last H B old h.1, hq.drop_last H B old h.2⟩
  shorten_start S t h h' hH :=
    ⟨hp.shorten_start S t h h' hH.1, hq.shorten_start S t h h' hH.2⟩
  shorten_surgery H B old t h h' hH :=
    ⟨hp.shorten_surgery H B old t h h' hH.1, hq.shorten_surgery H B old t h h' hH.2⟩

/-- A condition at all times that does not see the end of a stage is stable. -/
theorem isTruncationStable_forallTimes {p : Stage.{u} → ℝ → Prop}
    (hp : ∀ (B : Stage.{u}) (b : ℝ) (h : B.start < b) (h' : b ≤ B.finish),
      ∀ s ∈ Icc B.start b, p B s → p (B.truncate b h h') s) :
    IsTruncationStable fun _ H => H.ForallTimes p where
  drop_last _ _ _ h := h.1
  shorten_start S t h h' hH s hs := hp S t h h' s hs (hH s ⟨hs.1, hs.2.trans h'⟩)
  shorten_surgery _ B _ t h h' hH :=
    ⟨hH.1, fun s hs => hp B t h h' s hs (hH.2 s ⟨hs.1, hs.2.trans h'⟩)⟩

/-- **Truncation.** A bubbling-off solution has one that ends at a given earlier time `t` with the
same initial data, the same volume before `t` and every stable property; at `t` its volume is not
smaller. -/
theorem IsBubblingOff.exists_truncation :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → ∀ {t : ℝ}, t ∈ Ioc 0 S.finish →
      ∃ (A : Stage.{u}) (H' : History A), A.finish = t ∧ H'.IsBubblingOff P ∧
        (H.CapsNonneg → H'.CapsNonneg) ∧
        (H.first.HasScalBound d 0 → H'.first.HasScalBound d 0) ∧
        H'.first.volume 0 = H.first.volume 0 ∧
        (∀ p : ∀ B : Stage.{u}, History B → Prop, IsTruncationStable p → p S H → p A H') ∧
        (∀ s < t, H'.volumeAt s = H.volumeAt s) ∧ H.volumeAt t ≤ A.volume t := by
  intro S H
  induction H with
  | start S =>
    intro hbo t ht
    obtain ⟨h0, hval, hnorm⟩ := hbo
    have h : S.start < t := h0.trans_lt ht.1
    exact ⟨S.truncate t h ht.2, .start _, rfl, ⟨h0, hval.truncate h ht.2, hnorm⟩, fun hc => hc,
      fun hb => hb, rfl, fun p hp hH => hp.shorten_start S t h ht.2 hH,
      fun _ _ => rfl, le_rfl⟩
  | @surgery A H B old ih =>
    intro hbo t ht
    obtain ⟨hA, hsurg, hB⟩ := hbo
    rcases lt_or_ge B.start t with h | h
    · -- the conditions on a surgery only see the start of the new stage
      have hsurg' : IsSurgery P A (B.truncate t h ht.2) old := by
        cases hsurg
        constructor <;> assumption
      refine ⟨B.truncate t h ht.2, .surgery H _ old, rfl,
        ⟨hA, hsurg',
          hB.truncate h ht.2⟩, fun hc => hc, fun hb => hb, rfl,
        fun p hp hH => hp.shorten_surgery H B old t h ht.2 hH,
        fun _ _ => rfl, ?_⟩
      exact (volumeAt_of_start_le (H := History.surgery H B old) h.le).le
    · have htA : t ≤ A.finish := h.trans hsurg.time_eq.le
      obtain ⟨A', H', hfin, hbo', hcaps, hscal, hvol, hall, hat, hle⟩ := ih hA ⟨ht.1, htA⟩
      refine ⟨A', H', hfin, hbo', fun hc => hcaps hc.1, fun hb => hscal hb, hvol,
        fun p hp hH => hall p hp (hp.drop_last H B old hH), fun s hs => ?_, ?_⟩
      · rw [hat s hs]
        exact (if_neg (hs.trans_le h).not_ge).symm
      · refine le_trans ?_ hle
        rcases h.eq_or_lt with heq | hlt
        · subst heq
          rw [volumeAt_of_start_le (H := History.surgery H B old) le_rfl,
            volumeAt_of_start_le (A.start_lt_finish.le.trans hsurg.time_eq.ge)]
          borelize A.space.carrier B.space.carrier
          have hV := hsurg.volume_le
          rw [← Stage.volume_eq, ← Stage.volume_eq] at hV
          exact hV.trans_eq (by rw [hsurg.time_eq])
        · exact (if_neg hlt.not_ge).le

end History

end Riemannian.Surgery

end
