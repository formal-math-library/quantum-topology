/-
The life of a vertex of the link with one saddle.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Surface

/-!
# Vertices with one saddle

A vertex of the link whose chord changes its other end once has three events: its birth, the
saddle and its death.  It has two partners.

## Main results

* `LowDimensionalTopology.Movie.exists_birth_saddle_death`.
* `LowDimensionalTopology.Movie.saddleSteps_eq_singleton`: a saddle between a birth and a death is the only
  one of its point.
-/

open Finset Function Equiv

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} [NeZero T] {m : Movie M T}

/-- A point changes at two pages at least. -/
theorem nextChange_ne_self {p : Fin M} (u : {s // p ∈ m.changedAt s}) :
    m.nextChange p u ≠ u := fun e => by
  have h := mate_nextChange u
  rw [e] at h
  exact mem_changed.1 u.2 h

/-- **The life of a vertex with one saddle.** -/
theorem exists_birth_saddle_death {p : Fin M} {t : ZMod T} (h : m.saddleSteps p = {t})
    (hp : p ∈ m.linkPts) :
    ∃ b d, p ∈ m.changedAt b ∧ m.IsBirthAt b ∧ p ∈ m.changedAt d ∧ m.IsDeathAt d ∧
      m.mate (b + 1) p = m.mate t p ∧ m.mate d p = m.mate (t + 1) p ∧
      (∀ s, p ∈ m.changedAt s → s = b ∨ s = t ∨ s = d) ∧
      ∀ v, m.mate v p = p ∨ m.mate v p = m.mate t p ∨ m.mate v p = m.mate (t + 1) p := by
  obtain ⟨hst, htc⟩ := mem_saddleSteps.1 (h ▸ mem_singleton_self t)
  have honly : ∀ s, p ∈ m.changedAt s → m.IsSaddleAt s → s = t := fun s hs g =>
    mem_singleton.1 (h ▸ mem_saddleSteps.2 ⟨g, hs⟩)
  obtain ⟨n, hndef⟩ : ∃ n, (m.nextChange p).symm ⟨t, htc⟩ = n := ⟨_, rfl⟩
  have hn : m.nextChange p n = ⟨t, htc⟩ := by rw [← hndef, apply_symm_apply]
  have hbval : m.mate (n + 1) p = m.mate t p := by rw [← mate_nextChange n, hn]
  have hnb : m.IsBirthAt n := by
    rcases event_of_mem_changedAt n.2 with ⟨g, -⟩ | ⟨-, -, g⟩ | ⟨g, -⟩
    · exact g
    · exact absurd (hbval.symm.trans g) (hst.2 p htc).1
    · refine absurd ?_ (nextChange_ne_self n)
      rw [hn]
      exact Subtype.ext (honly _ n.2 g).symm
  obtain ⟨d, hddef⟩ : ∃ d, m.nextChange p ⟨t, htc⟩ = d := ⟨_, rfl⟩
  have hdval : m.mate d p = m.mate (t + 1) p := by rw [← hddef, mate_nextChange]
  have hdd : m.IsDeathAt d := by
    rcases event_of_mem_changedAt d.2 with ⟨-, g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
    · exact absurd (hdval.symm.trans g) (hst.2 p htc).2
    · exact g
    · refine absurd ?_ (nextChange_ne_self (⟨t, htc⟩ : {s // p ∈ m.changedAt s}))
      rw [hddef]
      exact Subtype.ext (honly _ d.2 g)
  have hall : ∀ s, p ∈ m.changedAt s → s = (n : ZMod T) ∨ s = t ∨ s = (d : ZMod T) := by
    intro s hs
    rcases event_of_mem_changedAt hs with ⟨g, -⟩ | ⟨-, h₀, h₁⟩ | ⟨g, -⟩
    · obtain ⟨b, -, -, hu⟩ := exists_birth hp
      exact .inl ((hu s hs g).trans (hu n n.2 hnb).symm)
    · exact .inr (.inr (m.stop_unique p s d h₀ h₁
        (fun e => mem_changed.1 d.2 (e.trans (hdd.2 p d.2).symm)) (hdd.2 p d.2)))
    · exact .inr (.inl (honly s hs g))
  refine ⟨n, d, n.2, hnb, d.2, hdd, hbval, hdval, hall, ?_⟩
  refine fun v => forall_of_succ
    (P := fun v => m.mate v p = p ∨ m.mate v p = m.mate t p ∨ m.mate v p = m.mate (t + 1) p)
    (fun v hv => ?_) (t := t) (.inr (.inl rfl)) v
  by_cases hc : p ∈ m.changedAt v
  · rcases hall v hc with rfl | rfl | rfl
    · exact .inr (.inl hbval)
    · exact .inr (.inr rfl)
    · exact .inl (hdd.2 p d.2)
  · rw [changedAt, mem_changed, not_not] at hc
    rwa [← hc]

/-- **A saddle between a birth and a death is the only saddle of its point.** -/
theorem saddleSteps_eq_singleton {q : Fin M} (s : {s // q ∈ m.changedAt s})
    (hs : m.IsSaddleAt s) (hb : m.IsBirthAt ((m.nextChange q).symm s))
    (hd : m.IsDeathAt (m.nextChange q s)) : m.saddleSteps q = {(s : ZMod T)} := by
  set n := (m.nextChange q).symm s with hn
  set d := m.nextChange q s with hdd
  have hL : q ∈ m.linkPts := mem_linkPts.2 ⟨_, hb.2 q n.2⟩
  obtain ⟨b, -, -, hu⟩ := exists_birth hL
  have hdb : ¬ m.IsBirthAt d := fun g =>
    mem_changed.1 d.2 ((g.2 q d.2).trans (hd.2 q d.2).symm)
  have key : ∀ i, (m.nextChange q)^[i] n = n ∨ (m.nextChange q)^[i] n = s ∨
      (m.nextChange q)^[i] n = d := fun i => by
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e | e <;> rw [e]
      · exact .inr (.inl (apply_symm_apply _ _))
      · exact .inr (.inr rfl)
      · exact .inl (Subtype.ext ((hu _ (m.nextChange q d).2 (isBirthAt_nextChange d
          (not_isSaddleAt_of_isDeathAt hd) hdb)).trans (hu _ n.2 hb).symm))
  refine eq_singleton_iff_unique_mem.2 ⟨mem_saddleSteps.2 ⟨hs, s.2⟩, fun u hu' => ?_⟩
  obtain ⟨hsu, huc⟩ := mem_saddleSteps.1 hu'
  obtain ⟨i, hi⟩ := exists_iterate_nextChange n ⟨u, huc⟩
  rcases key i with e | e | e <;> rw [hi] at e <;> have e' := congrArg Subtype.val e
  · exact absurd (e' ▸ hsu : m.IsSaddleAt n) (not_isSaddleAt_of_isBirthAt hb)
  · exact e'
  · exact absurd (e' ▸ hsu : m.IsSaddleAt d) (not_isSaddleAt_of_isDeathAt hd)

end LowDimensionalTopology.Movie
