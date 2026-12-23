/-
Where a disc movie can be simplified.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Good
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Life
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Remove

/-!
# The cases of a step

A disc movie with more than two vertices of the link has an interior point of degree two or three
that can be merged, or two vertices that can be removed together, or a vertex that can be promoted.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.exists_step_cases`.
-/

open Finset Function Equiv

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} [NeZero T] {m : Movie M T}

/-- The changes next to the saddle of a vertex with one saddle are its birth and its death. -/
theorem isBirthAt_symm_nextChange_and_isDeathAt_nextChange {p : Fin M} {t : ZMod T}
    (h : m.saddleSteps p = {t}) (hp : p ∈ m.linkPts) (htc : p ∈ m.changedAt t) :
    m.IsBirthAt ((m.nextChange p).symm ⟨t, htc⟩) ∧ m.IsDeathAt (m.nextChange p ⟨t, htc⟩) := by
  obtain ⟨hst, -⟩ := mem_saddleSteps.1 (h ▸ mem_singleton_self t)
  obtain ⟨b, d, -, hb, -, hd, -, -, hall, -⟩ := exists_birth_saddle_death h hp
  constructor
  · obtain ⟨s, hs⟩ : ∃ s, (m.nextChange p).symm ⟨t, htc⟩ = s := ⟨_, rfl⟩
    have hnext : m.nextChange p s = ⟨t, htc⟩ := by rw [← hs, apply_symm_apply]
    rw [hs]
    rcases hall s s.2 with e | e | e
    · exact e ▸ hb
    · exact absurd (hnext.trans (Subtype.ext e.symm)) (nextChange_ne_self s)
    · have h1 := mate_nextChange s
      rw [hnext, e] at h1
      exact absurd (h1.trans (hd.2 p (e ▸ s.2))) (hst.2 p htc).1
  · rcases hall _ (m.nextChange p ⟨t, htc⟩).2 with e | e | e
    · have h1 := mate_nextChange (⟨t, htc⟩ : {s // p ∈ m.changedAt s})
      rw [e] at h1
      exact absurd (h1.symm.trans (hb.2 p (e ▸ (m.nextChange p ⟨t, htc⟩).2))) (hst.2 p htc).2
    · exact absurd (Subtype.ext e) (nextChange_ne_self (⟨t, htc⟩ : {s // p ∈ m.changedAt s}))
    · exact e ▸ hd

/-- If the chord that replaces the one of a vertex with one saddle at its first partner ends at a
death, the two are a pair. -/
theorem isPair_of_isDeathAt {p : Fin M} {t : ZMod T} (h : m.saddleSteps p = {t})
    (hp : p ∈ m.linkPts) (ha : m.mate t p ∈ m.linkPts) (hu : m.mate t p ∈ m.changedAt t)
    (hd : m.IsDeathAt (m.nextChange (m.mate t p) ⟨t, hu⟩)) : IsPair m p (m.mate t p) t := by
  obtain ⟨hst, htc⟩ := mem_saddleSteps.1 (h ▸ mem_singleton_self t)
  refine ⟨hp, h, .inl rfl, saddleSteps_eq_singleton ⟨t, hu⟩ hst ?_ hd, ha⟩
  obtain ⟨s, hs⟩ : ∃ s, (m.nextChange p).symm ⟨t, htc⟩ = s := ⟨_, rfl⟩
  have hnext : m.nextChange p s = ⟨t, htc⟩ := by rw [← hs, apply_symm_apply]
  have hb := (isBirthAt_symm_nextChange_and_isDeathAt_nextChange h hp htc).1
  rw [hs] at hb
  have hval : m.mate t p = m.mate (s + 1) p := by
    rw [← mate_nextChange s, hnext]
  obtain ⟨hq, hq'⟩ := nextChange_partner s
  rw [hnext] at hq'
  have key : ∀ q₀ q (hs' : q₀ ∈ m.changedAt (s : ZMod T)) (ht' : q ∈ m.changedAt t), q₀ = q →
      (m.nextChange q₀ ⟨s, hs'⟩ : ZMod T) = t →
      ((m.nextChange q).symm ⟨t, ht'⟩ : ZMod T) = s := by
    rintro q₀ q hs' ht' rfl e
    rw [show (⟨t, ht'⟩ : {u // q₀ ∈ m.changedAt u}) = m.nextChange q₀ ⟨s, hs'⟩ from
      Subtype.ext e.symm, symm_apply_apply]
  rw [key _ _ hq hu hval.symm hq']
  exact hb

/-- If the chord that comes before the one of a vertex with one saddle at its second partner starts
at a birth, the two are a pair. -/
theorem isPair_of_isBirthAt {p : Fin M} {t : ZMod T} (h : m.saddleSteps p = {t})
    (hp : p ∈ m.linkPts) (ha : m.mate (t + 1) p ∈ m.linkPts) (hu : m.mate (t + 1) p ∈ m.changedAt t)
    (hb : m.IsBirthAt ((m.nextChange (m.mate (t + 1) p)).symm ⟨t, hu⟩)) :
    IsPair m p (m.mate (t + 1) p) t := by
  obtain ⟨hst, htc⟩ := mem_saddleSteps.1 (h ▸ mem_singleton_self t)
  refine ⟨hp, h, .inr rfl, saddleSteps_eq_singleton ⟨t, hu⟩ hst hb ?_, ha⟩
  have hd := (isBirthAt_symm_nextChange_and_isDeathAt_nextChange h hp htc).2
  obtain ⟨hq, hq'⟩ := nextChange_partner (⟨t, htc⟩ : {s // p ∈ m.changedAt s})
  exact (congrArg m.IsDeathAt hq').mpr hd

/-- **The cases of a step.** -/
theorem IsDisc.exists_step_cases (h : m.IsDisc) (hL : 2 < m.linkPts.card) :
    (∃ p ∈ m.interior, (m.degree p = 2 ∨ m.degree p = 3) ∧ (linkSteps m p).card ≤ 1) ∨
      (∃ p a t, IsPair m p a t) ∨
      ∃ p ∈ m.linkPts, ∃ t, m.saddleSteps p = {t} ∧ m.mate t p ∈ m.linkPts ∧
        m.mate (t + 1) p ∈ m.linkPts ∧ m.mate (t + 1) (m.mate t p) ∈ m.interior := by
  rcases h.exists_good hL with h' | ⟨p, hp, t, hs, h₁, h₂, hy | ⟨hu, hd⟩ | ⟨hu, hb⟩⟩
  · exact .inl h'
  · exact .inr (.inr ⟨p, hp, t, hs, h₁, h₂, hy⟩)
  · exact .inr (.inl ⟨p, _, t, isPair_of_isDeathAt hs hp h₁ hu hd⟩)
  · exact .inr (.inl ⟨p, _, t, isPair_of_isBirthAt hs hp h₂ hu hb⟩)

end LowDimensionalTopology.Movie
