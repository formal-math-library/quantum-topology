/-
The movies of the proofs as sequences of page matchings.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Published3.Knot.PageMatching

/-!
# Movies of page matchings

The proofs on the number of Reidemeister moves describe the pages of a movie by functions that give
the partner of a point.  These are the official page matchings, with the same events.

## Main results

* `Published3.Links.PageMatching.exists_partner_eq_iff`: the pages.
* `Published3.Links.PageMatching.isDeath_iff`, `isSaddle_iff`: the events.
* `Published3.Links.PageMatching.isStep_iff`: the steps.
-/

open Function LowDimensionalTopology

namespace Published3.Links.PageMatching

variable {n : ℕ} {f : Fin n → Fin n} (P Q : Published3.NoncrossingMatching n)

/-- **The pages.** A function gives the partners on a page exactly when it is an involution without
crossings. -/
theorem exists_partner_eq_iff : (∃ P : Published3.NoncrossingMatching n, P.partner = f) ↔
    Involutive f ∧ Movie.IsNoncrossing f := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.partner_partner, fun p q hpq hq => ⟨?_, P.nested p q hpq hq⟩⟩
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · have := P.nested (P.partner q) p h (by rwa [P.partner_partner])
      rw [P.partner_partner] at this
      exact this.not_gt hq
    · rw [← h, P.partner_partner] at hq
      exact hq.ne rfl
  · exact fun ⟨h, h'⟩ => ⟨⟨f, h, fun i j hij hj => (h' i j hij hj).2⟩, rfl⟩

variable {P Q}

/-- The points where the partner on `Q` is a new one are those of `s`. -/
theorem changed_eq {s : Finset (Fin n)} (h : ∀ k ∈ s, P.partner k ≠ Q.partner k)
    (h' : ∀ k, k ∉ s → Q.partner k = P.partner k) :
    Movie.changed P.partner Q.partner = s := by
  ext k
  rw [Movie.mem_changed]
  exact ⟨fun hk => by_contra fun hs => hk (h' k hs).symm, h k⟩

/-- **The deaths.** -/
theorem isDeath_iff : Movie.IsDeath P.partner Q.partner ↔ P.IsDeath Q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (h.1 ▸ Nat.two_pos)
    obtain ⟨hc, hne⟩ := h.changed_eq P.partner_partner Q.partner_partner hi
    refine ⟨i, hne, h.2 i hi, h.2 _ (by simp [hc]), fun k h1 h2 => ?_⟩
    by_contra hk
    have := Movie.mem_changed.2 (Ne.symm hk)
    simp [hc, h1, h2] at this
  · rintro ⟨i, h1, h2, h3, h4⟩
    have hc : Movie.changed P.partner Q.partner = {i, P.partner i} := by
      refine changed_eq ?_ fun k hk => ?_
      · simp [h2, h3, P.partner_partner, h1, h1.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact h4 k hk.1 hk.2
    refine ⟨by rw [hc, Finset.card_pair h1.symm], ?_⟩
    simp [hc, h2, h3]

/-- **The births.** -/
theorem isBirth_iff : Movie.IsBirth P.partner Q.partner ↔ Q.IsDeath P :=
  Movie.isBirth_swap_iff.trans isDeath_iff

/-- **The saddles.** -/
theorem isSaddle_iff : Movie.IsSaddle P.partner Q.partner ↔ P.IsSaddle Q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq (Nat.succ_pos 3) h.1.symm)
    obtain ⟨hc, h1, h2⟩ := h.changed_eq P.partner_partner Q.partner_partner hi
    refine ⟨i, Q.partner i, (h.2 i hi).1, (h.2 _ (by simp [hc])).1, (h.2 i hi).2, h2.symm, rfl, h1,
      fun k h3 h4 h5 h6 => ?_⟩
    by_contra hk
    have := Movie.mem_changed.2 (Ne.symm hk)
    simp [hc, h3, h4, h5, h6] at this
  · rintro ⟨i, j, h1, h2, h3, h4, h5, h6, h7⟩
    have hj : Q.partner j = i := h5 ▸ Q.partner_partner i
    have hj' : Q.partner (P.partner j) = P.partner i := h6 ▸ Q.partner_partner _
    have hij : P.partner j ≠ i := fun h => h4 (by rw [← h, P.partner_partner])
    have hij' : P.partner j ≠ P.partner i := fun h => h3 (by
      rw [← P.partner_partner j, h, P.partner_partner])
    have hc : Movie.changed P.partner Q.partner = {i, j, P.partner i, P.partner j} := by
      refine changed_eq ?_ fun k hk => ?_
      · simp [h5, h6, hj, hj', P.partner_partner, h4, h4.symm, hij, hij.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact h7 k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
    refine ⟨?_, ?_⟩
    · rw [hc, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
        simp [h1.symm, h2.symm, h3.symm, h4, hij.symm, hij'.symm]
    · simp [hc, h5, h6, hj, hj', P.partner_partner, h1, h1.symm, h2, h2.symm, h3, h3.symm, hij',
        hij'.symm]

/-- **The steps.** -/
theorem isStep_iff : Movie.IsStep P.partner Q.partner ↔ P.IsStep Q := by
  have h : Movie.changed P.partner Q.partner = ∅ ↔ Q = P := by
    constructor
    · intro h
      obtain ⟨f, _, _⟩ := P
      obtain ⟨g, _, _⟩ := Q
      obtain rfl : f = g := funext fun k => by_contra fun hk => by
        simpa [h] using Movie.mem_changed.2 hk
      rfl
    · rintro rfl
      exact changed_eq (by simp) (by simp)
  rw [Movie.IsStep, Published3.NoncrossingMatching.IsStep, h, isBirth_iff, isDeath_iff, isSaddle_iff,
    or_left_comm (a := Q.IsDeath P)]

end Published3.Links.PageMatching
