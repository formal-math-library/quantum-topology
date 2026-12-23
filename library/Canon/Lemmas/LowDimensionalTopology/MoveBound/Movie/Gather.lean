/-
Rows of the grid of a movie gathered at one page.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridPromote
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Gathering rows of a grid of a movie

The life of a vertex with one saddle seen from a page at which it is inactive, and the commutations
that put the rows of a grid of a movie in the order of given keys: they exist when the chords of
each pair that changes its order are present together on some page.

## Main definitions

* `LowDimensionalTopology.Movie.IsPresent`

## Main results

* `LowDimensionalTopology.Movie.exists_life_from`
* `LowDimensionalTopology.Movie.GridChart.exists_gather`
* `LowDimensionalTopology.Movie.GridChart.exists_gather_at`
-/

open Finset Function Grid Grid.Diagram

namespace LowDimensionalTopology.Movie

variable {M T n : ℕ} [NeZero T] {m : Movie M T}

/-- The life of a vertex with one saddle, seen from a page at which it is inactive. -/
theorem exists_life_from {q : Fin M} {t s : ZMod T} (hq : q ∈ m.linkPts)
    (hs : m.saddleSteps q = {t}) (h₀ : m.mate s q = q) :
    ∃ b d, q ∈ m.changedAt b ∧ q ∈ m.changedAt d ∧ m.mate b q = q ∧ m.mate (d + 1) q = q ∧
      (b - s).val < (t - s).val ∧ (t - s).val < (d - s).val ∧
      (∀ x, q ∈ m.changedAt x → x = b ∨ x = t ∨ x = d) ∧
      (∀ w, (b - s).val < (w - s).val → (w - s).val ≤ (t - s).val →
        m.mate w q = m.mate t q) ∧
      (∀ w, (t - s).val < (w - s).val → (w - s).val ≤ (d - s).val →
        m.mate w q = m.mate (t + 1) q) ∧
      m.mate t q ∈ m.changedAt b ∧ m.mate (t + 1) q ∈ m.changedAt d := by
  obtain ⟨b, d, hb, hot, hod, hd, hall⟩ := exists_life hq hs
  have ht : m.IsSaddleAt t ∧ q ∈ m.changedAt t := mem_saddleSteps.1 (by simp [hs])
  have hne := ht.1.2 q ht.2
  have hT := ZMod.val_lt (d - b)
  have h₁t : (t + 1 - b).val = (t - b).val + 1 := val_add_one_sub (by omega)
  have seg₀ : ∀ w : ZMod T, 1 ≤ (w - b).val → (w - b).val ≤ (t - b).val →
      m.mate w q = m.mate t q := fun w h₁ h₂ =>
    (mate_eq_of_forall b w t h₂ fun x hx hx' hmem => by
      rcases hall x hmem with rfl | rfl | rfl
      · rw [sub_self, ZMod.val_zero] at hx; omega
      · omega
      · omega).symm
  have seg₁ : ∀ w : ZMod T, (t - b).val < (w - b).val → (w - b).val ≤ (d - b).val →
      m.mate w q = m.mate (t + 1) q := fun w h₁ h₂ =>
    mate_eq_of_forall b (t + 1) w (by omega) fun x hx hx' hmem => by
      rcases hall x hmem with rfl | rfl | rfl
      · rw [sub_self, ZMod.val_zero] at hx; omega
      · omega
      · omega
  -- the page is before the birth or after the death
  have hout : (s - b).val = 0 ∨ (d - b).val < (s - b).val := by
    by_contra h
    push Not at h
    by_cases h' : (s - b).val ≤ (t - b).val
    · exact hne.1 ((seg₀ s (by omega) h').symm.trans h₀)
    · exact hne.2 ((seg₁ s (by omega) h.2).symm.trans h₀)
  have hx : ∀ x : ZMod T, (x - s).val = if (s - b).val ≤ (x - b).val then
      (x - b).val - (s - b).val else (x - b).val + T - (s - b).val := fun x => by
    rw [show x - s = x - b - (s - b) by ring, val_sub_eq_ite]
  have hs' := ZMod.val_lt (s - b)
  have hb₀ : (b - b).val = 0 := by rw [sub_self, ZMod.val_zero]
  have hbd : m.mate (d + 1) q = q := by
    rcases event_of_mem_changedAt hd with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd ((seg₁ d hod le_rfl).symm.trans h) hne.2
    · exact h
    · have : d ∈ m.saddleSteps q := mem_saddleSteps.2 ⟨h, hd⟩
      rw [hs, mem_singleton] at this
      simp [this] at hod
  have hqb : q ∈ m.changedAt b := mem_changed.2 fun e => hb.2 (e ▸ hb.1)
  refine ⟨b, d, hqb, hd, hb.1, hbd, ?_, ?_, hall, fun w h₁ h₂ => ?_, fun w h₁ h₂ => ?_, ?_, ?_⟩
  · rw [hx, hx]; split_ifs <;> omega
  · rw [hx, hx]; split_ifs <;> omega
  · have := ZMod.val_lt (w - b)
    rw [hx, hx] at h₁ h₂
    exact seg₀ w (by split_ifs at h₁ h₂ <;> omega) (by split_ifs at h₁ h₂ <;> omega)
  · have := ZMod.val_lt (w - b)
    rw [hx, hx] at h₁ h₂
    exact seg₁ w (by split_ifs at h₁ h₂ <;> omega) (by split_ifs at h₁ h₂ <;> omega)
  · have h : (b + 1 - b).val = 1 := by rw [val_add_one_sub] <;> simp; omega
    rw [← seg₀ (b + 1) (by omega) (by omega)]
    exact (apply_mem_changed (m.involutive _) (m.involutive _) hqb).2
  · rw [← seg₁ d hod le_rfl]
    exact (apply_mem_changed (m.involutive _) (m.involutive _) hd).1

/-- The points that change after the page `e` are paired among themselves on the page `w`. -/
def IsPresent (m : Movie M T) (e w : ZMod T) : Prop :=
  ∀ a ∈ m.changedAt e, m.mate w a ∈ m.changedAt e ∧ m.mate w a ≠ a

omit [NeZero T] in
/-- Two points joined on a page and changed together at a birth or death are its only ones. -/
theorem eq_or_eq_of_pair {e : ZMod T} {a b z : Fin M} (he : m.IsBirthAt e ∨ m.IsDeathAt e)
    (ha : a ∈ m.changedAt e) (hb : b ∈ m.changedAt e) (hab : a ≠ b) (hz : z ∈ m.changedAt e) :
    z = a ∨ z = b := by
  have h : m.changedAt e = {a, b} := by
    refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb]) ?_).symm
    rw [card_pair hab]
    rcases he with g | g <;> exact g.1.le
  simpa [h] using hz

omit [NeZero T] in
/-- A pair that changes together and is joined on a page is present there. -/
theorem isPresent_of_mate {e w : ZMod T} {a b : Fin M} (he : m.IsBirthAt e ∨ m.IsDeathAt e)
    (ha : a ∈ m.changedAt e) (hb : b ∈ m.changedAt e) (hab : a ≠ b) (h : m.mate w a = b) :
    IsPresent m e w := fun z hz => by
  have h' : m.mate w b = a := by rw [← h, m.involutive w]
  rcases eq_or_eq_of_pair he ha hb hab hz with rfl | rfl
  · exact ⟨h ▸ hb, h ▸ hab.symm⟩
  · exact ⟨h' ▸ ha, h' ▸ hab⟩

namespace GridChart

variable {G : Diagram n} (c : GridChart G m)

include c in
/-- The chord of a row is on the page next to its event. -/
theorem exists_chord (r : Fin n) :
    ∃ u, m.mate u (c.col (G.O.symm r)) = c.col (G.X.symm r) ∧
      ((m.IsBirthAt (c.row r) ∧ u = c.row r + 1) ∨ (m.IsDeathAt (c.row r) ∧ u = c.row r)) := by
  have hmem : c.col (G.O.symm r) ∈ m.changedAt (c.row r) := by simp [c.changedAt_row]
  have hpair := c.changedAt_row r
  rcases (c.exists_row _).1 ⟨r, rfl⟩ with h | h
  · refine ⟨c.row r + 1, ?_, .inl ⟨h, rfl⟩⟩
    have : m.mate (c.row r + 1) (c.col (G.O.symm r)) ∈ m.changedAt (c.row r) :=
      (apply_mem_changed (m.involutive _) (m.involutive _) hmem).2
    rw [hpair, mem_insert, mem_singleton] at this
    exact this.resolve_left (IsBirth.changed_eq h (m.involutive _) (m.involutive _) hmem).2
  · refine ⟨c.row r, ?_, .inr ⟨h, rfl⟩⟩
    have : m.mate (c.row r) (c.col (G.O.symm r)) ∈ m.changedAt (c.row r) :=
      (apply_mem_changed (m.involutive _) (m.involutive _) hmem).1
    rw [hpair, mem_insert, mem_singleton] at this
    exact this.resolve_left (IsDeath.changed_eq h (m.involutive _) (m.involutive _) hmem).2

/-- **Rows are put in the order of given keys** by at most `n ^ 2` commutations when the chords of
each pair that changes its order are present on one page. -/
theorem exists_gather {key : Fin n → ℕ} (hkey : Injective key)
    (h : ∀ r s, r < s → key s < key r → m.changedAt (c.row r) ≠ m.changedAt (c.row s) ∧
      ∃ u, IsPresent m (c.row r) u ∧ IsPresent m (c.row s) u) :
    ∃ ρ : Equiv.Perm (Fin n), StrictMono (key ∘ ρ.symm) ∧
      GridMoves.CommutesWithin (n * n) G (GridMoves.relabelRows G ρ) := by
  have hmono : StrictMono (key ∘ Tuple.sort key) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey.comp (Equiv.injective _))
  refine ⟨(Tuple.sort key).symm, hmono, ?_⟩
  refine (GridMoves.commutesWithin_relabelRows G _ fun r s hrs hlt => ?_).mono ?_
  · have hk : key s < key r := by simpa using hmono hlt
    obtain ⟨hne, u, hr, hs⟩ := h r s hrs hk
    have mateCol : ∀ a : Fin n, IsPresent m (c.row a) u →
        m.mate u (c.col (G.O.symm a)) = c.col (G.X.symm a) := fun a ha => by
      obtain ⟨h₁, h₂⟩ := ha (c.col (G.O.symm a)) (by simp [c.changedAt_row])
      rw [c.changedAt_row, mem_insert, mem_singleton] at h₁
      exact h₁.resolve_left h₂
    refine c.onOneArc (mateCol r hr) (mateCol s hs) hrs.ne fun e => hne ?_
    have e₁ := congrArg (m.mate u) (congrArg c.col e)
    rw [mateCol s hs, ← mateCol r hr, m.involutive u] at e₁
    rw [c.changedAt_row, c.changedAt_row, e, e₁, pair_comm]
  · exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])

/-- **A few rows are gathered at a page.** Chosen rows whose chords are present from their events to
the page come to that page, in the order of their ranks, and the other rows keep their order. -/
theorem exists_gather_at (t : ZMod T) (ht : m.IsSaddleAt t) (S : Finset (Fin n)) (rank : Fin n → ℕ)
    (hlt : ∀ r ∈ S, rank r < 4) (hinj : Set.InjOn rank S)
    (hside : ∀ r ∈ S, ∀ r' ∈ S, (c.row r - c.start).val < (t - c.start).val →
      (t - c.start).val < (c.row r' - c.start).val → rank r < rank r')
    (hpage : ∀ r ∈ S, ∀ w, ((c.row r - c.start).val < (w - c.start).val ∧
        (w - c.start).val ≤ (t - c.start).val) ∨ ((t - c.start).val < (w - c.start).val ∧
        (w - c.start).val ≤ (c.row r - c.start).val) → IsPresent m (c.row r) w)
    (hdiff : ∀ r ∈ S, ∀ r', r' ≠ r → (r' ∈ S → rank r < rank r' → r' < r) →
      m.changedAt (c.row r) ≠ m.changedAt (c.row r')) :
    ∃ (key : Fin n → ℕ) (ρ : Equiv.Perm (Fin n)),
      (∀ r ∈ S, key r = 4 * (t - c.start).val + rank r) ∧
      (∀ r ∉ S, key r = 4 * (c.row r - c.start).val ∧
        (c.row r - c.start).val ≠ (t - c.start).val) ∧
      (∀ a b, ρ a < ρ b ↔ key a < key b) ∧
      GridMoves.CommutesWithin (n * n) G (GridMoves.relabelRows G ρ) := by
  classical
  set ot := (t - c.start).val with hot
  set o := fun r => (c.row r - c.start).val with ho
  have hone : ∀ r, o r ≠ ot := fun r h => by
    have e : c.row r = t := sub_left_inj.1 (ZMod.val_injective T h)
    rcases (c.exists_row t).1 ⟨r, e⟩ with g | g
    · exact not_isSaddleAt_of_isBirthAt g ht
    · exact not_isSaddleAt_of_isDeathAt g ht
  let key : Fin n → ℕ := fun r => if r ∈ S then 4 * ot + rank r else 4 * o r
  have hS : ∀ r ∈ S, key r = 4 * ot + rank r := fun r h => if_pos h
  have hO : ∀ r ∉ S, key r = 4 * o r := fun r h => if_neg h
  have hkey : Injective key := fun a b h => by
    have := hone a
    have := hone b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [key, ha, hb, ↓reduceIte] at h
    · exact hinj ha hb (by omega)
    · have := hlt a ha; omega
    · have := hlt b hb; omega
    · exact c.strictMono_row.injective (by change o a = o b; omega)
  obtain ⟨ρ, hρ, hcomm⟩ := c.exists_gather hkey fun r r' hrr hk => by
    have hor : o r < o r' := c.strictMono_row hrr
    have hlr : o r' < T := ZMod.val_lt _
    have := hone r
    have := hone r'
    -- the page of a row that stays
    have hstay : ∀ q, ∃ w, IsPresent m (c.row q) w ∧ ((w - c.start).val = o q ∨
        (w - c.start).val = o q + 1 ∨ o q + 1 = T) := fun q => by
      obtain ⟨w, hw, h⟩ := c.exists_chord q
      refine ⟨w, isPresent_of_mate ((c.exists_row _).1 ⟨q, rfl⟩) (by simp [c.changedAt_row])
        (by simp [c.changedAt_row]) (c.col_ne q) hw, ?_⟩
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · by_cases g : o q + 1 < T
        · exact .inr (.inl (val_add_one_sub g))
        · have : o q < T := ZMod.val_lt _
          exact .inr (.inr (by omega))
      · exact .inl rfl
    have hne₁ : r' ≠ r := hrr.ne'
    have : ot < T := ZMod.val_lt _
    have hpage' : ∀ q ∈ S, ∀ w, (o q < (w - c.start).val ∧ (w - c.start).val ≤ ot) ∨
        (ot < (w - c.start).val ∧ (w - c.start).val ≤ o q) → IsPresent m (c.row q) w := hpage
    by_cases hr : r ∈ S <;> by_cases hr' : r' ∈ S
    · rw [hS r hr, hS r' hr'] at hk
      refine ⟨(hdiff r' hr' r hrr.ne fun _ _ => hrr).symm, ?_⟩
      have h₁t : ot + 1 < T → (t + 1 - c.start).val = ot + 1 := val_add_one_sub
      rcases lt_or_gt_of_ne (hone r) with g | g
      · have : o r' < ot := by
          by_contra e
          have := hside r hr r' hr' g (lt_of_le_of_ne (not_lt.1 e) (hone r').symm)
          omega
        exact ⟨t, hpage' r hr t (.inl ⟨g, le_rfl⟩), hpage' r' hr' t (.inl ⟨this, le_rfl⟩)⟩
      · have := h₁t (by omega)
        exact ⟨t + 1, hpage' r hr _ (.inr ⟨by omega, by omega⟩),
          hpage' r' hr' _ (.inr ⟨by omega, by omega⟩)⟩
    · rw [hS r hr, hO r' hr'] at hk
      have := hlt r hr
      obtain ⟨w, hw, hwv⟩ := hstay r'
      exact ⟨hdiff r hr r' hne₁ fun h => absurd h hr', w, hpage' r hr w (by omega), hw⟩
    · rw [hO r hr, hS r' hr'] at hk
      have := hlt r' hr'
      obtain ⟨w, hw, hwv⟩ := hstay r
      exact ⟨(hdiff r' hr' r hrr.ne fun h => absurd h hr).symm, w, hw, hpage' r' hr' w (by omega)⟩
    · rw [hO r hr, hO r' hr'] at hk
      omega
  exact ⟨key, ρ, hS, fun r h => ⟨hO r h, hone r⟩,
    fun a b => by rw [← hρ.lt_iff_lt]; simp, hcomm⟩

end GridChart

end LowDimensionalTopology.Movie
