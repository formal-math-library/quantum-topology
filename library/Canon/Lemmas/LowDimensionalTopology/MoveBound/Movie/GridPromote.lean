/-
The grid moves of a promotion.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridOf
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.ColumnTransfer
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MovesWithin

/-!
# The grid moves of a promotion

Let a vertex `p` of the link of a movie have one saddle, at the page `t`.  In a grid of the movie
the rows of the birth and of the death of `p` come together at the saddle by commutations, then a
destabilisation and a stabilisation move the column of `p` to the place of an interior point `y`.
The result is a grid of the movie in which `y` is promoted: a death of the second partner with `y`
and a birth of the first partner with `y` at the place of the saddle.

## Main results

* `LowDimensionalTopology.Movie.GridChart.exists_promote_rows`
* `LowDimensionalTopology.Movie.IsGridOf.exists_promote`

This file contains auxiliary lemmas only.
-/

open Finset Function Grid Grid.Diagram

namespace LowDimensionalTopology.Movie

variable {M T M' T' N : ℕ} {m : Movie M T}

/-- A point that is not changed at some successive pages keeps its partner. -/
theorem mate_add_eq_of_forall {p : Fin M} {s : ZMod T} :
    ∀ k : ℕ, (∀ j < k, p ∉ m.changedAt (s + j)) → m.mate (s + k) p = m.mate s p
  | 0, _ => by simp
  | k + 1, h => by
    have := h k k.lt_succ_self
    rw [changedAt, mem_changed, not_not, add_assoc] at this
    rw [Nat.cast_succ, ← this, mate_add_eq_of_forall k fun j hj => h j (hj.trans k.lt_succ_self)]

variable [NeZero T]

/-- A point keeps its partner between pages without a change at it, counted from a first page. -/
theorem mate_eq_of_forall {p : Fin M} (a u w : ZMod T) (huw : (u - a).val ≤ (w - a).val)
    (h : ∀ x : ZMod T, (u - a).val ≤ (x - a).val → (x - a).val < (w - a).val →
      p ∉ m.changedAt x) :
    m.mate w p = m.mate u p := by
  have hk : w = u + (((w - a).val - (u - a).val : ℕ) : ZMod T) := by
    simp [Nat.cast_sub huw]
  have hT := ZMod.val_lt (w - a)
  rw [hk]
  refine mate_add_eq_of_forall _ fun j hj => ?_
  have hx : (u + (j : ZMod T) - a).val = (u - a).val + j := by
    rw [add_sub_right_comm, ← ZMod.natCast_zmod_val (u - a), ← Nat.cast_add, ZMod.val_natCast,
      ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (by omega)]
  exact h _ (by omega) (by omega)

/-- The page one later, counted from a page. -/
theorem val_add_one_sub {a x : ZMod T} (h : (x - a).val + 1 < T) :
    (x + 1 - a).val = (x - a).val + 1 := by
  rw [show x + 1 - a = x - a + ((1 : ℕ) : ZMod T) by push_cast; ring,
    ← ZMod.natCast_zmod_val (x - a), ← Nat.cast_add, ZMod.val_natCast, ZMod.natCast_zmod_val,
    Nat.mod_eq_of_lt h]

/-- The life of a vertex with one saddle: a birth, the saddle, a death. -/
theorem exists_life {p : Fin M} {t : ZMod T} (hp : p ∈ m.linkPts) (hs : m.saddleSteps p = {t}) :
    ∃ tb td, (m.mate tb p = p ∧ m.mate (tb + 1) p ≠ p) ∧ (0 < (t - tb).val) ∧
      (t - tb).val < (td - tb).val ∧ p ∈ m.changedAt td ∧
      ∀ x, p ∈ m.changedAt x → x = tb ∨ x = t ∨ x = td := by
  obtain ⟨tb, ⟨hb₀, hb₁⟩, huniq⟩ := existsUnique_start hp
  have ht : m.IsSaddleAt t ∧ p ∈ m.changedAt t := mem_saddleSteps.1 (by simp [hs])
  have hne := ht.1.2 p ht.2
  obtain ⟨td, hd₀, hd₁⟩ : ∃ td, m.mate td p ≠ p ∧ m.mate (td + 1) p = p := by
    by_contra h
    push Not at h
    exact forall_of_succ (P := fun u => m.mate u p ≠ p) h hb₁ tb hb₀
  have hall : ∀ x, p ∈ m.changedAt x → x = tb ∨ x = t ∨ x = td := fun x hx => by
    rcases event_of_mem_changedAt hx with ⟨-, h⟩ | ⟨-, h₀, h₁⟩ | ⟨h, -⟩
    · exact .inl (huniq x h)
    · exact .inr (.inr (m.stop_unique p x td h₀ h₁ hd₀ hd₁))
    · have : x ∈ m.saddleSteps p := mem_saddleSteps.2 ⟨h, hx⟩
      rw [hs, mem_singleton] at this
      exact .inr (.inl this)
  refine ⟨tb, td, ⟨hb₀, hb₁⟩, Nat.pos_of_ne_zero fun h => ?_, ?_,
    mem_changed.2 fun e => hd₀ (e.trans hd₁), hall⟩
  · obtain rfl : t = tb := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
    exact hne.1 hb₀
  · by_contra hle
    rw [not_lt] at hle
    have hT := ZMod.val_lt (t - tb)
    have htd : (td - tb).val ≠ (t - tb).val := fun e => hne.2 (by
      rwa [sub_left_inj.1 (ZMod.val_injective T e)] at hd₁)
    have hv := val_add_one_sub (a := tb) (x := td) (by omega)
    refine hne.1 ((mate_eq_of_forall tb (td + 1) t (by omega) fun x h₁ h₂ hx => ?_).trans hd₁)
    rcases hall x hx with rfl | rfl | rfl
    · rw [sub_self, ZMod.val_zero] at h₁; omega
    · omega
    · omega

namespace GridChart

variable {G : Diagram (N + 1)} (c : GridChart G m)

/-- **The rows of a vertex with one saddle come together at the saddle** by commutations. -/
theorem exists_promote_rows {p : Fin M} {t : ZMod T} (hp : p ∈ m.linkPts)
    (hs : m.saddleSteps p = {t}) (hstart : m.mate c.start p = p ∧ m.mate (c.start + 1) p ≠ p) :
    ∃ (ρ : Equiv.Perm (Fin (N + 1))) (r₀ r₁ jd jb : Fin (N + 1)),
      GridMoves.CommutesWithin (N - 1) G (GridMoves.relabelRows G ρ) ∧
      ρ r₀ = jd ∧ ρ r₁ = jb ∧ (jb : ℕ) = jd + 1 ∧ c.row r₀ = c.start ∧
      p ∈ m.changedAt (c.row r₁) ∧
      m.mate t p ∈ m.changedAt (c.row r₀) ∧ m.mate (t + 1) p ∈ m.changedAt (c.row r₁) ∧
      (∀ r, r ≠ r₀ → r ≠ r₁ → p ∉ m.changedAt (c.row r) ∧
        (ρ r < jd ↔ (c.row r - c.start).val < (t - c.start).val) ∧
        ∀ r', r' ≠ r₀ → r' ≠ r₁ → r < r' → ρ r < ρ r') := by
  obtain ⟨tb, td, hb, hot, hod, hpd, hall⟩ := exists_life hp hs
  obtain rfl : c.start = tb := (existsUnique_start hp).unique hstart hb
  set o : Fin (N + 1) → ℕ := fun r => (c.row r - c.start).val with ho
  set ot := (t - c.start).val with hot'
  set od := (td - c.start).val with hod'
  have hpb : p ∈ m.changedAt c.start := mem_changed.2 fun e => hb.2 (e ▸ hb.1)
  have hT := ZMod.val_lt (td - c.start)
  -- the rows of the birth and of the death
  have hrow : ∀ x, p ∈ m.changedAt x → x ≠ t → ∃ r, c.row r = x := fun x hx hxt => by
    rw [c.exists_row]
    rcases event_of_mem_changedAt hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · have : x ∈ m.saddleSteps p := mem_saddleSteps.2 ⟨h, hx⟩
      rw [hs, mem_singleton] at this
      exact absurd this hxt
  obtain ⟨r₀, hr₀⟩ := hrow _ hpb fun e => by simp [← e, hot'] at hot
  obtain ⟨r₁, hr₁⟩ := hrow td hpd fun e => by simp [e, hot', hod'] at hod
  have ho₀ : o r₀ = 0 := by simp [ho, hr₀]
  have ho₁ : o r₁ = od := by simp [ho, hr₁, hod']
  have hr₀0 : r₀ = 0 := le_antisymm (c.strictMono_row.le_iff_le.1 (by
    change o r₀ ≤ o 0; omega)) (Fin.zero_le _)
  set k := (univ.filter fun r => o r < ot).card with hk
  have hiff : ∀ r : Fin (N + 1), (r : ℕ) < k ↔ o r < ot :=
    lt_card_filter_iff fun a b hab hb => lt_of_le_of_lt (c.strictMono_row.monotone hab) hb
  have hk₁ : 1 ≤ k := by have := (hiff r₀).2 (by omega); omega
  have hke : k ≤ r₁ := not_lt.1 fun h => by have := (hiff r₁).1 h; omega
  have he := r₁.isLt
  have hsaddle : ∀ r, c.row r ≠ t := fun r h => by
    have ht : m.IsSaddleAt t := (mem_saddleSteps.1 (hs ▸ mem_singleton_self t)).1
    rcases (c.exists_row t).1 ⟨r, h⟩ with h' | h'
    · exact not_isSaddleAt_of_isBirthAt h' ht
    · exact not_isSaddleAt_of_isDeathAt h' ht
  have hnot : ∀ r, r ≠ r₀ → r ≠ r₁ → p ∉ m.changedAt (c.row r) := fun r h₀ h₁ h => by
    rcases hall _ h with e | e | e
    · exact h₀ (c.row_injective (e.trans hr₀.symm))
    · exact hsaddle r e
    · exact h₁ (c.row_injective (e.trans hr₁.symm))
  -- the chords of `p` on the two intervals
  have hseg₀ : ∀ u : ZMod T, 1 ≤ (u - c.start).val → (u - c.start).val ≤ ot →
      m.mate u p = m.mate t p := fun u h₁ h₂ =>
    (mate_eq_of_forall c.start u t h₂ fun x hx hx' hmem => by
      rcases hall x hmem with rfl | rfl | rfl
      · rw [sub_self, ZMod.val_zero] at hx; omega
      · omega
      · omega).symm
  have h₁t : (t + 1 - c.start).val = ot + 1 := val_add_one_sub (by omega)
  have hseg₁ : ∀ u : ZMod T, ot < (u - c.start).val → (u - c.start).val ≤ od →
      m.mate u p = m.mate (t + 1) p := fun u h₁ h₂ =>
    mate_eq_of_forall c.start (t + 1) u (by omega) fun x hx hx' hmem => by
      rcases hall x hmem with rfl | rfl | rfl
      · rw [sub_self, ZMod.val_zero] at hx; omega
      · omega
      · omega
  have hpartner₀ : m.mate t p ∈ m.changedAt (c.row r₀) := by
    rw [hr₀, ← hseg₀ (c.start + 1) (by rw [val_add_one_sub] <;> simp; omega)
      (by rw [val_add_one_sub] <;> simp <;> omega)]
    exact (apply_mem_changed (m.involutive _) (m.involutive _) hpb).2
  have hpartner₁ : m.mate (t + 1) p ∈ m.changedAt (c.row r₁) := by
    rw [hr₁, ← hseg₁ td (by omega) le_rfl]
    exact (apply_mem_changed (m.involutive _) (m.involutive _) hpd).1
  -- a row passed does not interleave with the row of `p`
  have hcomm : ∀ (r R : Fin (N + 1)) (u : ZMod T) (q : Fin M), r ≠ r₀ → r ≠ r₁ →
      (R = r₀ ∨ R = r₁) → p ∈ m.changedAt (c.row R) → q ∈ m.changedAt (c.row R) → q ≠ p →
      m.mate u p = q → m.mate u (c.col (G.O.symm r)) = c.col (G.X.symm r) →
      OnOneArc (G.O.symm R) (G.X.symm R) (G.O.symm r) (G.X.symm r) ∧
        OnOneArc (G.O.symm r) (G.X.symm r) (G.O.symm R) (G.X.symm R) := by
    intro r R u q h₀ h₁ hR hpR hqR hqp hu hr
    have hchanged := c.changedAt_row R
    rw [hchanged, mem_insert, mem_singleton] at hpR hqR
    have hX : m.mate u (c.col (G.O.symm R)) = c.col (G.X.symm R) := by
      rcases hpR with e | e <;> rcases hqR with e' | e'
      · exact absurd (e'.trans e.symm) hqp
      · rw [← e, hu, e']
      · rw [← e', ← hu, m.involutive u p, e]
      · exact absurd (e'.trans e.symm) hqp
    have hp' := hnot r h₀ h₁
    rw [c.changedAt_row, mem_insert, mem_singleton, not_or] at hp'
    have hrR : R ≠ r := by rcases hR with rfl | rfl <;> exact Ne.symm ‹_›
    have hcross : ∀ a, (a = c.col (G.O.symm r) ∨ a = c.col (G.X.symm r)) → a ≠ q := by
      rintro a (rfl | rfl) e
      · exact hp'.2 (by rw [← hr, e, ← hu, m.involutive u p])
      · exact hp'.1 (by
          rw [← m.involutive u (c.col (G.O.symm r)), hr, e, ← hu, m.involutive u p])
    have hne₁ : G.O.symm r ≠ G.X.symm R := fun e => by
      rcases hqR with e' | e'
      · rcases hpR with h | h
        · exact hqp (e'.trans h.symm)
        · exact hp'.1 (h.trans (congrArg c.col e.symm))
      · exact hcross _ (.inl rfl) ((congrArg c.col e).trans e'.symm)
    have hne₂ : G.O.symm R ≠ G.X.symm r := fun e => by
      rcases hqR with e' | e'
      · exact hcross _ (.inr rfl) ((congrArg c.col e.symm).trans e'.symm)
      · rcases hpR with h | h
        · exact hp'.2 (h.trans (congrArg c.col e))
        · exact hqp (e'.trans h.symm)
    exact ⟨c.onOneArc hX hr hrR hne₁, c.onOneArc hr hX hrR.symm hne₂⟩
  -- the chord of a row on a page next to it
  have hchord : ∀ r, ∃ u : ZMod T, m.mate u (c.col (G.O.symm r)) = c.col (G.X.symm r) ∧
      (u = c.row r ∨ u = c.row r + 1) := fun r => by
    have hmem : c.col (G.O.symm r) ∈ m.changedAt (c.row r) := by simp [c.changedAt_row]
    have hne := (c.col_ne r).symm
    have hpair := c.changedAt_row r
    rcases (c.exists_row _).1 ⟨r, rfl⟩ with h | h
    · refine ⟨c.row r + 1, ?_, .inr rfl⟩
      have : m.mate (c.row r + 1) (c.col (G.O.symm r)) ∈ m.changedAt (c.row r) :=
        (apply_mem_changed (m.involutive _) (m.involutive _) hmem).2
      rw [hpair, mem_insert, mem_singleton] at this
      exact this.resolve_left (IsBirth.changed_eq h (m.involutive _) (m.involutive _) hmem).2
    · refine ⟨c.row r, ?_, .inl rfl⟩
      have : m.mate (c.row r) (c.col (G.O.symm r)) ∈ m.changedAt (c.row r) :=
        (apply_mem_changed (m.involutive _) (m.involutive _) hmem).1
      rw [hpair, mem_insert, mem_singleton] at this
      exact this.resolve_left (IsDeath.changed_eq h (m.involutive _) (m.involutive _) hmem).2
  -- the new places
  let f : Fin (N + 1) → Fin (N + 1) := fun i =>
    if (i : ℕ) = 0 then ⟨k - 1, by omega⟩ else if _ : (i : ℕ) < k then ⟨i - 1, by omega⟩
    else if i = r₁ then ⟨k, by omega⟩ else if _ : (i : ℕ) < r₁ then ⟨i + 1, by omega⟩ else i
  have hfval : ∀ i, (f i : ℕ) = if (i : ℕ) = 0 then k - 1 else if (i : ℕ) < k then i - 1
      else if (i : ℕ) = r₁ then k else if (i : ℕ) < r₁ then i + 1 else i := fun i => by
    simp only [f, Fin.ext_iff]
    split_ifs <;> rfl
  have hf : Injective f := fun a b h => by
    have h' := congrArg Fin.val h
    rw [hfval, hfval] at h'
    refine Fin.ext ?_
    split_ifs at h' <;> omega
  let ρ : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hρ : ∀ i, (ρ i : ℕ) = if (i : ℕ) = 0 then k - 1 else if (i : ℕ) < k then i - 1
      else if (i : ℕ) = r₁ then k else if (i : ℕ) < r₁ then i + 1 else i := hfval
  refine ⟨ρ, r₀, r₁, ⟨k - 1, by omega⟩, ⟨k, by omega⟩, ?_, Fin.ext ?_, Fin.ext ?_,
    by simp only; omega, hr₀, hr₁ ▸ hpd, hpartner₀, hpartner₁,
    fun r h₀ h₁ => ⟨hnot r h₀ h₁, ?_, fun r' h₀' h₁' hlt => ?_⟩⟩
  · refine (GridMoves.commutesWithin_relabelRows G ρ fun r s hrs hlt => ?_).mono ?_
    · rw [Fin.lt_def, hρ, hρ] at hlt
      rw [Fin.lt_def] at hrs
      have hcases : (r = r₀ ∧ (s : ℕ) < k) ∨ (s = r₁ ∧ k ≤ r ∧ (r : ℕ) < r₁) := by
        simp only [Fin.ext_iff, hr₀0, Fin.val_zero]
        split_ifs at hlt <;> omega
      rcases hcases with ⟨rfl, hsk⟩ | ⟨rfl, hkr, hre⟩
      · have hs₀ : s ≠ r := fun e => by simp [e] at hrs
        have hs₁ : s ≠ r₁ := fun e => by simp [e] at hsk; omega
        have hos : 1 ≤ o s := by
          have := c.strictMono_row (show r < s from hrs)
          change o r < o s at this
          omega
        have hos' := (hiff s).1 hsk
        have hv := val_add_one_sub (a := c.start) (x := c.row s) (by
          change o s + 1 < T; omega)
        obtain ⟨u, hu, hu'⟩ := hchord s
        refine (hcomm s r u _ hs₀ hs₁ (.inl rfl) (hr₀ ▸ hpb) hpartner₀
          ((mem_saddleSteps.1 (hs ▸ mem_singleton_self t)).1.2 p
            (mem_saddleSteps.1 (hs ▸ mem_singleton_self t)).2).1 (hseg₀ u ?_ ?_) hu).1 <;>
        rcases hu' with rfl | rfl <;> simp only [ho] at hos hos' <;> omega
      · have hs₀ : r ≠ r₀ := fun e => by simp [e, hr₀0] at hkr; omega
        have hs₁ : r ≠ s := fun e => by simp [e] at hre
        have hor : ot < o r := by
          refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun e => ?_
          · have := (hiff r).2 h; omega
          · exact hsaddle r (sub_left_inj.1 (ZMod.val_injective T e.symm))
        have hor' : o r < od := ho₁ ▸ c.strictMono_row (show r < s from hre)
        have hv := val_add_one_sub (a := c.start) (x := c.row r) (by
          change o r + 1 < T; omega)
        obtain ⟨u, hu, hu'⟩ := hchord r
        refine (hcomm r s u _ hs₀ hs₁ (.inr rfl) (hr₁ ▸ hpd) hpartner₁
          ((mem_saddleSteps.1 (hs ▸ mem_singleton_self t)).1.2 p
            (mem_saddleSteps.1 (hs ▸ mem_singleton_self t)).2).2 (hseg₁ u ?_ ?_) hu).2 <;>
        rcases hu' with rfl | rfl <;> simp only [ho] at hor hor' <;> omega
    · calc (GridMoves.reversals ρ).card
          ≤ ((univ.filter fun s : Fin (N + 1) => 1 ≤ (s : ℕ) ∧ (s : ℕ) < k).map
              ⟨fun s => (r₀, s), fun _ _ h => congrArg Prod.snd h⟩ ∪
            (univ.filter fun r : Fin (N + 1) => k ≤ (r : ℕ) ∧ (r : ℕ) < r₁).map
              ⟨fun r => (r, r₁), fun _ _ h => congrArg Prod.fst h⟩).card :=
            card_le_card fun x hx => by
            obtain ⟨r, s⟩ := x
            simp only [GridMoves.reversals, mem_filter, mem_univ, true_and, Fin.lt_def,
              hρ] at hx
            simp only [mem_union, mem_map, mem_filter, mem_univ, true_and,
              Embedding.coeFn_mk, Prod.mk.injEq, Fin.ext_iff, hr₀0, Fin.val_zero]
            obtain ⟨hrs, hlt⟩ := hx
            by_cases h : (r : ℕ) = 0
            · refine .inl ⟨s, by split_ifs at hlt <;> omega, ?_⟩
              simp [h]
            · refine .inr ⟨r, by split_ifs at hlt <;> omega, ?_⟩
              refine Prod.ext rfl (Fin.ext ?_)
              change (r₁ : ℕ) = s
              split_ifs at hlt <;> omega
        _ ≤ (univ.filter fun s : Fin (N + 1) => 1 ≤ (s : ℕ) ∧ (s : ℕ) < r₁).card := by
            refine (card_union_le _ _).trans ?_
            rw [card_map, card_map, ← card_union_of_disjoint
              (disjoint_filter.2 fun a _ ha hb => by omega)]
            exact card_le_card fun a ha => by
              simp only [mem_union, mem_filter, mem_univ, true_and] at ha ⊢
              omega
        _ ≤ (Finset.Ico 1 N).card := card_le_card_of_injOn Fin.val (fun a ha => by
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
              simp only [coe_Ico, Set.mem_Ico]
              omega) Fin.val_injective.injOn
        _ = N - 1 := Nat.card_Ico 1 N
  · rw [hρ, hr₀0, if_pos (by simp)]
  · rw [hρ]
    split_ifs <;> simp only <;> omega
  · rw [Fin.lt_def, hρ, ← hiff]
    have a₀ : (r : ℕ) ≠ 0 := fun e => h₀ (Fin.ext (by simp [hr₀0, e]))
    have a₁ : (r : ℕ) ≠ r₁ := fun e => h₁ (Fin.ext e)
    dsimp only
    split_ifs <;> omega
  · rw [Fin.lt_def, hρ, hρ]
    have a₀ : (r : ℕ) ≠ 0 := fun e => h₀ (Fin.ext (by simp [hr₀0, e]))
    have a₁ : (r : ℕ) ≠ r₁ := fun e => h₁ (Fin.ext e)
    have b₀ : (r' : ℕ) ≠ 0 := fun e => h₀' (Fin.ext (by simp [hr₀0, e]))
    have b₁ : (r' : ℕ) ≠ r₁ := fun e => h₁' (Fin.ext e)
    rw [Fin.lt_def] at hlt
    split_ifs <;> omega

/-- A value not taken by an increasing family replaces one of its members at its own place. -/
theorem exists_strictMono_insertNth {col : Fin (N + 1) → Fin M} (hcol : StrictMono col)
    (i : Fin (N + 1)) {y : Fin M} (hy : ∀ r, col r ≠ y) :
    ∃ q : Fin (N + 1),
      StrictMono (Fin.insertNth (α := fun _ => Fin M) q y (col ∘ i.succAbove)) := by
  set f := col ∘ i.succAbove with hf
  have hmono : StrictMono f := hcol.comp (Fin.strictMono_succAbove i)
  set P := fun a => f a < y
  have hcard : (univ.filter P).card < N + 1 :=
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))
  refine ⟨⟨_, hcard⟩, fun a b hab => ?_⟩
  have key := lt_card_filter_iff (P := P) fun a b hab hb => lt_of_le_of_lt (hmono.monotone hab) hb
  rcases Fin.eq_self_or_eq_succAbove ⟨_, hcard⟩ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove ⟨_, hcard⟩ b with rfl | ⟨b, rfl⟩
  · exact absurd hab (lt_irrefl _)
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.lt_succAbove_iff_le_castSucc, Fin.le_def, Fin.val_castSucc] at hab
    have := (key b).not.1 (not_lt.2 hab)
    exact lt_of_le_of_ne (not_lt.1 this) fun e => hy _ e.symm
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def, Fin.val_castSucc] at hab
    exact (key a).1 hab
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hmono (Fin.succAbove_lt_succAbove_iff.1 hab)

end GridChart

/-- The place of an old page when a page is inserted after `t` and put first. -/
def promotedStep (t x : ZMod T) : ZMod (T + 1) := (((x - (t + 1)).val + 1 : ℕ) : ZMod (T + 1))

/-- Seen from the place of a page before `t`, the inserted page moves the later ones up by one. -/
theorem val_promotedStep_sub {a t : ZMod T} (h : (t - a).val + 1 < T) (x : ZMod T) :
    (promotedStep t x - promotedStep t a).val =
      if (x - a).val ≤ (t - a).val then (x - a).val else (x - a).val + 1 := by
  have hT : ∀ y : ZMod T, (promotedStep t y).val =
      if (t - a).val + 1 ≤ (y - a).val then (y - a).val - (t - a).val
      else (y - a).val + T - (t - a).val := fun y => by
    have hy := ZMod.val_lt (y - a)
    have hlt := ZMod.val_lt (y - (t + 1))
    rw [promotedStep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      show y - (t + 1) = y - a - (t + 1 - a) by ring, val_sub_eq_ite, val_add_one_sub h]
    split_ifs <;> omega
  have hx := ZMod.val_lt (x - a)
  rw [val_sub_eq_ite, hT, hT, sub_self, ZMod.val_zero]
  split_ifs <;> omega

variable {G : Diagram (N + 1)}

/-- **The grid of a promotion.** Let `p` be a vertex of the link with one saddle, at `t`, let `y` be
another point that is not a vertex, and let `m'` be the movie without `p`, with a page inserted
after `t` on which the changed points are inactive and `y` a vertex of the link.  A grid of `m`
gives a grid of `m'` by a cyclic permutation, at most `N - 1` commutations, a destabilisation and a
stabilisation. -/
theorem IsGridOf.exists_promote (hG : IsGridOf G m) {p y : Fin M} {t : ZMod T}
    (hp : p ∈ m.linkPts) (hs : m.saddleSteps p = {t}) (hy : y ∉ m.linkPts)
    {m' : Movie M' (T + 1)} {e : Fin M' → Fin M} (he : StrictMono e)
    (hL : ∀ r, e r ∈ m.linkPts ∧ e r ≠ p ∨ e r = y ↔ r ∈ m'.linkPts)
    (hsurj : ∀ r, r ≠ p → ∃ r', e r' = r)
    (hev : ∀ x, m'.IsBirthAt x ∨ m'.IsDeathAt x ↔ x = 0 ∨ x = (T : ℕ) ∨
      ∃ z, (m.IsBirthAt z ∨ m.IsDeathAt z) ∧ p ∉ m.changedAt z ∧ promotedStep t z = x)
    (hkeep : ∀ z, (m.IsBirthAt z ∨ m.IsDeathAt z) → p ∉ m.changedAt z →
      ∀ r, e r ∈ m.changedAt z → r ∈ m'.changedAt (promotedStep t z))
    (hbirth : ∀ r, e r = m.mate t p ∨ e r = y → r ∈ m'.changedAt 0)
    (hdeath : ∀ r, e r = m.mate (t + 1) p ∨ e r = y → r ∈ m'.changedAt (T : ℕ)) :
    ∃ G' : Diagram (N + 1), IsGridOf G' m' ∧
      GridMoves.MovesWithin (N + 1) (N - 1) 1 2 G G' := by
  obtain ⟨c₀⟩ := hG
  obtain ⟨tb, td, hb, hot, hod, hpd, hall⟩ := exists_life hp hs
  obtain ⟨G₁, hcyc, c, hc, -⟩ := c₀.exists_rotate tb
  obtain ⟨ρ, r₀, r₁, jd, jb, hcomm, hρ₀, hρ₁, hj, hr₀, hr₁, hu₁, hu₂, hrest⟩ :=
    c.exists_promote_rows hp hs (hc ▸ hb)
  set G₂ := GridMoves.relabelRows G₁ ρ with hG₂
  obtain ⟨i, hi⟩ := (c.exists_col p).2 hp
  have hpb : p ∈ m.changedAt (c.row r₀) := by
    rw [hr₀, hc]
    exact mem_changed.2 fun h => hb.2 (h ▸ hb.1)
  have hr : r₀ ≠ r₁ := fun h => by
    have := congrArg Fin.val (congrArg ρ h)
    rw [hρ₀, hρ₁] at this
    omega
  have hrows : ∀ r, p ∈ m.changedAt (c.row r) → r = r₀ ∨ r = r₁ := fun r h => by
    by_contra hne
    push Not at hne
    exact (hrest r hne.1 hne.2).1 h
  have hOX : (G₁.O i = r₀ ∧ G₁.X i = r₁) ∨ (G₁.O i = r₁ ∧ G₁.X i = r₀) := by
    rcases hrows _ (hi ▸ c.col_mem_O i) with h | h <;>
      rcases hrows _ (hi ▸ c.col_mem_X i) with h' | h'
    · exact absurd (h.trans h'.symm) (G₁.O_ne_X i)
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) (G₁.O_ne_X i)
  have hρswap : Equiv.swap (G₂.O i) (G₂.X i) = Equiv.swap jd jb := by
    rcases hOX with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [hG₂, GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply, h, h', hρ₀,
        hρ₁, Equiv.swap_comm jb jd]
  have ht : m.IsSaddleAt t ∧ p ∈ m.changedAt t := mem_saddleSteps.1 (by simp [hs])
  have hu : m.mate t p ≠ m.mate (t + 1) p := mem_changed.1 ht.2
  have hne : G₂.O.symm (G₂.X i) ≠ G₂.X.symm (G₂.O i) := by
    simp only [hG₂, GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply,
      ← Equiv.Perm.inv_def, mul_inv_rev]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    intro h
    have k₀ := ht.1.2 p ht.2
    rw [c.changedAt_row, mem_insert, mem_singleton] at hu₁ hu₂
    rcases hOX with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;> rw [ha, hb'] at h
    · have h₀ : c.col (G₁.O.symm r₀) = p := by rw [← hi, ← ha, Equiv.symm_apply_apply]
      have h₁ : c.col (G₁.X.symm r₁) = p := by rw [← hi, ← hb', Equiv.symm_apply_apply]
      rw [h₀] at hu₁; rw [h₁] at hu₂
      exact hu (by rw [hu₁.resolve_left k₀.1, hu₂.resolve_right k₀.2, h])
    · have h₀ : c.col (G₁.X.symm r₀) = p := by rw [← hi, ← hb', Equiv.symm_apply_apply]
      have h₁ : c.col (G₁.O.symm r₁) = p := by rw [← hi, ← ha, Equiv.symm_apply_apply]
      rw [h₀] at hu₁; rw [h₁] at hu₂
      exact hu (by rw [hu₁.resolve_right k₀.1, hu₂.resolve_left k₀.2, h])
  obtain ⟨q, hq⟩ := GridChart.exists_strictMono_insertNth c.strictMono_col i (y := y)
    fun r h => hy (h ▸ (c.exists_col _).1 ⟨r, rfl⟩)
  have hadj : (G₂.X i : ℕ) = G₂.O i + 1 ∨ (G₂.O i : ℕ) = G₂.X i + 1 := by
    rcases hOX with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [hG₂, GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply, h, h', hρ₀,
        hρ₁] <;> omega
  obtain ⟨G₀, hstab, hstab'⟩ := GridMoves.exists_isStabilization_transfer G₂ i q hadj hne
  refine ⟨_, ?_, .cyclicPermutation hcyc (((GridMoves.MovesWithin.of_commutesWithin le_rfl
    hcomm).trans (.destabilisation hstab le_rfl
      (.stabilisation hstab' (.refl 0 0 0 le_rfl _)))).mono le_rfl le_rfl le_rfl)⟩
  -- the vertices of the new columns
  have hnew : ∀ a, ∃ r',
      e r' = Fin.insertNth (α := fun _ => Fin M) q y (c.col ∘ i.succAbove) a := by
    refine fun a => hsurj _ ?_
    rcases Fin.eq_self_or_eq_succAbove q a with rfl | ⟨a, rfl⟩
    · rw [Fin.insertNth_apply_same]
      exact fun h => hy (h ▸ hp)
    · rw [Fin.insertNth_apply_succAbove]
      exact fun h => Fin.succAbove_ne i a (c.strictMono_col.injective (h.trans hi.symm))
  choose col hcol using hnew
  let row : Fin (N + 1) → ZMod (T + 1) := fun r =>
    if r = jd then (T : ℕ) else if r = jb then 0 else promotedStep t (c.row (ρ.symm r))
  have hrow₀ : row jd = (T : ℕ) := if_pos rfl
  have hrow₁ : row jb = 0 := by
    simp only [row, if_neg (show jb ≠ jd from fun h => by simp [h] at hj), ↓reduceIte]
  have hrowρ : ∀ r, r ≠ r₀ → r ≠ r₁ → row (ρ r) = promotedStep t (c.row r) := fun r h₀ h₁ => by
    simp only [row, Equiv.symm_apply_apply, if_neg (hρ₀ ▸ ρ.injective.ne h₀),
      if_neg (hρ₁ ▸ ρ.injective.ne h₁)]
  have hot' : (t - c.start).val + 1 < T := by
    rw [hc]
    have := ZMod.val_lt (td - tb)
    omega
  -- the places of the two new events
  have hoff : ∀ a, (row a - promotedStep t c.start).val =
      if a = jd then (t - c.start).val else if a = jb then (t - c.start).val + 1
      else if (c.row (ρ.symm a) - c.start).val ≤ (t - c.start).val then
        (c.row (ρ.symm a) - c.start).val else (c.row (ρ.symm a) - c.start).val + 1 := fun a => by
    have hbT : (promotedStep t c.start).val = T - (t - c.start).val := by
      rw [promotedStep, show c.start - (t + 1) = c.start - c.start - (t + 1 - c.start) by ring,
        ZMod.val_natCast, val_sub_eq_ite, val_add_one_sub hot', sub_self, ZMod.val_zero,
        if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [row]
    split_ifs
    · rw [val_sub_eq_ite, hbT, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
      omega
    · rw [val_sub_eq_ite, hbT, ZMod.val_zero, if_neg (by omega)]
      omega
    · rw [val_promotedStep_sub hot', if_pos ‹_›]
    · rw [val_promotedStep_sub hot', if_neg ‹_›]
  have hpre : ∀ a, a ≠ jd → a ≠ jb → ρ.symm a ≠ r₀ ∧ ρ.symm a ≠ r₁ := fun a h₀ h₁ =>
    ⟨fun h => h₀ (by rw [← hρ₀, ← h, Equiv.apply_symm_apply]),
      fun h => h₁ (by rw [← hρ₁, ← h, Equiv.apply_symm_apply])⟩
  refine ⟨⟨col, row, promotedStep t c.start, fun a b hab => ?_, fun r => ?_, fun a b hab => ?_,
    fun x => ?_, fun a => ?_, fun a => ?_⟩⟩
  · rw [← he.lt_iff_lt, hcol, hcol]
    exact hq hab
  · rw [← hL]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hcol]
      rcases Fin.eq_self_or_eq_succAbove q a with rfl | ⟨a, rfl⟩
      · simp
      · rw [Fin.insertNth_apply_succAbove]
        exact .inl ⟨(c.exists_col _).1 ⟨_, rfl⟩,
          fun h => Fin.succAbove_ne i a (c.strictMono_col.injective (h.trans hi.symm))⟩
    · rintro (⟨h, h'⟩ | h)
      · obtain ⟨a, ha⟩ := (c.exists_col _).2 h
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := i) fun h =>
          h' (by rw [← ha, h, hi])
        exact ⟨q.succAbove a, he.injective (by rw [hcol, Fin.insertNth_apply_succAbove]; exact ha)⟩
      · exact ⟨q, he.injective (by rw [hcol, Fin.insertNth_apply_same, h])⟩
  · change (row a - _).val < (row b - _).val
    rw [hoff, hoff]
    have key : ∀ x, x ≠ jd → x ≠ jb →
        ((c.row (ρ.symm x) - c.start).val < (t - c.start).val ↔ x < jd) ∧
          (c.row (ρ.symm x) - c.start).val ≠ (t - c.start).val := fun x h₀ h₁ => by
      obtain ⟨k₀, k₁⟩ := hpre x h₀ h₁
      obtain ⟨hnot, hlt, -⟩ := hrest _ k₀ k₁
      rw [Equiv.apply_symm_apply] at hlt
      exact ⟨hlt.symm, fun h => hnot (sub_left_inj.1 (ZMod.val_injective T h) ▸ ht.2)⟩
    have mono : ∀ x z, x ≠ jd → x ≠ jb → z ≠ jd → z ≠ jb → x < z →
        (c.row (ρ.symm x) - c.start).val < (c.row (ρ.symm z) - c.start).val :=
      fun x z h₀ h₁ h₀' h₁' hxz => by
        obtain ⟨k₀, k₁⟩ := hpre x h₀ h₁
        obtain ⟨k₀', k₁'⟩ := hpre z h₀' h₁'
        refine c.strictMono_row ((lt_trichotomy _ _).resolve_right ?_)
        rintro (h | h)
        · exact hxz.ne (ρ.symm.injective h)
        · have := (hrest _ k₀' k₁').2.2 _ k₀ k₁ h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          exact hxz.not_gt this
    have ka := key a
    have kb := key b
    have m' := mono a b
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at ka kb m' hab ⊢
    split_ifs <;> omega
  · rw [hev]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases h₀ : a = jd
      · exact .inr (.inl (by rw [h₀, hrow₀]))
      by_cases h₁ : a = jb
      · exact .inl (by rw [h₁, hrow₁])
      obtain ⟨k₀, k₁⟩ := hpre a h₀ h₁
      refine .inr (.inr ⟨_, (c.exists_row _).1 ⟨_, rfl⟩, (hrest _ k₀ k₁).1, ?_⟩)
      rw [← hrowρ _ k₀ k₁, Equiv.apply_symm_apply]
    · rintro (h | h | ⟨z, hz, hpz, rfl⟩)
      · exact ⟨jb, hrow₁.trans h.symm⟩
      · exact ⟨jd, hrow₀.trans h.symm⟩
      · obtain ⟨r, rfl⟩ := (c.exists_row z).2 hz
        exact ⟨ρ r, hrowρ r (fun h => hpz (h ▸ hpb)) fun h => hpz (h ▸ hr₁)⟩
  all_goals
    simp only [GridMoves.relabelCols, GridMoves.relabelRows, Equiv.Perm.coe_mul,
      Function.comp_apply, hρswap]
    rcases Fin.eq_self_or_eq_succAbove q a with rfl | ⟨a, rfl⟩
    · rw [Equiv.Perm.inv_def, (Equiv.symm_apply_eq _).2 (GridMoves.moveColumn_apply i a).symm]
      have hy' : e (col a) = y := by rw [hcol, Fin.insertNth_apply_same]
      rcases hOX with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp only [hG₂, GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply, h, h', hρ₀,
          hρ₁, Equiv.swap_apply_left, Equiv.swap_apply_right, hrow₀, hrow₁] <;>
        first | exact hbirth _ (.inr hy') | exact hdeath _ (.inr hy')
    · rw [Equiv.Perm.inv_def, (Equiv.symm_apply_eq _).2 (GridMoves.moveColumn_succAbove i q a).symm]
      have hcola : e (col (q.succAbove a)) = c.col (i.succAbove a) := by
        rw [hcol, Fin.insertNth_apply_succAbove, Function.comp_apply]
      have hnp : c.col (i.succAbove a) ≠ p := fun h =>
        Fin.succAbove_ne i a (c.strictMono_col.injective (h.trans hi.symm))
      have hmemO := c.col_mem_O (i.succAbove a)
      have hmemX := c.col_mem_X (i.succAbove a)
      have hpart : ∀ r, (c.col (i.succAbove a) ∈ m.changedAt (c.row r)) →
          col (q.succAbove a) ∈ m'.changedAt (row (Equiv.swap jd jb (ρ r))) := by
        intro r hmem
        by_cases h₀ : r = r₀
        · subst h₀
          rw [hρ₀, Equiv.swap_apply_left, hrow₁]
          refine hbirth _ (.inl ?_)
          rw [c.changedAt_row, mem_insert, mem_singleton] at hmem hpb hu₁
          rw [hcola]
          have := ht.1.2 p ht.2
          rcases hmem with h | h <;> rcases hpb with h' | h' <;> rcases hu₁ with h'' | h'' <;>
            first
              | exact absurd (h.trans h'.symm) hnp
              | exact absurd (h''.trans h'.symm) this.1
              | exact h.trans h''.symm
        by_cases h₁ : r = r₁
        · subst h₁
          rw [hρ₁, Equiv.swap_apply_right, hrow₀]
          refine hdeath _ (.inl ?_)
          rw [c.changedAt_row, mem_insert, mem_singleton] at hmem hr₁ hu₂
          rw [hcola]
          have := ht.1.2 p ht.2
          rcases hmem with h | h <;> rcases hr₁ with h' | h' <;> rcases hu₂ with h'' | h'' <;>
            first
              | exact absurd (h.trans h'.symm) hnp
              | exact absurd (h''.trans h'.symm) this.2
              | exact h.trans h''.symm
        rw [Equiv.swap_apply_of_ne_of_ne (hρ₀ ▸ ρ.injective.ne h₀) (hρ₁ ▸ ρ.injective.ne h₁),
          hrowρ r h₀ h₁]
        exact hkeep _ ((c.exists_row _).1 ⟨r, rfl⟩) (hrest r h₀ h₁).1 _ (hcola ▸ hmem)
      first | exact hpart _ hmemO | exact hpart _ hmemX

end LowDimensionalTopology.Movie
