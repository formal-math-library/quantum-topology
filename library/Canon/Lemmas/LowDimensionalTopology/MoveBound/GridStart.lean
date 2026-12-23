/-
Removing the twist of a grid diagram by stabilisations.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridTwist
import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Lemmas.Grid.Transpose
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# A first diagram without twist

A stabilisation whose new column stands next to the `X` of the split row, on the side of the `O`,
keeps all crossings and changes the double twist by one, in either direction.  So as many
stabilisations as the double twist is large give a diagram of even grid number without twist, and
such a diagram of a knot has a rim that stops at each column within one turn.

## Main results

* `LowDimensionalTopology.GridStart.exists_isStabilization_doubleTwist`: one stabilisation.
* `LowDimensionalTopology.GridStart.exists_rim`: the rim of an alternation.
* `LowDimensionalTopology.GridStart.exists_doubleTwist_eq_zero`: the first diagram.
* `LowDimensionalTopology.GridStart.exists_start`: its size from the size of a drawing with many caps.
-/

open Finset Grid Grid.Diagram

namespace LowDimensionalTopology.GridStart

open GridTilt

variable {n : ℕ}

/-- All columns of a knot lie on one cycle. -/
theorem sameCycle_of_minimalPeriod {σ : Equiv.Perm (Fin n)} {p : Fin n}
    (h : Function.minimalPeriod σ p = n) (a b : Fin n) : σ.SameCycle a b := by
  have hinj : Function.Injective fun i : Fin n => σ^[i.val] p := fun i j e =>
    Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h]; exact i.isLt)
      (by rw [h]; exact j.isLt)).1 e)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) a
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hinj) b
  have hi' : σ.SameCycle p a := ⟨i.val, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hi⟩
  exact hi'.symm.trans ⟨j.val, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hj⟩

/-- A permutation with one cycle has the whole set as every period. -/
theorem minimalPeriod_of_sameCycle {σ : Equiv.Perm (Fin n)} (h : ∀ a b, σ.SameCycle a b)
    (p : Fin n) : Function.minimalPeriod σ p = n := by
  have hpos : 0 < Function.minimalPeriod σ p :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.mem_periodicPts.2 ⟨orderOf σ, orderOf_pos σ, by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl⟩)
  have hbij : Function.Bijective fun i : Fin (Function.minimalPeriod σ p) => σ^[i.val] p := by
    refine ⟨fun i j e => Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt
      j.isLt).1 e), fun y => ?_⟩
    obtain ⟨k, hk⟩ := (h p y).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    exact ⟨⟨k % _, Nat.mod_lt _ hpos⟩, (Function.iterate_mod_minimalPeriod_eq).trans hk⟩
  simpa using Fintype.card_congr (Equiv.ofBijective _ hbij)

/-- Decorations in different rows keep their order when a row is split. -/
theorem succAbove_lt_succAbove_iff_of_adjacent {a b : Fin (n + 1)}
    (hab : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) {r r' : Fin n} (hne : r ≠ r') :
    a.succAbove r < b.succAbove r' ↔ r < r' := by
  have hne' : (r : ℕ) ≠ r' := fun e => hne (Fin.ext e)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {rO rX p : Fin (n + 1)}

/-- The link of a diagram with a split row goes as before. -/
theorem next_succAbove (h : G.IsSplitAt j rO rX p G') {i : Fin n} (hi : G.O i ≠ j) :
    G'.next (p.succAbove i) = p.succAbove (G.next i) := by
  rw [next_apply, Equiv.symm_apply_eq, h.1, h.2.1, next_apply, Equiv.apply_symm_apply]
  simp only [splitRow, if_neg hi]

/-- The link enters the new column from the split row. -/
theorem next_split (h : G.IsSplitAt j rO rX p G') {o : Fin n} (ho : G.O o = j) :
    G'.next (p.succAbove o) = p ∧ G'.next p = p.succAbove (G.next o) := by
  constructor <;> rw [next_apply, Equiv.symm_apply_eq]
  · rw [h.1, h.2.2.2, ho, splitRow_self]
  · rw [h.2.2.1, h.2.1, next_apply, Equiv.apply_symm_apply, ho, splitRow_self]

/-- The direction in a column is kept. -/
theorem endSign_succAbove (h : G.IsSplitAt j rO rX p G')
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) (i : Fin n) :
    endSign G' (p.succAbove i) = endSign G i := by
  have hab : (rX : ℕ) + 1 = rO ∨ (rO : ℕ) + 1 = rX := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [endSign, endSign, h.1, h.2.1, splitRow_eq_succAbove_of_split hr,
    splitRow_eq_succAbove_of_split (s := rX) (t := rO) (by tauto),
    ite_cond_congr (propext (succAbove_lt_succAbove_iff_of_adjacent hab (G.O_ne_X i)))]

/-- A new column on the side of the `O`, next to the `X`, crosses nothing and is crossed by
nothing, and the crossings of the other columns and rows are kept. -/
theorem crossings_eq_image (h : G.IsSplitAt j rO rX p G')
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    {o : Fin n} (ho : G.O o = j)
    (hp : (o < G.next o ∧ p = (G.next o).castSucc) ∨ (G.next o < o ∧ p = (G.next o).succ)) :
    crossings G' = (crossings G).image fun q => (p.succAbove q.1, p.succAbove q.2) := by
  have hab : (rX : ℕ) + 1 = rO ∨ (rO : ℕ) + 1 = rX := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  obtain ⟨hn₁, hn₂⟩ := next_split h ho
  -- the place of the old columns seen from the new one
  have hpos : ∀ s : Fin n, s ≠ G.next o →
      (p.succAbove s < p ↔ s < G.next o) ∧ (p < p.succAbove s ↔ G.next o < s) := fun s hs => by
    have hs' : (s : ℕ) ≠ G.next o := fun e => hs (Fin.ext e)
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;>
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> refine ?_ <;>
      constructor <;> (try constructor) <;> (try intro) <;> omega
  have hmono : ∀ s t : Fin n, p.succAbove s < p.succAbove t ↔ s < t := fun s t =>
    (Fin.strictMono_succAbove p).lt_iff_lt
  -- being between the ends of a row
  have hhor : ∀ s t : Fin n,
      (min (p.succAbove t) (G'.next (p.succAbove t)) < p.succAbove s ∧
        p.succAbove s < max (p.succAbove t) (G'.next (p.succAbove t))) ↔
      (min t (G.next t) < s ∧ s < max t (G.next t)) := fun s t => by
    by_cases ht : G.O t = j
    · obtain rfl : t = o := G.O.injective (ht.trans ho.symm)
      rw [hn₁]
      rcases eq_or_ne s (G.next t) with rfl | hs
      · simp only [min_lt_iff, lt_max_iff, hmono, lt_irrefl, or_false]
        rcases hp with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;>
          simp only [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ] at hd ⊢ <;> omega
      · simp only [min_lt_iff, lt_max_iff, hmono, hpos s hs]
    · simp only [next_succAbove h ht, min_lt_iff, lt_max_iff, hmono]
  ext ⟨a, b⟩
  simp only [crossings, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Prod.exists]
  rcases Fin.eq_self_or_eq_succAbove p b with rfl | ⟨t, rfl⟩
  · -- the short row from the new column
    simp only [Fin.succAbove_ne, and_false, exists_false, iff_false, hn₂]
    rintro ⟨h₁, h₂, -, -⟩
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [Fin.succAbove_castSucc_self, min_lt_iff, lt_max_iff, Fin.lt_def, Fin.val_succ,
        Fin.val_castSucc] at h₁ h₂
      omega
    · simp only [Fin.succAbove_succ_self, min_lt_iff, lt_max_iff, Fin.lt_def, Fin.val_succ,
        Fin.val_castSucc] at h₁ h₂
      omega
  rcases Fin.eq_self_or_eq_succAbove p a with rfl | ⟨s, rfl⟩
  · -- the new column is too short to be crossed
    simp only [Fin.succAbove_ne, false_and, and_false, exists_false, iff_false]
    rintro ⟨-, -, h₁, h₂⟩
    simp only [h.2.2.1, h.2.2.2, min_lt_iff, lt_max_iff, Fin.lt_def] at h₁ h₂
    omega
  rw [← and_assoc, hhor, and_assoc]
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨s, t, ⟨h₁, h₂, ?_⟩, rfl, rfl⟩, ?_⟩
  · have hts : G.O t ≠ G.O s ∧ G.O t ≠ G.X s := by
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [G.O.injective e] at h₁ h₂
        simp at h₁ h₂
        exact h₁.not_gt h₂
      · rw [show G.next t = s by rw [next_apply, e, Equiv.symm_apply_apply]] at h₁ h₂
        simp at h₁ h₂
        exact h₁.not_gt h₂
    simp only [h.1, h.2.1, splitRow_eq_succAbove_of_split hr,
      splitRow_eq_succAbove_of_split (s := rX) (t := rO) (show _ by tauto), min_lt_iff, lt_max_iff,
      (Fin.strictMono_succAbove rX).lt_iff_lt,
      succAbove_lt_succAbove_iff_of_adjacent hab hts.2,
      succAbove_lt_succAbove_iff_of_adjacent hab.symm hts.2.symm] at h₃ h₄ ⊢
    exact ⟨h₃, h₄⟩
  · rintro ⟨s', t', ⟨h₁, h₂, h₃, h₄⟩, es, et⟩
    obtain rfl := Fin.succAbove_right_injective es
    obtain rfl := Fin.succAbove_right_injective et
    have hts : G.O t' ≠ G.X s' := fun e => by
      rw [show G.next t' = s' by rw [next_apply, e, Equiv.symm_apply_apply]] at h₁ h₂
      simp at h₁ h₂
      exact h₁.not_gt h₂
    refine ⟨h₁, h₂, ?_⟩
    simp only [h.1, h.2.1, splitRow_eq_succAbove_of_split hr,
      splitRow_eq_succAbove_of_split (s := rX) (t := rO) (show _ by tauto), min_lt_iff, lt_max_iff,
      (Fin.strictMono_succAbove rX).lt_iff_lt,
      succAbove_lt_succAbove_iff_of_adjacent hab hts,
      succAbove_lt_succAbove_iff_of_adjacent hab.symm hts.symm] at h₃ h₄ ⊢
    exact ⟨h₃, h₄⟩

/-- **One stabilisation changes the double twist by one, in the direction wished.** -/
theorem exists_isStabilization_doubleTwist (G : Diagram n) (o : Fin n) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) :
    ∃ G' : Diagram (n + 1), G.IsStabilization G' ∧ doubleTwist G' = doubleTwist G + δ ∧
      ∀ a b, (∀ a b, G.next.SameCycle a b) → G'.next.SameCycle a b := by
  set j := G.O o with hj
  set d : ℤ := if o < G.next o then 1 else -1 with hd
  obtain ⟨rO, rX, hr, hsign⟩ : ∃ rO rX : Fin (n + 1),
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
        (if rX < rO then (1 : ℤ) else -1) = d * δ := by
    by_cases h : d * δ = 1
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by simp [h]⟩
    · refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rw [if_neg (by simp [Fin.lt_def])]
      rcases hδ with rfl | rfl <;> simp only [hd] at h ⊢ <;> split_ifs at h ⊢ <;> omega
  obtain ⟨p, hp⟩ : ∃ p, (o < G.next o ∧ p = (G.next o).castSucc) ∨
      (G.next o < o ∧ p = (G.next o).succ) := by
    rcases (G.next_ne o).symm.lt_or_gt with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨G', h⟩ := exists_isSplitAt G j hr p
  obtain ⟨hn₁, hn₂⟩ := next_split h hj.symm
  refine ⟨G', ⟨j, p, rO, rX, hr, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, ?_, fun a b hG => ?_⟩
  · have hlt : ∀ i, (p.succAbove i < G'.next (p.succAbove i) ↔ i < G.next i) := fun i => by
      by_cases hi : G.O i = j
      · obtain rfl : i = o := G.O.injective hi
        rw [hn₁]
        rcases hp with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h' ⊢ <;>
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
      · rw [next_succAbove h hi]
        exact (Fin.strictMono_succAbove p).lt_iff_lt
    have hnew : (p < G'.next p ↔ o < G.next o) := by
      rw [hn₂]
      rcases hp with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
        simp [h', h'.not_gt, Fin.lt_def, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
    have hwrithe : writhe G' = writhe G := by
      rw [writhe, crossings_eq_image h hr hj.symm hp, sum_image fun x _ y _ e =>
        Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst e))
          (Fin.succAbove_right_injective (congrArg Prod.snd e))]
      exact sum_congr rfl fun q _ => by simp only [hlt, endSign_succAbove h hr]
    have hp' : endSign G' p = d * δ := by rw [endSign, h.2.2.1, h.2.2.2, hsign]
    have htilt : 2 * tilt G' = 2 * tilt G + 2 * δ := by
      have hdd : d * d = 1 := by rw [hd]; split_ifs <;> rfl
      rw [two_mul_tilt, two_mul_tilt, Fin.sum_univ_succAbove _ p,
        ← add_sum_erase univ _ (mem_univ o), ← add_sum_erase univ _ (mem_univ o)]
      have hrest : ∀ i ∈ univ.erase o,
          (if p.succAbove i < G'.next (p.succAbove i) then (1 : ℤ) else -1) *
              (endSign G' (p.succAbove i) + endSign G' (G'.next (p.succAbove i))) =
            (if i < G.next i then (1 : ℤ) else -1) * (endSign G i + endSign G (G.next i)) :=
        fun i hi => by
          have hi' : G.O i ≠ j := fun e => (mem_erase.1 hi).1 (G.O.injective e)
          simp only [hlt]
          simp only [next_succAbove h hi', endSign_succAbove h hr]
      rw [sum_congr rfl hrest]
      simp only [hlt, hnew]
      simp only [hn₁, hn₂, endSign_succAbove h hr, hp', ← hd]
      linear_combination (2 * δ) * hdd
    simp only [doubleTwist, hwrithe]
    omega
  · -- the new column is put into the one cycle
    have hold : ∀ a b : Fin n, G'.next.SameCycle (p.succAbove a) (p.succAbove b) := fun a b =>
      sameCycle_map_of_insert (σ := G.next) (f := p.succAbove) (c := o)
        (fun i hi => next_succAbove h fun e => hi (G.O.injective e)) hn₁ hn₂ (hG a b)
    have hall : ∀ a, G'.next.SameCycle (p.succAbove o) a := fun a => by
      rcases Fin.eq_self_or_eq_succAbove p a with rfl | ⟨i, rfl⟩
      · exact ⟨1, by simpa using hn₁⟩
      · exact hold o i
    exact (hall a).symm.trans (hall b)

/-- **An alternation of the columns gives a rim** that stops within one turn. -/
theorem exists_rim (G : Diagram n) (startAtO : Fin n → Bool)
    (h : ∀ s, startAtO (G.next s) = !startAtO s) : ∃ R : Matching.Rim n, R.IsRimOf G := by
  have hsymm : ∀ s, startAtO (G.next.symm s) = !startAtO s := fun s => by
    have := h (G.next.symm s)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Bool.not_not]
  set a : Fin n → Fin n := fun s => if startAtO s then G.O s else G.X s with ha
  set b : Fin n → Fin n := fun s => if startAtO s then G.X s else G.O s with hb
  set hi : Fin n → ℤ := fun s => if (a s).val < (b s).val then (b s).val else (b s).val + n with hhi
  have hab : ∀ s, a s ≠ b s := fun s => by
    cases hs : startAtO s <;> simp [ha, hb, hs, G.O_ne_X s, (G.O_ne_X s).symm]
  have hcast : ∀ s, (hi s : ZMod n) = ((b s).val : ℕ) := fun s => by
    simp only [hhi]
    split_ifs <;> simp
  have hX : ∀ s, G.X (G.next s) = G.O s := fun s => by
    rw [next_apply, Equiv.apply_symm_apply]
  have hO : ∀ s, G.O (G.next.symm s) = G.X s := fun s => by
    rw [← hX (G.next.symm s), Equiv.apply_symm_apply]
  have hinj := Matching.Rim.natCast_val_injective (n := n)
  have key : ∀ f : Fin n → Bool, (∀ s, f (G.next s) = !f s) → ∀ s t,
      (if f t then G.O t else G.X t) = (if f s then G.O s else G.X s) →
        t = s ∨ t = if f s then G.next s else G.next.symm s := fun f hf s t e => by
    cases hs : f s <;> cases ht : f t <;> simp only [hs, ht, if_true, if_false,
      Bool.false_eq_true] at e ⊢
    · exact Or.inl (G.X.injective e)
    · exact Or.inr (by rw [← G.O.injective.eq_iff, hO, e])
    · exact Or.inr (by rw [← G.X.injective.eq_iff, hX, e])
    · exact Or.inl (G.O.injective e)
  refine ⟨
    { lo := fun s => (a s).val
      hi := hi
      desc := fun _ => false
      loMate := fun s => if startAtO s then G.next s else G.next.symm s
      hiMate := fun s => if startAtO s then G.next.symm s else G.next s
      lo_lt_hi := fun s => ?_, loMate_loMate := fun s => ?_, loMate_ne := fun s => ?_
      hiMate_hiMate := fun s => ?_, hiMate_ne := fun s => ?_
      lo_loMate := fun s => ?_, hi_hiMate := fun s => ?_
      eq_or_eq_of_lo := fun s t e => key startAtO h s t (hinj (by simpa [ha] using e))
      eq_or_eq_of_hi := fun s t e => ?_
      lo_ne_hi := fun s t => ?_ },
    fun s => ?_, fun s => ?_⟩
  · have := Fin.val_ne_of_ne (hab s)
    simp only [hhi]
    split_ifs <;> omega
  · cases hs : startAtO s <;> simp [hs, h, hsymm]
  · cases hs : startAtO s <;> simp [G.next_ne, Equiv.symm_apply_eq, (G.next_ne s).symm]
  · cases hs : startAtO s <;> simp [hs, h, hsymm]
  · cases hs : startAtO s <;> simp [G.next_ne, Equiv.symm_apply_eq, (G.next_ne s).symm]
  · cases hs : startAtO s <;> simp [ha, hs, h, hsymm, hX, hO]
  · rw [hcast, hcast]
    cases hs : startAtO s <;> simp [hb, hs, h, hsymm, hX, hO]
  · rw [hcast, hcast] at e
    have := key (fun s => !startAtO s) (fun s => by rw [h]) s t (by
      have e' := hinj e
      cases hs : startAtO s <;> cases ht : startAtO t <;> simpa [hb, hs, ht] using e')
    cases hs : startAtO s <;> simpa [hs] using this
  · rw [hcast]
    intro e
    have e' : a s = b t := hinj (by simpa using e)
    cases hs : startAtO s <;> cases ht : startAtO t <;> simp [ha, hb, hs, ht] at e'
    · have : G.next t = s := by rw [← G.X.injective.eq_iff, hX, e']
      rw [← this, h, ht] at hs
      exact Bool.noConfusion hs
    · simp [e', ht] at hs
    · simp [e', ht] at hs
    · have : G.next s = t := by rw [← G.X.injective.eq_iff, hX, e']
      rw [← this, h, hs] at ht
      exact Bool.noConfusion ht
  · have := Fin.val_ne_of_ne (hab s)
    have := (a s).isLt
    have := (b s).isLt
    simp only [hhi]
    split_ifs <;> omega
  · cases hs : startAtO s
    · exact Or.inr ⟨by simp [ha, hs], by rw [hcast]; simp [hb, hs]⟩
    · exact Or.inl ⟨by simp [ha, hs], by rw [hcast]; simp [hb, hs]⟩

/-- In the diagram of a knot of even grid number the columns alternate. -/
theorem exists_alternation (hn : Even n) (G : Diagram n) (hG : ∀ a b, G.next.SameCycle a b) :
    ∃ startAtO : Fin n → Bool, ∀ s, startAtO (G.next s) = !startAtO s := by
  rcases n with _ | n
  · exact ⟨fun _ => true, fun s => s.elim0⟩
  choose k hk using fun s => (hG 0 s).exists_nat_pow_eq
  refine ⟨fun s => decide (Even (k s)), fun s => ?_⟩
  have hper := minimalPeriod_of_sameCycle hG 0
  have h₁ : G.next^[k (G.next s)] 0 = G.next^[k s + 1] 0 := by
    rw [Function.iterate_succ_apply', ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, hk, hk]
  rw [← Function.iterate_mod_minimalPeriod_eq (n := k (G.next s)),
    ← Function.iterate_mod_minimalPeriod_eq (n := k s + 1)] at h₁
  have h₂ := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega))).1 h₁
  rw [hper] at h₂
  have h₃ := congrArg (fun m => m % 2) h₂
  simp only [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 hn)] at h₃
  rw [Bool.eq_not, Ne, decide_eq_decide, Nat.even_iff, Nat.even_iff]
  omega

/-- **The first diagram.**  A property of knot diagrams that survives the stabilisations holds for a
diagram of even grid number without twist, with a rim, which takes as many stabilisations as the
double twist is large. -/
theorem exists_doubleTwist_eq_zero {P : ∀ {m : ℕ}, Diagram m → Prop}
    (hP : ∀ {m : ℕ} {G : Diagram m} {G' : Diagram (m + 1)},
      (∀ a b, G.next.SameCycle a b) → G.IsStabilization G' → P G → P G')
    {G : Diagram n} (hn : 0 < n) (hG : ∀ a b, G.next.SameCycle a b) (hPG : P G) :
    ∃ (N : ℕ) (G' : Diagram N) (R : Matching.Rim N), N = n + (doubleTwist G).natAbs ∧ Even N ∧
      (∀ a b, G'.next.SameCycle a b) ∧ doubleTwist G' = 0 ∧ R.IsRimOf G' ∧ P G' := by
  induction hk : (doubleTwist G).natAbs generalizing n with
  | zero =>
    have h0 : doubleTwist G = 0 := Int.natAbs_eq_zero.1 hk
    have heven : Even n := by
      have := even_doubleTwist_sub G
      rw [h0, zero_sub, even_neg, Int.even_coe_nat] at this
      exact this
    obtain ⟨f, hf⟩ := exists_alternation heven G hG
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨R, hR⟩ := exists_rim G f hf
    exact ⟨n, G, R, rfl, heven, hG, h0, hR, hPG⟩
  | succ k ih =>
    obtain ⟨G', hstab, hdt, hcyc⟩ := exists_isStabilization_doubleTwist G ⟨0, hn⟩
      (δ := if 0 < doubleTwist G then -1 else 1) (by split_ifs <;> simp)
    obtain ⟨N, G'', R, hN, h⟩ := ih (Nat.succ_pos n) (fun a b => hcyc a b hG) (hP hG hstab hPG)
      (by rw [hdt]; split_ifs <;> omega)
    exact ⟨N, G'', R, by omega, h⟩

/-- **The start.**  From a knot diagram with at most `c` crossings, at least `c` caps and grid
number at most `4 c`, fewer than `8 c` stabilisations, none beyond grid number `8 c`, lead to a
diagram with a rim without twist.  In `P k` the number `k` counts the stabilisations. -/
theorem exists_start {P : ℕ → ∀ {m : ℕ}, Diagram m → Prop} {c : ℕ}
    (hP : ∀ {k m : ℕ} {G : Diagram m} {G' : Diagram (m + 1)}, m < 8 * c →
      (∀ a b, G.next.SameCycle a b) → G.IsStabilization G' → P k G → P (k + 1) G')
    {G : Diagram n} {i : Fin n} (hper : Function.minimalPeriod G.next i = n) (hn : n ≤ 4 * c)
    (hX : (crossings G).card ≤ c) (hcaps : c ≤ (caps G).card) (hPG : P 0 G) :
    ∃ (N : ℕ) (_ : NeZero N) (G' : Diagram N) (R : Matching.Rim N) (k : ℕ),
      n ≤ N ∧ N ≤ 8 * c ∧ k < 8 * c ∧ Even N ∧
      (∀ j, Function.minimalPeriod G'.next j = N) ∧ R.IsRimOf G' ∧
      GridJoin.twist G' R = 0 ∧ P k G' := by
  have h0 : 0 < n := i.pos
  obtain ⟨N, G', R, hN, heven, hcyc, hdt, hR, hge, hk⟩ := exists_doubleTwist_eq_zero
    (P := fun {m} G => n ≤ m ∧ (m ≤ 8 * c → P (m - n) G))
    (fun {m G G'} hG hstab h => ⟨h.1.trans m.le_succ, fun hm => by
      rw [show m + 1 - n = m - n + 1 by have := h.1; omega]
      exact hP (by omega) hG hstab (h.2 (by omega))⟩)
    h0 (sameCycle_of_minimalPeriod hper) ⟨le_rfl, fun _ => by rw [Nat.sub_self]; exact hPG⟩
  have hbound := abs_doubleTwist_le G
  rw [Int.abs_eq_natAbs] at hbound
  have hle : N ≤ 8 * c := by omega
  have : NeZero N := ⟨by omega⟩
  have htw := two_mul_twist_eq G' hR
  exact ⟨N, this, G', R, N - n, hge, hle, by omega, heven, minimalPeriod_of_sameCycle hcyc, hR,
    by omega, hk hle⟩

end LowDimensionalTopology.GridStart
