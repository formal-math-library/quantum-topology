import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Saddles between two partitions

A saddle at a crossing changes the circles of a state in one of two ways: two circles become one
(a merge), or one becomes two (a split). Here circles are the classes of a `Setoid`, and the
saddle is marked by two points `p`, `q`, one on either side of it.

We record when a pair of partitions is a merge, the effect on the number of classes, and the
criterion used for planar diagrams: once circles are the cycles of a permutation, changing one
smoothing composes it with a transposition, so exactly one of the two cases occurs.
-/

namespace Canon.LinkHomology

variable {E : Type*}

/-- The partition obtained from `r` by uniting the class of `p` with the class of `q`. -/
def joinPair (r : Setoid E) (p q : E) : Setoid E where
  r x y := r x y ∨ ((r x p ∨ r x q) ∧ (r y p ∨ r y q))
  iseqv :=
    { refl := fun x => Or.inl (r.refl x)
      symm := fun h => h.imp r.symm And.symm
      trans := by
        rintro x y z (h | ⟨hx, hy⟩) (h' | ⟨hy', hz⟩)
        · exact Or.inl (r.trans h h')
        · exact Or.inr ⟨hy'.imp (r.trans h) (r.trans h), hz⟩
        · exact Or.inr ⟨hx, hy.imp (r.trans (r.symm h')) (r.trans (r.symm h'))⟩
        · exact Or.inr ⟨hx, hz⟩ }

/-- `r'` is a merge of `r` at `p`, `q`: these lie in different classes of `r`, and `r'` arises by
uniting the two classes. A split is a merge read in the other direction. -/
structure IsMerge (r r' : Setoid E) (p q : E) : Prop where
  /-- The two classes to be united are different. -/
  not_rel : ¬ r p q
  /-- The coarser partition unites exactly these two classes. -/
  eq_joinPair : r' = joinPair r p q

variable {r r' s : Setoid E} {p q x y : E}

theorem joinPair_apply :
    joinPair r p q x y ↔ r x y ∨ ((r x p ∨ r x q) ∧ (r y p ∨ r y q)) :=
  Iff.rfl

theorem le_joinPair (r : Setoid E) (p q : E) : r ≤ joinPair r p q :=
  fun _ _ h => Or.inl h

theorem joinPair_rel (r : Setoid E) (p q : E) : joinPair r p q p q :=
  Or.inr ⟨Or.inl (r.refl p), Or.inr (r.refl q)⟩

theorem joinPair_comm (r : Setoid E) (p q : E) : joinPair r p q = joinPair r q p := by
  ext x y
  simp only [joinPair_apply, or_comm]

theorem joinPair_le (h : r ≤ s) (hpq : s p q) : joinPair r p q ≤ s := by
  rintro x y (hxy | ⟨hx, hy⟩)
  · exact h hxy
  · have key : ∀ z, r z p ∨ r z q → s z p := by
      rintro z (hz | hz)
      · exact h hz
      · exact s.trans (h hz) (s.symm hpq)
    exact s.trans (key x hx) (s.symm (key y hy))

theorem joinPair_of_rel (h : r p q) : joinPair r p q = r :=
  le_antisymm (joinPair_le le_rfl h) (le_joinPair r p q)

namespace IsMerge

variable (h : IsMerge r r' p q)
include h

theorem symm : IsMerge r r' q p :=
  ⟨fun h' => h.not_rel (r.symm h'), h.eq_joinPair.trans (joinPair_comm r p q)⟩

theorem le : r ≤ r' :=
  h.eq_joinPair ▸ le_joinPair r p q

theorem rel : r' p q :=
  h.eq_joinPair ▸ joinPair_rel r p q

theorem rel_iff : r' x y ↔ r x y ∨ ((r x p ∨ r x q) ∧ (r y p ∨ r y q)) := by
  rw [h.eq_joinPair, joinPair_apply]

theorem rel_left_iff : r' x p ↔ r x p ∨ r x q := by
  rw [h.rel_iff]
  constructor
  · rintro (h' | ⟨h', -⟩)
    · exact Or.inl h'
    · exact h'
  · exact fun h' => Or.inr ⟨h', Or.inl (r.refl p)⟩

/-- Outside the two classes that are united, nothing changes. -/
theorem rel_iff_of_not (hp : ¬ r x p) (hq : ¬ r x q) : r' x y ↔ r x y := by
  rw [h.rel_iff]
  simp [hp, hq]

/-- Away from the united class, the finer and the coarser partition agree. -/
theorem rel_iff_of_not' (hp : ¬ r' x p) : r' x y ↔ r x y :=
  h.rel_iff_of_not (fun h' => hp (h.le h')) fun h' => hp (r'.trans (h.le h') (r'.symm h.rel))

/-- A merge has exactly one class fewer. -/
theorem card_quotient [Finite E] :
    Nat.card (Quotient r) = Nat.card (Quotient r') + 1 := by
  classical
  have : Fintype (Quotient r) := Fintype.ofFinite _
  have e : {c : Quotient r // c ≠ Quotient.mk r q} ≃ Quotient r' :=
    { toFun := fun c => Quotient.map' id (fun _ _ h' => h.le h') c.1
      invFun := fun c =>
        Quotient.liftOn' c
          (fun x => if hx : r x q then ⟨Quotient.mk r p, fun e => h.not_rel (Quotient.exact e)⟩
            else ⟨Quotient.mk r x, fun e => hx (Quotient.exact e)⟩)
          (by
            intro x y hxy
            rcases h.rel_iff.1 hxy with hxy | ⟨hx, hy⟩
            · by_cases hx : r x q
              · simp [hx, r.trans (r.symm hxy) hx]
              · have hy : ¬ r y q := fun h' => hx (r.trans hxy h')
                simp only [dif_neg hx, dif_neg hy]
                exact Subtype.ext (Quotient.sound hxy)
            · by_cases hxq : r x q <;> by_cases hyq : r y q <;>
                simp only [dif_pos, dif_neg, hxq, hyq, not_false_eq_true] <;>
                refine Subtype.ext (Quotient.sound ?_)
              · exact r.symm (hy.resolve_right hyq)
              · exact hx.resolve_right hxq
              · exact r.trans (hx.resolve_right hxq) (r.symm (hy.resolve_right hyq)))
      left_inv := by
        rintro ⟨c, hc⟩
        induction c using Quotient.inductionOn' with
        | h x =>
          have hx : ¬ r x q := fun h' => hc (Quotient.sound h')
          simp [hx]
      right_inv := by
        intro c
        induction c using Quotient.inductionOn' with
        | h x =>
          by_cases hx : r x q
          · simp only [Quotient.liftOn'_mk'', dif_pos hx]
            exact Quotient.sound (r'.trans h.rel (r'.symm (h.le hx)))
          · simp only [Quotient.liftOn'_mk'', dif_neg hx]
            rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient r) := Fintype.card_pos_iff.2 ⟨Quotient.mk r q⟩
  omega

end IsMerge

/-- If two partitions become equal once `p` and `q` are united and exactly one of them already
relates `p` and `q`, then the one is a merge of the other. -/
theorem isMerge_or_isMerge (hj : joinPair r p q = joinPair r' p q) (hx : r p q ↔ ¬ r' p q) :
    (¬ r p q ∧ IsMerge r r' p q) ∨ (r p q ∧ IsMerge r' r p q) := by
  by_cases hr : r p q
  · exact Or.inr ⟨hr, hx.1 hr, by rw [← hj, joinPair_of_rel hr]⟩
  · refine Or.inl ⟨hr, hr, ?_⟩
    rw [hj, joinPair_of_rel]
    by_contra hr'
    exact hr (hx.2 hr')

section Perm

open Equiv Equiv.Perm

variable [DecidableEq E] [Finite E] (π : Perm E)

omit [DecidableEq E] in
/-- Cycles refine every partition whose classes are invariant under the permutation. -/
theorem sameCycle_setoid_le (h : ∀ x, s x (π x)) : SameCycle.setoid π ≤ s := by
  intro x y hxy
  obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq (f := π) hxy
  induction n with
  | zero => exact s.refl x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact s.trans (ih ⟨n, rfl⟩) (h _)

/-- Composing with a transposition of two points of one cycle separates them, and composing with
a transposition of two points of different cycles puts them in one cycle. -/
theorem sameCycle_mul_swap_iff {p q : E} (hpq : p ≠ q) :
    SameCycle (π * swap p q) p q ↔ ¬ SameCycle π p q := by
  constructor
  · intro h' h
    classical
    have hex : ∃ k : ℕ, (π ^ k) p = q := SameCycle.exists_nat_pow_eq h
    obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, (π ^ k) p = q ∧ ∀ i < k, (π ^ i) p ≠ q :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hpq (by simpa using hk)
    let S : Set E := {x | ∃ i, 1 ≤ i ∧ i ≤ k ∧ (π ^ i) p = x}
    have hinv : ∀ x ∈ S, (π * swap p q) x ∈ S := by
      rintro x ⟨i, h1, h2, rfl⟩
      have hip : (π ^ i) p ≠ p := by
        intro hip
        refine hmin (k - i) (by omega) ?_
        conv_lhs => rw [← hip, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h2]
        exact hk
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hip (hmin i hlt)]
        exact ⟨i + 1, by omega, hlt, by rw [pow_succ', Perm.mul_apply]⟩
      · rw [Perm.mul_apply, hk, swap_apply_right]
        exact ⟨1, le_rfl, h1, by rw [pow_one]⟩
    obtain ⟨n, hn⟩ := SameCycle.exists_nat_pow_eq h'.symm
    have hmem : ∀ n : ℕ, ((π * swap p q) ^ n) q ∈ S := by
      intro n
      induction n with
      | zero => exact ⟨k, by omega, le_rfl, by simpa using hk⟩
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hinv _ ih
    obtain ⟨i, h1, h2, hi⟩ := hn ▸ hmem n
    refine hmin (k - i) (by omega) ?_
    conv_lhs => rw [← hi, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h2]
    exact hk
  · intro h
    classical
    -- Follow the cycle of `q` from `π q`, reached from `p` in one step, until it returns to `q`.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (π ^ k) (π q) = q :=
      SameCycle.exists_nat_pow_eq (sameCycle_apply_left.2 (SameCycle.refl π q))
    have hp : ∀ i : ℕ, (π ^ i) q ≠ p := fun i hi => h (SameCycle.symm ⟨i, by simpa using hi⟩)
    have hreach : ∀ i : ℕ, SameCycle (π * swap p q) p ((π ^ i) (π q)) ∨
        SameCycle (π * swap p q) p q := by
      intro i
      induction i with
      | zero =>
        refine Or.inl ?_
        have hstep : (π * swap p q) p = π q := by rw [Perm.mul_apply, swap_apply_left]
        rw [pow_zero, Perm.one_apply]
        exact hstep ▸ sameCycle_apply_right.2 (SameCycle.refl (π * swap p q) p)
      | succ i ih =>
        rcases ih with ih | ih
        · by_cases hq : (π ^ i) (π q) = q
          · refine Or.inr ?_
            rwa [hq] at ih
          · refine Or.inl ?_
            have hne : (π ^ i) (π q) ≠ p := by
              rw [← Perm.mul_apply, ← pow_succ]
              exact hp _
            have hstep : (π * swap p q) ((π ^ i) (π q)) = (π ^ (i + 1)) (π q) := by
              rw [Perm.mul_apply, swap_apply_of_ne_of_ne hne hq, pow_succ', Perm.mul_apply]
            exact hstep ▸ sameCycle_apply_right.2 ih
        · exact Or.inr ih
    rcases hreach k with h' | h'
    · rwa [hk] at h'
    · exact h'

end Perm

end Canon.LinkHomology
