import Canon.Lemmas.StateCircles.CableStrands
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Even

/-!
# Deleting parallel copies from the blackboard cable

In the setting of `Canon.Lemmas.StateCircles.Cable`, let every strand of the base diagram carry a
number `w d ≤ N` of copies with `N - w d` even.  Of the `N` parallel copies of a strand in the
`N`-th cable the middle `w d` are kept and `(N - w d) / 2` are deleted on either side.  A strand
that is kept runs straight across the crossings with the deleted copies, and is smoothed by `a`
at the crossings with the kept ones; this is recorded by the pairing `delPair`.

This file shows that along such a curve the number of crossings with deleted copies that are
passed is even (`delParity_delStepPerm`), and follows a kept strand across the deleted copies
from one crossing of kept strands to the next (`exists_passes`).

* `StateCircles.Cable.IsWeight`: the hypotheses on the numbers of copies.
* `StateCircles.Cable.Kept`, `StateCircles.Cable.Live`: kept copies, crossings of kept copies.
* `StateCircles.Cable.delStepPerm`: one step along a curve after the deletion.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*}

/-- The hypotheses on the numbers of copies: they are constant along the strands of the base
diagram, at most `N`, and of the parity of `N`. -/
structure IsWeight (α a b : H → H) (w : H → ℕ) (N : ℕ) : Prop where
  w_α : ∀ d, w (α d) = w d
  w_ab : ∀ d, w (a (b d)) = w d
  w_le : ∀ d, w d ≤ N
  w_even : ∀ d, Even (N - w d)

section Defs

variable (a b : H → H) (w : H → ℕ) (N : ℕ)

/-- The number of copies of the strand through `d` deleted on either side of the kept ones. -/
def margin (d : H) : ℕ := (N - w d) / 2

/-- The copy `r` of the strand through `d` is kept: the kept copies are the middle ones. -/
def Kept (d : H) (r : Fin N) : Prop :=
  margin w N d ≤ (r : ℕ) ∧ (r : ℕ) < margin w N d + w d

instance decidableKept (d : H) (r : Fin N) : Decidable (Kept w N d r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A dart of the cable is live when both strands through its crossing are kept. -/
def Live (x : H × Fin N × Fin N) : Prop := Kept w N x.1 x.2.1 ∧ Kept w N (a x.1) x.2.2

instance decidableLive (x : H × Fin N × Fin N) : Decidable (Live a w N x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The pairing of the darts of the cable after the deletion: the smoothing by `a` at the
crossings of two kept strands, and the passage straight across at all other crossings. -/
def delPair (x : H × Fin N × Fin N) : H × Fin N × Fin N :=
  if Live a w N x then pairA a N x else pairA a N (pairB b N x)

/-- The number of deleted copies of the strand through `d` in the positions before `r`. -/
def delBefore (d : H) (r : Fin N) : ℕ :=
  min (r : ℕ) (margin w N d) + ((r : ℕ) - (margin w N d + w d))

/-- The parity of the number of deleted copies between a dart of the cable and the corner of its
grid from which its row and its column are counted. -/
def delParity (x : H × Fin N × Fin N) : ZMod 2 :=
  ((delBefore w N x.1 x.2.1 + delBefore w N (a x.1) x.2.2 : ℕ) : ZMod 2)

end Defs

section Lemmas

variable {α a b : H → H} {t : H → Bool} {w : H → ℕ} {N : ℕ} (h : IsBase α a b t)
  (hw : IsWeight α a b w N)

include h hw

/-- The two strands through the darts `a d` and `b d` are one strand: same number of copies. -/
theorem IsWeight.w_b (d : H) : w (b d) = w (a d) := by
  have := hw.w_ab (a d)
  rwa [← h.a_b, h.a_a] at this

omit h in
/-- The kept copies together with the deleted ones on both sides are all `N` copies. -/
theorem IsWeight.two_mul_margin (d : H) : 2 * margin w N d + w d = N := by
  have h1 := hw.w_le d
  obtain ⟨k, hk⟩ := hw.w_even d
  unfold margin
  omega

omit h hw in
/-- Whether a copy is kept only depends on the number of copies of its strand. -/
theorem kept_congr {d d' : H} (e : w d' = w d) (r : Fin N) : Kept w N d' r ↔ Kept w N d r := by
  unfold Kept margin
  rw [e]

omit h in
/-- The kept copies are placed symmetrically. -/
theorem kept_rev (d : H) (r : Fin N) : Kept w N d r.rev ↔ Kept w N d r := by
  have h1 := hw.two_mul_margin d
  have h2 := r.isLt
  unfold Kept
  rw [Fin.val_rev]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> omega

omit hw in
/-- The smoothing by `a` carries live darts to live darts. -/
theorem live_pairA (x : H × Fin N × Fin N) : Live a w N (pairA a N x) ↔ Live a w N x := by
  obtain ⟨d, r, s⟩ := x
  show (Kept w N (a d) s ∧ Kept w N (a (a d)) r) ↔ (Kept w N d r ∧ Kept w N (a d) s)
  rw [h.a_a]
  exact and_comm

/-- The passage straight across a crossing carries live darts to live darts. -/
theorem live_pairA_pairB (x : H × Fin N × Fin N) :
    Live a w N (pairA a N (pairB b N x)) ↔ Live a w N x := by
  obtain ⟨d, r, s⟩ := x
  show (Kept w N (a (b d)) r.rev ∧ Kept w N (a (a (b d))) s.rev) ↔
    (Kept w N d r ∧ Kept w N (a d) s)
  rw [h.a_a, kept_congr (hw.w_ab d), kept_congr (hw.w_b h d), kept_rev hw, kept_rev hw]

/-- The pairing after the deletion is an involution. -/
theorem delPair_delPair (x : H × Fin N × Fin N) : delPair a b w N (delPair a b w N x) = x := by
  unfold delPair
  by_cases hx : Live a w N x
  · rw [if_pos hx, if_pos ((live_pairA (w := w) h x).mpr hx), pairA_pairA h]
  · rw [if_neg hx, if_neg (fun h' => hx ((live_pairA_pairB h hw x).mp h')),
      pairA_pairB_pairA_pairB h]

/-- The pairing after the deletion, as a permutation of the darts of the cable. -/
def delPairPerm : Perm (H × Fin N × Fin N) :=
  Function.Involutive.toPerm (delPair a b w N) (delPair_delPair h hw)

/-- One step along a curve after the deletion: an arc, then the pairing `delPair`. -/
def delStepPerm : Perm (H × Fin N × Fin N) := delPairPerm h hw * edgePerm h N

/-- A step after the deletion, written out. -/
theorem delStepPerm_apply (x : H × Fin N × Fin N) :
    delStepPerm h hw x = delPair a b w N (edge α a b t N x) := rfl

/-- Where the arc leads to a crossing of two kept strands, a step after the deletion is a step
along a curve of the smoothing by `a`. -/
theorem delStepPerm_of_live (x : H × Fin N × Fin N) (hx : Live a w N (edge α a b t N x)) :
    delStepPerm h hw x = stepPerm h N x := by
  rw [delStepPerm_apply, stepPerm_apply]
  exact if_pos hx

/-- Where the arc leads to a crossing with a deleted strand, a step after the deletion is a step
along a strand. -/
theorem delStepPerm_of_not_live (x : H × Fin N × Fin N) (hx : ¬ Live a w N (edge α a b t N x)) :
    delStepPerm h hw x = strandPerm h N x := by
  rw [delStepPerm_apply, strandPerm_apply]
  exact if_neg hx

omit h in
/-- An arc of the cable joins copies that are both kept or both deleted. -/
theorem kept_edge (x : H × Fin N × Fin N) :
    Kept w N (edge α a b t N x).1 (edge α a b t N x).2.1 ↔ Kept w N x.1 x.2.1 := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t N (d, r, s) = (α d, flip α t N d r, s) := dif_pos hs
    rw [e1]
    show Kept w N (α d) (flip α t N d r) ↔ Kept w N d r
    rw [kept_congr (hw.w_α d)]
    unfold flip
    split_ifs
    · exact kept_rev hw d r
    · exact Iff.rfl
  · have e1 : edge α a b t N (d, r, s) =
        (a (b d), r.rev, ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    show Kept w N (a (b d)) r.rev ↔ Kept w N d r
    rw [kept_congr (hw.w_ab d), kept_rev hw]

omit h in
/-- The pairing after the deletion joins copies that are both kept or both deleted. -/
theorem kept_delPair (x : H × Fin N × Fin N) :
    Kept w N (delPair a b w N x).1 (delPair a b w N x).2.1 ↔ Kept w N x.1 x.2.1 := by
  obtain ⟨d, r, s⟩ := x
  unfold delPair
  by_cases hx : Live a w N (d, r, s)
  · rw [if_pos hx]
    show Kept w N (a d) s ↔ Kept w N d r
    exact ⟨fun _ => hx.1, fun _ => hx.2⟩
  · rw [if_neg hx]
    show Kept w N (a (b d)) r.rev ↔ Kept w N d r
    rw [kept_congr (hw.w_ab d), kept_rev hw]

/-- A step after the deletion stays on kept copies, or on deleted copies. -/
theorem kept_delStepPerm (x : H × Fin N × Fin N) :
    Kept w N (delStepPerm h hw x).1 (delStepPerm h hw x).2.1 ↔ Kept w N x.1 x.2.1 := by
  rw [delStepPerm_apply, kept_delPair hw, kept_edge hw]

/-! ### The parity of the number of deleted copies -/

omit h hw in
/-- The number of deleted copies before a position only depends on the number of copies of the
strand. -/
theorem delBefore_congr {d d' : H} (e : w d' = w d) (r : Fin N) :
    delBefore w N d' r = delBefore w N d r := by
  unfold delBefore margin
  rw [e]

omit h in
/-- Counted from the other side, a kept copy has as many deleted copies before it. -/
theorem delBefore_rev_of_kept (d : H) (r : Fin N) (hr : Kept w N d r) :
    delBefore w N d r.rev = delBefore w N d r := by
  have h1 := hw.two_mul_margin d
  have h2 := r.isLt
  obtain ⟨h3, h4⟩ := hr
  unfold delBefore
  rw [Fin.val_rev]
  omega

omit h in
/-- A deleted copy, counted from both sides, has all deleted copies but itself before it. -/
theorem delBefore_rev_of_not_kept (d : H) (r : Fin N) (hr : ¬ Kept w N d r) :
    delBefore w N d r.rev + delBefore w N d r + 1 = 2 * margin w N d := by
  have h1 := hw.two_mul_margin d
  have h2 := r.isLt
  unfold Kept at hr
  unfold delBefore
  rw [Fin.val_rev]
  omega

omit h in
/-- Between two neighbouring crossings of a row, the deleted copies before and behind are all
deleted copies. -/
theorem delBefore_sub (d : H) (s : Fin N) (hs : (s : ℕ) ≠ 0) :
    delBefore w N d ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ + delBefore w N d s =
      2 * margin w N d := by
  have h1 := hw.two_mul_margin d
  have h2 := s.isLt
  unfold delBefore
  simp only
  omega

omit hw in
/-- The smoothing by `a` does not change the parity. -/
theorem delParity_pairA (x : H × Fin N × Fin N) :
    delParity a w N (pairA a N x) = delParity a w N x := by
  obtain ⟨d, r, s⟩ := x
  show ((delBefore w N (a d) s + delBefore w N (a (a d)) r : ℕ) : ZMod 2) =
    ((delBefore w N d r + delBefore w N (a d) s : ℕ) : ZMod 2)
  rw [h.a_a, add_comm]

/-- The passage straight across a crossing changes the parity once for each of the two strands
that is deleted. -/
theorem delParity_pairA_pairB (x : H × Fin N × Fin N) :
    delParity a w N (pairA a N (pairB b N x)) =
      delParity a w N x + (if Kept w N x.1 x.2.1 then 0 else 1) +
        (if Kept w N (a x.1) x.2.2 then 0 else 1) := by
  obtain ⟨d, r, s⟩ := x
  show ((delBefore w N (a (b d)) r.rev + delBefore w N (a (a (b d))) s.rev : ℕ) : ZMod 2) =
    ((delBefore w N d r + delBefore w N (a d) s : ℕ) : ZMod 2) +
      (if Kept w N d r then 0 else 1) + (if Kept w N (a d) s then 0 else 1)
  rw [h.a_a, delBefore_congr (hw.w_ab d), delBefore_congr (hw.w_b h d)]
  have key : ∀ (d' : H) (r' : Fin N), ((delBefore w N d' r'.rev : ℕ) : ZMod 2) =
      (delBefore w N d' r' : ℕ) + (if Kept w N d' r' then 0 else 1) := by
    intro d' r'
    by_cases hk : Kept w N d' r'
    · rw [if_pos hk, delBefore_rev_of_kept hw d' r' hk, add_zero]
    · rw [if_neg hk]
      have h1 := delBefore_rev_of_not_kept hw d' r' hk
      have h2 : ((delBefore w N d' r'.rev : ℕ) : ZMod 2) = ((delBefore w N d' r' + 1 : ℕ) : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ 2).2 (by omega)
      rw [h2]
      push_cast
      rfl
  push_cast
  rw [key d r, key (a d) s]
  ring

/-- Along an arc of the cable between kept copies the parity does not change. -/
theorem delParity_edge (x : H × Fin N × Fin N) (hx : Kept w N x.1 x.2.1) :
    delParity a w N (edge α a b t N x) = delParity a w N x := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t N (d, r, s) = (α d, flip α t N d r, s) := dif_pos hs
    rw [e1]
    show ((delBefore w N (α d) (flip α t N d r) + delBefore w N (a (α d)) s : ℕ) : ZMod 2) =
      ((delBefore w N d r + delBefore w N (a d) s : ℕ) : ZMod 2)
    have h0 : ∀ d' : H, delBefore w N d' s = 0 := by
      intro d'
      unfold delBefore
      omega
    rw [h0, h0, delBefore_congr (hw.w_α d)]
    unfold flip
    split_ifs
    · rw [delBefore_rev_of_kept hw d r hx]
    · rfl
  · have e1 : edge α a b t N (d, r, s) =
        (a (b d), r.rev, ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    show ((delBefore w N (a (b d)) r.rev + delBefore w N (a (a (b d)))
      ⟨N - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ : ℕ) : ZMod 2) =
      ((delBefore w N d r + delBefore w N (a d) s : ℕ) : ZMod 2)
    rw [h.a_a, delBefore_congr (hw.w_ab d), delBefore_congr (hw.w_b h d),
      delBefore_rev_of_kept hw d r hx]
    have h1 := delBefore_sub hw (a d) s hs
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).2 (by omega)

/-- **Parity.**  Along a curve through kept copies, the parity changes exactly at the steps that
pass a crossing with a deleted strand. -/
theorem delParity_delStepPerm (x : H × Fin N × Fin N) (hx : Kept w N x.1 x.2.1) :
    delParity a w N (delStepPerm h hw x) =
      delParity a w N x + (if Live a w N (edge α a b t N x) then 0 else 1) := by
  have hk : Kept w N (edge α a b t N x).1 (edge α a b t N x).2.1 := (kept_edge hw x).mpr hx
  by_cases hl : Live a w N (edge α a b t N x)
  · rw [delStepPerm_of_live h hw x hl, stepPerm_apply, delParity_pairA h, delParity_edge h hw x hx,
      if_pos hl, add_zero]
  · rw [delStepPerm_of_not_live h hw x hl, strandPerm_apply, delParity_pairA_pairB h hw,
      delParity_edge h hw x hx, if_neg hl, if_pos hk, add_zero]
    have hc : ¬ Kept w N (a (edge α a b t N x).1) (edge α a b t N x).2.2 := fun h' => hl ⟨hk, h'⟩
    rw [if_neg hc]

end Lemmas

/-! ### Following a kept strand across deleted copies -/

section Walk

variable {α a b : H → H} {t : H → Bool} {w : H → ℕ} {N : ℕ} (h : IsBase α a b t)
  (hw : IsWeight α a b w N)

/-- The dart `y` is reached from the dart `x` along a strand of the cable, and every crossing
passed on the way is a crossing with a deleted strand. -/
def Passes (w : H → ℕ) (x y : H × Fin N × Fin N) : Prop :=
  ∃ n : ℕ, (strandPerm h N ^ n) x = y ∧
    ∀ i < n, ¬ Live a w N (edge α a b t N ((strandPerm h N ^ i) x))

/-- Every dart is reached from itself. -/
theorem Passes.refl (x : H × Fin N × Fin N) : Passes h w x x :=
  ⟨0, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Two passages can be joined. -/
theorem Passes.trans {x y z : H × Fin N × Fin N} (h1 : Passes h w x y) (h2 : Passes h w y z) :
    Passes h w x z := by
  obtain ⟨n1, e1, p1⟩ := h1
  obtain ⟨n2, e2, p2⟩ := h2
  refine ⟨n2 + n1, ?_, ?_⟩
  · rw [pow_add, Perm.mul_apply, e1, e2]
  · intro i hi
    by_cases hlt : i < n1
    · exact p1 i hlt
    · have e : i = (i - n1) + n1 := by omega
      rw [e, pow_add, Perm.mul_apply, e1]
      exact p2 (i - n1) (by omega)

/-- One step across a crossing with a deleted strand. -/
theorem Passes.step (x : H × Fin N × Fin N) (hx : ¬ Live a w N (edge α a b t N x)) :
    Passes h w x (strandPerm h N x) := by
  refine ⟨1, by rw [pow_one], ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  exact hx

include hw

/-- Inside a grid a kept strand passes the copies before it that are all deleted. -/
theorem passes_row (d : H) (R : Fin N) : ∀ (k : ℕ) (S : Fin N) (hk : k ≤ (S : ℕ)),
    (∀ j : Fin N, (S : ℕ) - k ≤ (j : ℕ) → (j : ℕ) < S → ¬ Kept w N (a d) j) →
    Passes h w (d, R, S) (d, R, ⟨S - k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro S _ _
    exact Passes.refl h _
  | succ k ih =>
    intro S hk hdel
    have hs : (S : ℕ) ≠ 0 := by omega
    have e1 : edge α a b t N (d, R, S) =
        (a (b d), R.rev, ⟨N - S, Nat.sub_lt S.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    have hnl : ¬ Live a w N (edge α a b t N (d, R, S)) := by
      rw [e1]
      rintro ⟨_, h2⟩
      have h3 : Kept w N (a (a (b d))) ⟨N - S, Nat.sub_lt S.pos (Nat.pos_of_ne_zero hs)⟩ := h2
      rw [h.a_a, kept_congr (hw.w_b h d), ← kept_rev hw] at h3
      refine hdel _ ?_ ?_ h3
      · rw [Fin.val_rev]
        simp only
        omega
      · rw [Fin.val_rev]
        simp only
        have := S.isLt
        omega
    have h1 := Passes.step h (d, R, S) hnl
    rw [strandPerm_of_ne_zero h N d R S hs] at h1
    have h2 := ih ⟨S - 1, by omega⟩ (by simp only; omega) (by
      intro j hj1 hj2
      simp only at hj1 hj2
      exact hdel j (by omega) (by omega))
    have e2 : (⟨((⟨(S : ℕ) - 1, by omega⟩ : Fin N) : ℕ) - k, by simp only; omega⟩ : Fin N) =
        ⟨(S : ℕ) - (k + 1), by omega⟩ := Fin.ext (by simp only; omega)
    rw [e2] at h2
    exact h1.trans h h2

omit hw in
/-- From the side of a grid a strand passes to the far side of the next grid when the first copy
met there is deleted. -/
theorem passes_arc (d : H) (R S : Fin N) (hS : (S : ℕ) = 0)
    (hdel : ¬ Kept w N (a (α d)) S) :
    Passes h w (d, R, S) (a (b (α d)), (flip α t N d R).rev, ⟨N - 1, by omega⟩) := by
  have e1 : edge α a b t N (d, R, S) = (α d, flip α t N d R, S) := dif_pos hS
  have hnl : ¬ Live a w N (edge α a b t N (d, R, S)) := by
    rw [e1]
    exact fun h' => hdel h'.2
  have h1 := Passes.step h (d, R, S) hnl
  rwa [strandPerm_of_eq_zero h N d R S hS] at h1

include h in
omit hw in
/-- The position reached after an arc and the passage across a grid, written with the side bits:
the copy is counted from the other side exactly when the side bit changes. -/
theorem flip_rev_eq (d : H) (R : Fin N) :
    (flip α t N d R).rev = if t d = t (a (b (α d))) then R else R.rev := by
  unfold flip
  rw [t_ab h]
  by_cases e : t d = t (α d)
  · rw [if_pos e, if_pos e, Fin.rev_rev]
  · rw [if_neg e, if_neg e]

/-- **Passage across deleted copies.**  Let a kept copy of a strand leave a grid at the dart `d`,
and suppose that of the strands it meets next exactly the first `j` are deleted altogether.  Then
the copy passes only crossings with deleted strands until its arc leads to a live dart at the
crossing after these, in the grid of `α (σ^j d)`, where `σ` is one step along a strand of the base
diagram: in the first kept column, and in the row `R` or its mirror image according to the side
bits of `d` and of that dart. -/
theorem exists_passes (j : ℕ) : ∀ (d : H) (R S : Fin N), (S : ℕ) = 0 → Kept w N d R →
    (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) →
    0 < w (a (α ((fun e => a (b (α e)))^[j] d))) →
    ∃ v, Passes h w (d, R, S) v ∧
      (edge α a b t N v).1 = α ((fun e => a (b (α e)))^[j] d) ∧
      (edge α a b t N v).2.1 =
        (if t d = t (α ((fun e => a (b (α e)))^[j] d)) then R.rev else R) ∧
      ((edge α a b t N v).2.2 : ℕ) = margin w N (a (α ((fun e => a (b (α e)))^[j] d))) := by
  induction j with
  | zero =>
    intro d R S hS hR _ hpos
    simp only [Function.iterate_zero, id_eq] at hpos ⊢
    have hm := hw.two_mul_margin (a (α d))
    by_cases h0 : margin w N (a (α d)) = 0
    · refine ⟨(d, R, S), Passes.refl h _, ?_⟩
      have e1 : edge α a b t N (d, R, S) = (α d, flip α t N d R, S) := dif_pos hS
      rw [e1]
      exact ⟨rfl, rfl, by rw [h0]; exact hS⟩
    · have hdel : ¬ Kept w N (a (α d)) S := by
        rintro ⟨h1, _⟩
        omega
      have h1 := passes_arc h d R S hS hdel
      have hN : 0 < N := S.pos
      have h2 := passes_row h hw (a (b (α d))) (flip α t N d R).rev
        (margin w N (a (α d)) - 1) ⟨N - 1, by omega⟩ (by simp only; omega) (by
          intro j hj1 _
          simp only at hj1
          rw [h.a_a, kept_congr (hw.w_b h (α d))]
          rintro ⟨_, h4⟩
          omega)
      have e3 : (⟨((⟨N - 1, by omega⟩ : Fin N) : ℕ) - (margin w N (a (α d)) - 1), by
          simp only; omega⟩ : Fin N) = ⟨N - margin w N (a (α d)), by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e3] at h2
      refine ⟨_, h1.trans h h2, ?_⟩
      have hne : ((⟨N - margin w N (a (α d)), by omega⟩ : Fin N) : ℕ) ≠ 0 := by
        simp only
        omega
      have e2 : edge α a b t N (a (b (α d)), (flip α t N d R).rev,
          ⟨N - margin w N (a (α d)), by omega⟩) =
          (a (b (a (b (α d)))), (flip α t N d R).rev.rev,
            ⟨N - (N - margin w N (a (α d))), by omega⟩) := dif_neg hne
      rw [e2]
      refine ⟨ab_ab h (α d), Fin.rev_rev _, ?_⟩
      simp only
      omega
  | succ j ih =>
    intro d R S hS hR hzero hpos
    have hw0 : w (a (α d)) = 0 := hzero 0 (Nat.succ_pos j)
    have hN : 0 < N := S.pos
    have hdel : ∀ s : Fin N, ¬ Kept w N (a (α d)) s := by
      rintro s ⟨h1, h2⟩
      omega
    have h1 := passes_arc h d R S hS (hdel S)
    have h2 := passes_row h hw (a (b (α d))) (flip α t N d R).rev (N - 1) ⟨N - 1, by omega⟩
      (by simp only; omega) (by
        intro s _ _
        rw [h.a_a, kept_congr (hw.w_b h (α d))]
        exact hdel s)
    have hR' : Kept w N (a (b (α d))) (flip α t N d R).rev := by
      rw [kept_congr (hw.w_ab (α d)), kept_congr (hw.w_α d), kept_rev hw]
      unfold flip
      split_ifs
      · exact (kept_rev hw d R).mpr hR
      · exact hR
    obtain ⟨v, hv, hv1, hv2, hv3⟩ := ih (a (b (α d))) (flip α t N d R).rev
      ⟨((⟨N - 1, by omega⟩ : Fin N) : ℕ) - (N - 1), by simp only; omega⟩ (by simp only; omega)
      hR' (fun i hi => by
        have := hzero (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this) (by
        rwa [Function.iterate_succ_apply] at hpos)
    refine ⟨v, (h1.trans h h2).trans h hv, ?_, ?_, ?_⟩
    · rw [hv1, Function.iterate_succ_apply]
    · rw [hv2, Function.iterate_succ_apply, flip_rev_eq h]
      generalize t (α ((fun e => a (b (α e)))^[j] (a (b (α d))))) = u
      by_cases e1 : t d = t (a (b (α d)))
      · rw [if_pos e1, ← e1]
      · rw [if_neg e1, Fin.rev_rev]
        by_cases e2 : t (a (b (α d))) = u
        · rw [if_pos e2, if_neg (fun e3 => e1 (e3.trans e2.symm))]
        · rw [if_neg e2, if_pos]
          revert e1 e2
          cases t d <;> cases t (a (b (α d))) <;> cases u <;> simp
    · rw [hv3, Function.iterate_succ_apply]

end Walk

/-! ### The first return to the crossings of kept strands -/

section FirstReturn

variable {α a b : H → H} {t : H → Bool} {w : H → ℕ} {N : ℕ} (h : IsBase α a b t)
  (hw : IsWeight α a b w N)

/-- Along a passage across crossings with deleted strands, the steps after the deletion are the
steps along the strand. -/
theorem delStepPerm_pow_of_passes (x : H × Fin N × Fin N) (n : ℕ)
    (hp : ∀ i < n, ¬ Live a w N (edge α a b t N ((strandPerm h N ^ i) x))) :
    ∀ i ≤ n, (delStepPerm h hw ^ i) x = (strandPerm h N ^ i) x := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
    exact delStepPerm_of_not_live h hw _ (hp i (by omega))

include hw in
/-- A dart reached by a step along a strand across a crossing with a deleted strand is not
live. -/
theorem not_live_strandPerm (x : H × Fin N × Fin N) (hx : ¬ Live a w N (edge α a b t N x)) :
    ¬ Live a w N (strandPerm h N x) := by
  rw [strandPerm_apply]
  exact fun h' => hx ((live_pairA_pairB h hw _).mp h')

/-- **First return.**  Let the darts at the crossings of kept strands be the image of a set `G`
under `Ψ`, let `p` on `G` correspond to the smoothing by `a`, and let `e` on `G` correspond to
the arcs of the cable after the deletion: inside a block of kept copies `e` is the arc of the
cable, and from the side of a block it leads to the side of the block at the next crossing
`next d` along the strand at which the other strand is kept.  Then, for every `x`, the curve
after the deletion through `Ψ x` first returns to the image of `Ψ` at `Ψ (p (e x))`. -/
theorem first_return {G : Type*} (Ψ : G → H × Fin N × Fin N) (e p : G → G) (next : H → H)
    (hΨ : ∀ x, Live a w N (Ψ x)) (hp : ∀ x, Ψ (p x) = pairA a N (Ψ x))
    (he : ∀ x, ((Ψ x).2.2 : ℕ) ≠ margin w N (a (Ψ x).1) → Ψ (e x) = edge α a b t N (Ψ x))
    (he' : ∀ x, ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1) →
      (Ψ (e x)).1 = next (Ψ x).1 ∧
      (Ψ (e x)).2.1 = (if t (Ψ x).1 = t (next (Ψ x).1) then (Ψ x).2.1.rev else (Ψ x).2.1) ∧
      ((Ψ (e x)).2.2 : ℕ) = margin w N (a (next (Ψ x).1)))
    (hnext : ∀ d, 0 < w d → 0 < w (a d) →
      ∃ j, (∀ i < j, w (a (α ((fun e => a (b (α e)))^[i] d))) = 0) ∧
        0 < w (a (α ((fun e => a (b (α e)))^[j] d))) ∧
        next d = α ((fun e => a (b (α e)))^[j] d))
    (x : G) :
    ∃ n : ℕ, 0 < n ∧ (delStepPerm h hw ^ n) (Ψ x) = Ψ (p (e x)) ∧
      ∀ i : ℕ, 0 < i → i < n → ¬ Live a w N ((delStepPerm h hw ^ i) (Ψ x)) := by
  by_cases hS : ((Ψ x).2.2 : ℕ) = margin w N (a (Ψ x).1)
  · obtain ⟨hk1, hk2⟩ := hΨ x
    obtain ⟨e1, e2, e3⟩ := he' x hS
    generalize hΨx : Ψ x = y at hk1 hk2 e1 e2 e3 hS
    obtain ⟨d, R, S⟩ := y
    simp only at hk1 hk2 e1 e2 e3 hS
    have hwd : 0 < w d := by
      obtain ⟨h1, h2⟩ := hk1
      omega
    have hwa : 0 < w (a d) := by
      obtain ⟨h1, h2⟩ := hk2
      omega
    obtain ⟨j, hj1, hj2, hj3⟩ := hnext d hwd hwa
    have h1 := passes_row h hw d R (S : ℕ) S le_rfl (by
      intro s _ hs
      rintro ⟨h3, _⟩
      omega)
    obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_passes h hw j d R ⟨(S : ℕ) - S, by omega⟩
      (by simp only; omega) hk1 hj1 hj2
    obtain ⟨n, hn, hpass⟩ := h1.trans h hv
    have hev : edge α a b t N v = Ψ (e x) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
      · rw [hv1, e1, hj3]
      · rw [hv2, e2, hj3]
      · rw [hv3, e3, hj3]
    have hlive : Live a w N (edge α a b t N v) := by
      rw [hev]
      exact hΨ (e x)
    have hpow := delStepPerm_pow_of_passes h hw (d, R, S) n hpass
    refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
    · rw [pow_succ', Perm.mul_apply, hpow n le_rfl, hn, delStepPerm_of_live h hw v hlive,
        stepPerm_apply, hev, hp]
    · intro i hi0 hin
      rw [hpow i (by omega)]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ', Perm.mul_apply]
      exact not_live_strandPerm h hw _ (hpass i' (by omega))
  · refine ⟨1, Nat.one_pos, ?_, fun i hi0 hi1 => absurd hi1 (by omega)⟩
    have hlive : Live a w N (edge α a b t N (Ψ x)) := by
      rw [← he x hS]
      exact hΨ (e x)
    rw [pow_one, delStepPerm_of_live h hw _ hlive, stepPerm_apply, ← he x hS, hp]

end FirstReturn

end Cable

end StateCircles
