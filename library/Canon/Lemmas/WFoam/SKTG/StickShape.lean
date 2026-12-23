import Canon.Lemmas.WFoam.SKTG.WireRename
import Canon.Lemmas.WFoam.SKTG.Cut
import Canon.Lemmas.WFoam.ToFoamMove
import Canon.Lemmas.WFoam.WireOnPart

/-!
# Sticking a diagram with one end onto a diagram, by wiring diagrams

Both diagrams have their closed components cut open. A pair of ends of the first one, the place
of the stick-on, and the first end of the second one are joined to the three edges of a vertex,
each of which may carry marks; the remaining pairs of the second diagram come before those of
the first.

## Main definitions

* `WFoamB.Diagram.pairs`: the directions of pairs of ends.
* `WFoamB.StickShape`: the shapes of the two diagrams and of the vertex.
* `WFoamB.StickShape.closing`: the closing step of the stick-on.
* `WFoamB.StickShape.stickRewire`: the same by wiring diagrams, linearly.

## Main results

* `WFoamB.StickShape.exists_stick_steps`, `WFoamB.StickShape.stickRewire_of`: the wiring
  diagrams give the closing step.
-/

namespace WFoamB

open Diagram ChordRel ArrowFlow

namespace Diagram

/-- The directions of `p` pairs of ends, of which the first is a stop. -/
def pairs (p : ℕ) : List Bool :=
  (List.replicate p [true, false]).flatten

@[simp] theorem length_pairs (p : ℕ) : (pairs p).length = 2 * p := by
  simp [pairs, List.length_flatten, List.map_replicate, List.sum_replicate, Nat.mul_comm]

/-- The direction of an end of the pairs. -/
theorem getD_pairs (p i : ℕ) :
    (pairs p).getD i false = decide (i < 2 * p ∧ i % 2 = 0) := by
  induction p generalizing i with
  | zero => simp [pairs]
  | succ p ih =>
    rw [show pairs (p + 1) = true :: false :: pairs p by simp [pairs, List.replicate_succ]]
    rcases i with - | - | i
    · simp
    · simp
    · rw [List.getD_cons_succ, List.getD_cons_succ, ih]
      exact decide_eq_decide.2 (by omega)

/-- The direction of an end in a list followed by pairs. -/
theorem getD_append_pairs (l : List Bool) (p i : ℕ) :
    (l ++ pairs p).getD i false =
      if i < l.length then l.getD i false
        else decide (i < l.length + 2 * p ∧ (i - l.length) % 2 = 0) := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega), getD_pairs]
    exact decide_eq_decide.2 (by omega)

end Diagram

/-- The shapes of a stick-on: the directions `bd` of the tangle ends of the first diagram and
the numbers of its pairs below and above the place of the stick-on, the direction `β` of the
first end of the second diagram and its number of pairs, and the sign of the vertex with the
legs of the edge that arrives, of the one that leaves and of the second diagram. -/
structure StickShape where
  /-- The directions of the tangle ends of the first diagram. -/
  bd : List Bool
  /-- The pairs of the first diagram below the place of the stick-on. -/
  below : ℕ
  /-- The pairs of the first diagram above the place of the stick-on. -/
  above : ℕ
  /-- The pairs of the second diagram. -/
  inner : ℕ
  /-- Whether the edge of the second diagram stops at its first end. -/
  β : Bool
  /-- The sign of the vertex. -/
  tv : Bool
  /-- The leg of the edge that arrives. -/
  la : Leg
  /-- The leg of the edge that leaves. -/
  lb : Leg
  /-- The leg of the second diagram. -/
  lS : Leg
  /-- They are the three legs. -/
  legs : [la, lb, lS].Perm [0, 1, 2]

namespace StickShape

variable (S : StickShape)

/-- The first of the two ends at the place of the stick-on. -/
def place : ℕ :=
  S.bd.length + 2 * S.below

/-- The number of tangle ends of the first diagram, which is the number of the first end of the
second one. -/
def endsA : ℕ :=
  S.bd.length + 2 * (S.below + 1 + S.above)

/-- The directions of the ends of the first diagram. -/
def bdA : List Bool :=
  S.bd ++ pairs (S.below + 1 + S.above)

/-- The directions of the ends of the second diagram. -/
def bdB : List Bool :=
  S.β :: pairs S.inner

/-- The directions of the ends of the result. -/
def out : List Bool :=
  S.bd ++ pairs (S.inner + S.below + S.above)

/-- The number of tangle ends of the result. -/
def endsC : ℕ :=
  S.bd.length + 2 * (S.inner + S.below + S.above)

/-- The directions of the ends of the result and of the two ends joined at the place. -/
def out1 : List Bool :=
  S.out ++ [true, false]

/-- The same with the two ends joined at the leaving edge. -/
def out2 : List Bool :=
  S.out1 ++ [true, false]

/-- The same with the two ends joined at the second diagram. -/
def out3 : List Bool :=
  S.out2 ++ [true, false]

/-- The new numbers of the tangle ends of the two diagrams and the vertex, side by side: the
ends that are to be joined come last, in pairs of a stop and a start. -/
def perm (i : ℕ) : ℕ :=
  if i < S.bd.length then i
  else if i < S.place then i + 2 * S.inner
  else if i = S.place then S.endsC
  else if i = S.place + 1 then S.endsC + 3
  else if i < S.endsA then i + 2 * S.inner - 2
  else if i = S.endsA then (if S.β then S.endsC + 4 else S.endsC + 5)
  else if i < S.endsA + 1 + 2 * S.inner then S.bd.length + (i - (S.endsA + 1))
  else if i = S.endsA + 1 + 2 * S.inner then S.endsC + 1
  else if i = S.endsA + 1 + 2 * S.inner + 1 then S.endsC + 2
  else if i = S.endsA + 1 + 2 * S.inner + 2 then (if S.β then S.endsC + 5 else S.endsC + 4)
  else i

/-- The inverse of `WFoamB.StickShape.perm`. -/
def permInv (j : ℕ) : ℕ :=
  if j < S.bd.length then j
  else if j < S.bd.length + 2 * S.inner then j - S.bd.length + S.endsA + 1
  else if j < S.place + 2 * S.inner then j - 2 * S.inner
  else if j < S.endsC then j + 2 - 2 * S.inner
  else if j = S.endsC then S.place
  else if j = S.endsC + 1 then S.endsA + 1 + 2 * S.inner
  else if j = S.endsC + 2 then S.endsA + 1 + 2 * S.inner + 1
  else if j = S.endsC + 3 then S.place + 1
  else if j = S.endsC + 4 then (if S.β then S.endsA else S.endsA + 1 + 2 * S.inner + 2)
  else (if S.β then S.endsA + 1 + 2 * S.inner + 2 else S.endsA)

@[simp] theorem length_bdA : S.bdA.length = S.endsA := by
  simp [bdA, endsA]

@[simp] theorem length_bdB : S.bdB.length = 1 + 2 * S.inner := by
  simp [bdB, Nat.add_comm]

@[simp] theorem length_out : S.out.length = S.endsC := by
  simp [out, endsC]

/-- The values of the renumbering, region by region. -/
theorem perm_cases {k : ℕ} (hk : k < S.endsC + 6) :
    (k < S.bd.length ∧ S.perm k = k) ∨
    (S.bd.length ≤ k ∧ k < S.place ∧ S.perm k = k + 2 * S.inner) ∨
    (k = S.place ∧ S.perm k = S.endsC) ∨
    (k = S.place + 1 ∧ S.perm k = S.endsC + 3) ∨
    (S.place + 2 ≤ k ∧ k < S.endsA ∧ S.perm k = k + 2 * S.inner - 2) ∨
    (k = S.endsA ∧ S.perm k = if S.β then S.endsC + 4 else S.endsC + 5) ∨
    (S.endsA < k ∧ k < S.endsA + 1 + 2 * S.inner ∧
      S.perm k = S.bd.length + (k - (S.endsA + 1))) ∨
    (k = S.endsA + 1 + 2 * S.inner ∧ S.perm k = S.endsC + 1) ∨
    (k = S.endsA + 1 + 2 * S.inner + 1 ∧ S.perm k = S.endsC + 2) ∨
    (k = S.endsA + 1 + 2 * S.inner + 2 ∧
      S.perm k = if S.β then S.endsC + 5 else S.endsC + 4) := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  unfold perm
  generalize S.endsA = N, S.endsC = M, S.place = x, S.bd.length = n at *
  by_cases h1 : k < n
  · exact Or.inl ⟨h1, if_pos h1⟩
  refine Or.inr ?_
  rw [if_neg h1]
  by_cases h2 : k < x
  · exact Or.inl ⟨by omega, h2, if_pos h2⟩
  refine Or.inr ?_
  rw [if_neg h2]
  by_cases h3 : k = x
  · exact Or.inl ⟨h3, if_pos h3⟩
  refine Or.inr ?_
  rw [if_neg h3]
  by_cases h4 : k = x + 1
  · exact Or.inl ⟨h4, if_pos h4⟩
  refine Or.inr ?_
  rw [if_neg h4]
  by_cases h5 : k < N
  · exact Or.inl ⟨by omega, h5, if_pos h5⟩
  refine Or.inr ?_
  rw [if_neg h5]
  by_cases h6 : k = N
  · exact Or.inl ⟨h6, if_pos h6⟩
  refine Or.inr ?_
  rw [if_neg h6]
  by_cases h7 : k < N + 1 + 2 * S.inner
  · exact Or.inl ⟨by omega, h7, if_pos h7⟩
  refine Or.inr ?_
  rw [if_neg h7]
  by_cases h8 : k = N + 1 + 2 * S.inner
  · exact Or.inl ⟨h8, if_pos h8⟩
  refine Or.inr ?_
  rw [if_neg h8]
  by_cases h9 : k = N + 1 + 2 * S.inner + 1
  · exact Or.inl ⟨h9, if_pos h9⟩
  exact Or.inr ⟨by omega, by rw [if_neg h9, if_pos (by omega)]⟩

/-- The values of the inverse, region by region. -/
theorem permInv_cases {j : ℕ} (hj : j < S.endsC + 6) :
    (j < S.bd.length ∧ S.permInv j = j) ∨
    (S.bd.length ≤ j ∧ j < S.bd.length + 2 * S.inner ∧
      S.permInv j = j - S.bd.length + S.endsA + 1) ∨
    (S.bd.length + 2 * S.inner ≤ j ∧ j < S.place + 2 * S.inner ∧
      S.permInv j = j - 2 * S.inner) ∨
    (S.place + 2 * S.inner ≤ j ∧ j < S.endsC ∧ S.permInv j = j + 2 - 2 * S.inner) ∨
    (j = S.endsC ∧ S.permInv j = S.place) ∨
    (j = S.endsC + 1 ∧ S.permInv j = S.endsA + 1 + 2 * S.inner) ∨
    (j = S.endsC + 2 ∧ S.permInv j = S.endsA + 1 + 2 * S.inner + 1) ∨
    (j = S.endsC + 3 ∧ S.permInv j = S.place + 1) ∨
    (j = S.endsC + 4 ∧
      S.permInv j = if S.β then S.endsA else S.endsA + 1 + 2 * S.inner + 2) ∨
    (j = S.endsC + 5 ∧
      S.permInv j = if S.β then S.endsA + 1 + 2 * S.inner + 2 else S.endsA) := by
  unfold permInv
  generalize S.endsA = N, S.endsC = M, S.place = x, S.bd.length = n at *
  by_cases h1 : j < n
  · exact Or.inl ⟨h1, if_pos h1⟩
  refine Or.inr ?_
  rw [if_neg h1]
  by_cases h2 : j < n + 2 * S.inner
  · exact Or.inl ⟨by omega, h2, if_pos h2⟩
  refine Or.inr ?_
  rw [if_neg h2]
  by_cases h3 : j < x + 2 * S.inner
  · exact Or.inl ⟨by omega, h3, if_pos h3⟩
  refine Or.inr ?_
  rw [if_neg h3]
  by_cases h4 : j < M
  · exact Or.inl ⟨by omega, h4, if_pos h4⟩
  refine Or.inr ?_
  rw [if_neg h4]
  by_cases h5 : j = M
  · exact Or.inl ⟨h5, if_pos h5⟩
  refine Or.inr ?_
  rw [if_neg h5]
  by_cases h6 : j = M + 1
  · exact Or.inl ⟨h6, if_pos h6⟩
  refine Or.inr ?_
  rw [if_neg h6]
  by_cases h7 : j = M + 2
  · exact Or.inl ⟨h7, if_pos h7⟩
  refine Or.inr ?_
  rw [if_neg h7]
  by_cases h8 : j = M + 3
  · exact Or.inl ⟨h8, if_pos h8⟩
  refine Or.inr ?_
  rw [if_neg h8]
  by_cases h9 : j = M + 4
  · exact Or.inl ⟨h9, if_pos h9⟩
  exact Or.inr ⟨by omega, if_neg h9⟩

/-- The directions of the ends before the renumbering. -/
theorem getD_ins (k : ℕ) (hk : k < S.endsC + 6) :
    [S.bdA, S.bdB, [false, true, !S.β]].flatten.getD k false =
      if k < S.bd.length then S.bd.getD k false
      else if k < S.endsA then decide ((k - S.bd.length) % 2 = 0)
      else if k = S.endsA then S.β
      else if k < S.endsA + 1 + 2 * S.inner then decide ((k - (S.endsA + 1)) % 2 = 0)
      else [false, true, !S.β].getD (k - (S.endsA + 1 + 2 * S.inner)) false := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  by_cases h1 : k < S.endsA
  · rw [List.getD_append _ _ _ _ (by rwa [length_bdA]), bdA, getD_append_pairs]
    by_cases h0 : k < S.bd.length
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_pos h1]
      exact decide_eq_decide.2 (by omega)
  rw [if_neg (by omega), if_neg h1, List.getD_append_right _ _ _ _ (by rw [length_bdA]; omega),
    length_bdA]
  by_cases h2 : k < S.endsA + 1 + 2 * S.inner
  · rw [List.getD_append _ _ _ _ (by rw [length_bdB]; omega)]
    by_cases h3 : k = S.endsA
    · rw [if_pos h3, h3, Nat.sub_self, bdB, List.getD_cons_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, k = S.endsA + (i + 1) := ⟨k - S.endsA - 1, by omega⟩
      rw [if_neg h3, if_pos h2, Nat.add_sub_cancel_left, bdB, List.getD_cons_succ, getD_pairs]
      exact decide_eq_decide.2 (by omega)
  · rw [if_neg (by omega), if_neg h2,
      List.getD_append_right _ _ _ _ (by rw [length_bdB]; omega), length_bdB]
    congr 1
    omega

/-- The directions of the ends after the renumbering. -/
theorem getD_slots (j : ℕ) (hj : j < S.endsC + 6) :
    S.out3.getD j false =
      if j < S.bd.length then S.bd.getD j false
      else if j < S.endsC then decide ((j - S.bd.length) % 2 = 0)
      else decide ((j - S.endsC) % 2 = 0) := by
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  rw [show S.out3 = S.out ++ [true, false, true, false, true, false] by
    simp [out3, out2, out1]]
  by_cases h : j < S.endsC
  · rw [List.getD_append _ _ _ _ (by rwa [length_out]), out, getD_append_pairs]
    by_cases h0 : j < S.bd.length
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_pos h]
      exact decide_eq_decide.2 (by omega)
  · rw [List.getD_append_right _ _ _ _ (by rw [length_out]; omega), length_out,
      if_neg (by omega), if_neg h,
      show [true, false, true, false, true, false] = pairs 3 from rfl, getD_pairs]
    exact decide_eq_decide.2 (by omega)

/-- The renumbering keeps to the range. -/
theorem perm_lt {k : ℕ} (hk : k < S.endsC + 6) : S.perm k < S.endsC + 6 := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  rcases S.perm_cases hk with h | h | h | h | h | h | h | h | h | h <;> cases hb : S.β <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h) <;> omega

/-- The inverse keeps to the range. -/
theorem permInv_lt {j : ℕ} (hj : j < S.endsC + 6) : S.permInv j < S.endsC + 6 := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  rcases S.permInv_cases hj with h | h | h | h | h | h | h | h | h | h <;> cases hb : S.β <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h) <;> omega

/-- The inverse undoes the renumbering. -/
theorem permInv_perm {k : ℕ} (hk : k < S.endsC + 6) : S.permInv (S.perm k) = k := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hlt := S.perm_lt hk
  cases hb : S.β <;>
    rcases S.perm_cases hk with h | h | h | h | h | h | h | h | h | h <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h) <;>
    rcases S.permInv_cases hlt with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h') <;> omega

/-- The renumbering undoes the inverse. -/
theorem perm_permInv {j : ℕ} (hj : j < S.endsC + 6) : S.perm (S.permInv j) = j := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hlt := S.permInv_lt hj
  cases hb : S.β <;>
    rcases S.permInv_cases hj with h | h | h | h | h | h | h | h | h | h <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h) <;>
    rcases S.perm_cases hlt with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    (try simp only [hb, Bool.false_eq_true, if_false, if_true] at h') <;> omega

/-- The renumbering of the tangle ends is a renumbering. -/
theorem isRenumbering_perm :
    IsRenumbering [S.bdA, S.bdB, [false, true, !S.β]] S.out3 S.perm S.permInv := by
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hl : S.out3.length = S.endsC + 6 := by simp [out3, out2, out1]
  refine ⟨by simp [out3, out2, out1]; omega, fun k hk => ?_, fun k hk => ?_,
    fun k hk => S.permInv_perm (hl ▸ hk),
    fun k hk => S.perm_permInv (hl ▸ hk), fun k hk => ?_⟩ <;> rw [hl] at hk
  · rw [hl]
    exact S.perm_lt hk
  · rw [hl]
    exact S.permInv_lt hk
  · have hlt := S.perm_lt hk
    rw [S.getD_slots _ hlt, S.getD_ins k hk]
    rcases S.perm_cases hk with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ |
      ⟨h, h', e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · rw [if_pos h, if_pos h]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      exact decide_eq_decide.2 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact decide_eq_decide.2 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact decide_eq_decide.2 (by omega)
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      exact decide_eq_decide.2 (by omega)
    · subst h
      conv_rhs => rw [if_neg (by omega), if_neg (lt_irrefl _), if_pos rfl]
      cases S.β <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        rw [if_neg (by omega), if_neg (by omega)] <;> simp
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
      exact decide_eq_decide.2 (by omega)
    all_goals
      subst h
      conv_rhs => rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [Nat.sub_self, Nat.add_sub_cancel_left]
      cases S.β <;> (try simp only [Bool.false_eq_true, if_false, if_true]) <;>
        rw [if_neg (by omega), if_neg (by omega)] <;> simp

/-- The names of the ends after the stick-on, with the new vertex numbered `nv`. -/
def ren (nv : ℕ) (e : End) : End :=
  if e = End.tangle S.place then End.leg nv S.la
  else if e = End.tangle (S.place + 1) then End.leg nv S.lb
  else if e = End.tangle S.endsA then End.leg nv S.lS
  else End.map S.perm id id e

/-- The closing step of the stick-on onto diagrams with the vertices `vs`. -/
def closing (vs : List Bool) : Closing :=
  ⟨[], S.ren vs.length, S.endsC, vs ++ [S.tv]⟩

/-- The vertex with the marks `wx`, `wy`, `ws` on its edges, each from the start. -/
def vertexDiagram {σ : Type} (wx wy ws : List Mark) (cs : List σ) : Diagram σ :=
  Diagram.mk 3 [S.tv] 0
    [(End.tangle 0, wx, End.leg 0 S.la), (End.leg 0 S.lb, wy, End.tangle 1),
      if S.β then (End.tangle 2, ws, End.leg 0 S.lS) else (End.leg 0 S.lS, ws, End.tangle 2)]
    [] cs

/-- The marks of the edges of the vertex, read from the ends that they are joined to. -/
def words (wx wy ws : List Mark) (e : End) : List Mark :=
  if e = End.tangle S.place then wx.reverse
  else if e = End.tangle (S.place + 1) then wy
  else if e = End.tangle S.endsA then (if S.β then ws.reverse else ws)
  else []

/-- The two diagrams with the marks of the vertex moved onto them. -/
def marked {σ : Type} (A b : Diagram σ) (wx wy ws : List Mark) (cs : List σ) : Diagram σ :=
  (juxt A b).dress (fun z => [z])
    (S.words (wx.map (Mark.map (· + (juxt A b).chords.length)))
      (wy.map (Mark.map (· + (juxt A b).chords.length)))
      (ws.map (Mark.map (· + (juxt A b).chords.length))))
    ((juxt A b).chords ++ cs)

variable (K : Type*) [Field K]

/-- The stick-on by wiring diagrams, on the two diagrams and the vertex side by side. -/
noncomputable def stickRewire : ArrowSpace.Raw K true →ₗ[K] ArrowSpace.Raw K true :=
  ArrowSpace.rewire K true
      (glueLastWiring [S.out1] S.out (ArrowSpace.isGlueLast_append S.out)) ∘ₗ
    ArrowSpace.rewire K true
      (glueLastWiring [S.out2] S.out1 (ArrowSpace.isGlueLast_append S.out1)) ∘ₗ
    ArrowSpace.rewire K true
      (glueLastWiring [S.out3] S.out2 (ArrowSpace.isGlueLast_append S.out2)) ∘ₗ
    ArrowSpace.rewire K true
      (passWiring [S.bdA, S.bdB, [false, true, !S.β]] S.out3 S.perm S.permInv
        S.isRenumbering_perm)

variable {K} {σ : Type} {A b : Diagram σ} {wx wy ws : List Mark} {cs : List σ}

/-- The new name of a tangle end. -/
theorem ren_tangle (nv k : ℕ) : S.ren nv (End.tangle k) =
    if k = S.place then End.leg nv S.la else if k = S.place + 1 then End.leg nv S.lb
    else if k = S.endsA then End.leg nv S.lS else End.tangle (S.perm k) := by
  unfold ren
  simp only [ChordRel.tangle_inj]
  rfl

/-- The marks put at a tangle end. -/
theorem words_tangle (k : ℕ) : S.words wx wy ws (End.tangle k) =
    if k = S.place then wx.reverse else if k = S.place + 1 then wy
    else if k = S.endsA then (if S.β then ws.reverse else ws) else [] := by
  simp only [words, ChordRel.tangle_inj]

/-- The boundary of the vertex. -/
theorem boundary_vertexDiagram :
    (S.vertexDiagram wx wy ws cs).boundary = [false, true, !S.β] := by
  unfold vertexDiagram Diagram.boundary
  cases S.β <;>
    simp [List.range_succ, isOut, strandInto, Diagram.leg_ne_tangle,
      ChordRel.tangle_inj, List.find?_cons]

/-- The bare vertex is valid. -/
theorem valid_bareVertex : (S.vertexDiagram [] [] [] ([] : List σ)).Valid := by
  refine ⟨?_, by cases hb : S.β <;> simp [vertexDiagram, Diagram.marks, Diagram.words, hb]⟩
  show (S.vertexDiagram [] [] [] ([] : List σ)).strandEnds.Perm _
  have hp := S.legs.map (End.leg 0)
  rw [List.perm_iff_count] at hp
  rw [List.perm_iff_count]
  intro e
  have := hp e
  cases hb : S.β <;>
    simp only [vertexDiagram, hb, Bool.false_eq_true, if_false, if_true, strandEnds, strands_mk,
      List.flatMap_cons, List.flatMap_nil, skeletonEnds, ends_mk, vertices_mk, caps_mk,
      List.length_singleton, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.count_cons, List.count_nil, List.append_nil,
      List.cons_append] at this ⊢ <;>
    omega

/-- A bare vertex puts no marks. -/
theorem marked_nil (A b : Diagram σ) : S.marked A b [] [] [] [] = juxt A b := by
  have hw : ∀ e, S.words [] [] [] e = [] := fun e => by
    unfold words
    split_ifs <;> rfl
  conv_rhs => rw [← mk_eta (juxt A b)]
  simp [marked, dress, hw]


/-- The two diagrams side by side have their boundaries one after the other. -/
theorem boundary_juxt_eq (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA)
    (hbb : b.boundary = S.bdB) : (juxt A b).boundary = S.bdA ++ S.bdB := by
  rw [boundary_juxt hA, hAb, hbb]

/-- Which ends are edges' starts and stops among those that the stick-on joins. -/
theorem isOut_joined (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA)
    (hbb : b.boundary = S.bdB) :
    (juxt A b).isOut (End.tangle S.place) = true ∧
      (juxt A b).isOut (End.tangle (S.place + 1)) = false ∧
      (juxt A b).isOut (End.tangle S.endsA) = S.β ∧
      (juxt A b).ends = S.endsA + 1 + 2 * S.inner := by
  have hJ := S.boundary_juxt_eq hA hAb hbb
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hn : (juxt A b).ends = S.endsA + 1 + 2 * S.inner := by
    rw [← Diagram.length_boundary, hJ]
    simp
    omega
  refine ⟨?_, ?_, ?_, hn⟩ <;> rw [← getD_boundary (by omega), hJ]
  · rw [List.getD_append _ _ _ _ (by rw [length_bdA]; omega), bdA, getD_append_pairs,
      if_neg (by omega)]
    exact decide_eq_true (by omega)
  · rw [List.getD_append _ _ _ _ (by rw [length_bdA]; omega), bdA, getD_append_pairs,
      if_neg (by omega)]
    exact decide_eq_false (by omega)
  · rw [List.getD_append_right _ _ _ _ (by rw [length_bdA]), length_bdA, Nat.sub_self, bdB,
      List.getD_cons_zero]

/-- The values of the renumbering on the ends of the two diagrams. -/
theorem perm_joined {k : ℕ} (hk : k < S.endsA + 1 + 2 * S.inner) :
    (k = S.place → S.perm k = S.endsC) ∧ (k = S.place + 1 → S.perm k = S.endsC + 3) ∧
      (k = S.endsA → S.perm k = if S.β then S.endsC + 4 else S.endsC + 5) ∧
      (k ≠ S.place → k ≠ S.place + 1 → k ≠ S.endsA → S.perm k < S.endsC) := by
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  rcases S.perm_cases (k := k) (by omega) with h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (exfalso; omega)
    | (refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun _ _ _ => ?_⟩ <;> omega)

/-- What the renumbering and the three gluings do to an edge of the two diagrams. -/
theorem glued_strand (hA : A.Valid) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) (nv : ℕ) (fx fy fs : List Mark) {s : Strand}
    (hs : s ∈ (juxt A b).strands) :
    (fun t : Strand =>
        if t.2.2 = End.tangle S.endsC then (t.1, t.2.1 ++ fx, End.leg nv S.la) else t)
      ((fun t : Strand => if t.1 = End.tangle (S.endsC + 3) then
          (End.leg nv S.lb, fy ++ t.2.1, t.2.2) else t)
        ((fun t : Strand => if S.β then
            (if t.2.2 = End.tangle (S.endsC + 4) then (t.1, t.2.1 ++ fs, End.leg nv S.lS) else t)
          else
            (if t.1 = End.tangle (S.endsC + 5) then (End.leg nv S.lS, fs ++ t.2.1, t.2.2) else t))
          (End.map S.perm id id s.1, s.2.1, End.map S.perm id id s.2.2))) =
      (S.ren nv s.1, S.words fx fy fs s.1 ++ s.2.1 ++ (S.words fx fy fs s.2.2).reverse,
        S.ren nv s.2.2) := by
  obtain ⟨hox, hoy, hoN, hn⟩ := S.isOut_joined hA.1 hAb hbb
  set C := juxt A b with hCdef
  have hJ : C.Valid := hA.juxt hb
  set π := End.map S.perm id id with hπ
  set G := S.words fx fy fs with hG
  have hstart :
      (s.1 = End.tangle (S.place + 1) ∧ π s.1 = End.tangle (S.endsC + 3) ∧
        S.ren nv s.1 = End.leg nv S.lb ∧ G s.1 = fy) ∨
      (s.1 = End.tangle S.endsA ∧ S.β = false ∧ π s.1 = End.tangle (S.endsC + 5) ∧
        S.ren nv s.1 = End.leg nv S.lS ∧ G s.1 = fs) ∨
      (π s.1 = S.ren nv s.1 ∧ G s.1 = [] ∧ π s.1 ≠ End.tangle (S.endsC + 3) ∧
        π s.1 ≠ End.tangle (S.endsC + 5)) := by
    rcases hse : s.1 with k | ⟨v, l⟩ | c
    · replace hse : s.1 = End.tangle k := hse
      have hk : k < C.ends := HasSkeleton.lt_ends_of_mem hJ.1 hs (Or.inl hse)
      obtain ⟨-, p2, p3, p4⟩ := S.perm_joined (hn ▸ hk)
      have hkx : k ≠ S.place := fun e => by
        obtain ⟨t, ht, hte⟩ := List.mem_map.1 (isOut_iff.1 hox)
        exact start_ne_stop_of_valid hJ hs ht
          ((hse.trans (congrArg End.tangle e)).trans hte.symm)
      by_cases hy : k = S.place + 1
      · exact Or.inl ⟨congrArg End.tangle hy, congrArg End.tangle (p2 hy),
          (S.ren_tangle nv k).trans ((if_neg hkx).trans (if_pos hy)),
          (S.words_tangle k).trans ((if_neg hkx).trans (if_pos hy))⟩
      by_cases hN : k = S.endsA
      · have hβ : S.β = false := by
          rw [← hoN, Bool.eq_false_iff]
          intro h
          obtain ⟨t, ht, hte⟩ := List.mem_map.1 (isOut_iff.1 h)
          exact start_ne_stop_of_valid hJ hs ht
            ((hse.trans (congrArg End.tangle hN)).trans hte.symm)
        exact Or.inr (Or.inl ⟨congrArg End.tangle hN, hβ,
          congrArg End.tangle ((p3 hN).trans (by rw [hβ]; rfl)),
          (S.ren_tangle nv k).trans ((if_neg hkx).trans ((if_neg hy).trans (if_pos hN))),
          (S.words_tangle k).trans ((if_neg hkx).trans ((if_neg hy).trans ((if_pos hN).trans
            (by rw [hβ]; rfl))))⟩)
      have := p4 hkx hy hN
      exact Or.inr (Or.inr
        ⟨((S.ren_tangle nv k).trans ((if_neg hkx).trans ((if_neg hy).trans (if_neg hN)))).symm,
          (S.words_tangle k).trans ((if_neg hkx).trans ((if_neg hy).trans (if_neg hN))),
          fun e => absurd (Sum.inl.inj e) (by omega), fun e => absurd (Sum.inl.inj e) (by omega)⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_, Diagram.leg_ne_tangle _ _ _, Diagram.leg_ne_tangle _ _ _⟩)
      · exact ((if_neg (Diagram.leg_ne_tangle v l _)).trans ((if_neg
          (Diagram.leg_ne_tangle v l _)).trans (if_neg (Diagram.leg_ne_tangle v l _)))).symm
      · exact (if_neg (Diagram.leg_ne_tangle v l _)).trans ((if_neg
          (Diagram.leg_ne_tangle v l _)).trans (if_neg (Diagram.leg_ne_tangle v l _)))
    · refine Or.inr (Or.inr ⟨?_, ?_, Diagram.cap_ne_tangle _ _, Diagram.cap_ne_tangle _ _⟩)
      · exact ((if_neg (Diagram.cap_ne_tangle c _)).trans ((if_neg
          (Diagram.cap_ne_tangle c _)).trans (if_neg (Diagram.cap_ne_tangle c _)))).symm
      · exact (if_neg (Diagram.cap_ne_tangle c _)).trans ((if_neg
          (Diagram.cap_ne_tangle c _)).trans (if_neg (Diagram.cap_ne_tangle c _)))
  have hstop :
      (s.2.2 = End.tangle S.place ∧ π s.2.2 = End.tangle S.endsC ∧
        S.ren nv s.2.2 = End.leg nv S.la ∧ (G s.2.2).reverse = fx) ∨
      (s.2.2 = End.tangle S.endsA ∧ S.β = true ∧ π s.2.2 = End.tangle (S.endsC + 4) ∧
        S.ren nv s.2.2 = End.leg nv S.lS ∧ (G s.2.2).reverse = fs) ∨
      (π s.2.2 = S.ren nv s.2.2 ∧ G s.2.2 = [] ∧ π s.2.2 ≠ End.tangle S.endsC ∧
        π s.2.2 ≠ End.tangle (S.endsC + 4)) := by
    rcases hse : s.2.2 with k | ⟨v, l⟩ | c
    · replace hse : s.2.2 = End.tangle k := hse
      have hk : k < C.ends := HasSkeleton.lt_ends_of_mem hJ.1 hs (Or.inr hse)
      obtain ⟨p1, -, p3, p4⟩ := S.perm_joined (hn ▸ hk)
      have hky : k ≠ S.place + 1 := fun e => by
        rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.trans (congrArg End.tangle e)⟩)] at hoy
        cases hoy
      by_cases hx : k = S.place
      · exact Or.inl ⟨congrArg End.tangle hx, congrArg End.tangle (p1 hx),
          (S.ren_tangle nv k).trans (if_pos hx),
          (congrArg List.reverse ((S.words_tangle k).trans (if_pos hx))).trans
            (List.reverse_reverse _)⟩
      by_cases hN : k = S.endsA
      · have hβ : S.β = true := by
          rw [← hoN]
          exact isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.trans (congrArg End.tangle hN)⟩)
        exact Or.inr (Or.inl ⟨congrArg End.tangle hN, hβ,
          congrArg End.tangle ((p3 hN).trans (by rw [hβ]; rfl)),
          (S.ren_tangle nv k).trans ((if_neg hx).trans ((if_neg hky).trans (if_pos hN))),
          (congrArg List.reverse ((S.words_tangle k).trans ((if_neg hx).trans ((if_neg hky).trans
            ((if_pos hN).trans (if_pos hβ)))))).trans (List.reverse_reverse _)⟩)
      have := p4 hx hky hN
      exact Or.inr (Or.inr
        ⟨((S.ren_tangle nv k).trans ((if_neg hx).trans ((if_neg hky).trans (if_neg hN)))).symm,
          (S.words_tangle k).trans ((if_neg hx).trans ((if_neg hky).trans (if_neg hN))),
          fun e => absurd (Sum.inl.inj e) (by omega), fun e => absurd (Sum.inl.inj e) (by omega)⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_, Diagram.leg_ne_tangle _ _ _, Diagram.leg_ne_tangle _ _ _⟩)
      · exact ((if_neg (Diagram.leg_ne_tangle v l _)).trans ((if_neg
          (Diagram.leg_ne_tangle v l _)).trans (if_neg (Diagram.leg_ne_tangle v l _)))).symm
      · exact (if_neg (Diagram.leg_ne_tangle v l _)).trans ((if_neg
          (Diagram.leg_ne_tangle v l _)).trans (if_neg (Diagram.leg_ne_tangle v l _)))
    · refine Or.inr (Or.inr ⟨?_, ?_, Diagram.cap_ne_tangle _ _, Diagram.cap_ne_tangle _ _⟩)
      · exact ((if_neg (Diagram.cap_ne_tangle c _)).trans ((if_neg
          (Diagram.cap_ne_tangle c _)).trans (if_neg (Diagram.cap_ne_tangle c _)))).symm
      · exact (if_neg (Diagram.cap_ne_tangle c _)).trans ((if_neg
          (Diagram.cap_ne_tangle c _)).trans (if_neg (Diagram.cap_ne_tangle c _)))
  rcases hstart with ⟨-, a1, a2, a3⟩ | ⟨-, hβ, a1, a2, a3⟩ | ⟨a2, a3, a4, a5⟩ <;>
    rcases hstop with ⟨-, c1, c2, c3⟩ | ⟨-, hβ', c1, c2, c3⟩ | ⟨c2, c3, c4, c5⟩ <;>
    cases hb' : S.β <;>
    simp_all [ChordRel.tangle_inj, Diagram.leg_ne_tangle]

/-- **The wiring diagrams give the closing step**, gluing after gluing. -/
theorem exists_stick_steps (hA : A.Valid) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) (hV : (S.vertexDiagram wx wy ws cs).Valid) :
    ∃ d₁ d₂ d₃ : Diagram σ, d₁.Valid ∧ d₂.Valid ∧ d₃.Valid ∧
      ((S.closing (juxt A b).vertices).finish (S.marked A b wx wy ws cs)).Valid ∧
      Same d₁ (Diagram.rewire (passWiring [S.bdA, S.bdB, [false, true, !S.β]] S.out3 S.perm
        S.permInv S.isRenumbering_perm) (juxt (juxt A b) (S.vertexDiagram wx wy ws cs))) ∧
      Same d₂ (Diagram.rewire
        (glueLastWiring [S.out3] S.out2 (ArrowSpace.isGlueLast_append S.out2)) d₁) ∧
      Same d₃ (Diagram.rewire
        (glueLastWiring [S.out2] S.out1 (ArrowSpace.isGlueLast_append S.out1)) d₂) ∧
      Same ((S.closing (juxt A b).vertices).finish (S.marked A b wx wy ws cs)) (Diagram.rewire
        (glueLastWiring [S.out1] S.out (ArrowSpace.isGlueLast_append S.out)) d₃) := by
  obtain ⟨hox, hoy, hoN, hn⟩ := S.isOut_joined hA.1 hAb hbb
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  set C := juxt A b with hCdef
  have hJ : C.Valid := hA.juxt hb
  set V := S.vertexDiagram wx wy ws cs with hVdef
  set D := juxt C V with hDdef
  have hD : D.Valid := hJ.juxt hV
  have hDb : D.boundary = [S.bdA, S.bdB, [false, true, !S.β]].flatten := by
    rw [hDdef, boundary_juxt hJ.1, S.boundary_juxt_eq hA.1 hAb hbb, hVdef,
      S.boundary_vertexDiagram]
    simp
  set π := End.map S.perm id id with hπ
  have hπl : ∀ v l, π (End.leg v l) = End.leg v l := fun v l => rfl
  have hπt : ∀ k, π (End.tangle k) = End.tangle (S.perm k) := fun k => rfl
  have h1 := strandPerm_rewire_passWiring S.isRenumbering_perm hD hDb
  set d1 := D.mapEnds π with hd1
  have v1 : d1.Valid := h1.symm.valid (hD.rewire _)
  have hl3 : S.out3.length = S.endsC + 6 := by simp [out3, out2, out1]
  have hDn : D.ends = S.endsC + 6 := by
    rw [← Diagram.length_boundary, hDb, S.isRenumbering_perm.1, hl3]
  have b1 : d1.boundary = [S.out3].flatten := by
    refine List.ext_getElem (by simp [Diagram.length_boundary, hd1, Diagram.mapEnds, hDn, hl3])
      fun j hj1 hj2 => ?_
    have hj : j < S.endsC + 6 := by simpa [hl3] using hj2
    have hk := S.permInv_lt hj
    rw [← List.getD_eq_getElem _ false hj1, ← List.getD_eq_getElem _ false hj2,
      getD_boundary (by simpa [hd1, Diagram.mapEnds, hDn] using hj), List.flatten_singleton,
      show j = S.perm (S.permInv j) from (S.perm_permInv hj).symm,
      S.isRenumbering_perm.2.2.2.2.2 _ (by rwa [hl3]), ← hDb, getD_boundary (by omega),
      Bool.eq_iff_iff, isOut_iff, isOut_iff, hd1,
      show (D.mapEnds π).stops = D.stops.map π from stops_mapEnds _ _, List.mem_map]
    constructor
    · rintro ⟨e, he, hee⟩
      rcases e with k | ⟨v, l⟩ | c
      · have hk' : k < S.endsC + 6 := hDn ▸ tangle_lt_of_mem
          (hD.1.subset (mem_strandEnds_of_mem_stops he))
        have he' : S.perm k = S.perm (S.permInv j) := Sum.inl.inj hee
        have := congrArg S.permInv he'
        rw [S.permInv_perm hk', S.permInv_perm hk] at this
        exact this ▸ he
      · exact absurd hee (Diagram.leg_ne_tangle _ _ _)
      · exact absurd hee (Diagram.cap_ne_tangle _ _)
    · exact fun he => ⟨_, he, rfl⟩
  -- the edges of the vertex after the renumbering
  set nv := C.vertices.length with hnv
  set f : List Mark → List Mark := List.map (Mark.map (· + C.chords.length)) with hf
  have eT : ∀ i, i ≤ 2 → i + C.ends = S.endsA + 1 + 2 * S.inner + i := fun i _ => by omega
  have hpi : ∀ i, i ≤ 2 → S.perm (i + C.ends) =
      if i = 0 then S.endsC + 1 else if i = 1 then S.endsC + 2
      else if S.β then S.endsC + 5 else S.endsC + 4 := fun i hi => by
    rw [eT i hi]
    rcases S.perm_cases (k := S.endsA + 1 + 2 * S.inner + i) (by omega) with
      h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; omega)
      | (rw [h.2]; split_ifs <;> omega)
  set u₁ : Strand := (End.tangle (S.endsC + 1), f wx, End.leg nv S.la) with hu₁
  set u₂ : Strand := (End.leg nv S.lb, f wy, End.tangle (S.endsC + 2)) with hu₂
  set u₃ : Strand := if S.β then (End.tangle (S.endsC + 5), f ws, End.leg nv S.lS)
    else (End.leg nv S.lS, f ws, End.tangle (S.endsC + 4)) with hu₃
  set r : Strand → Strand := fun s => (π s.1, s.2.1, π s.2.2) with hr
  have hs1 : d1.strands = C.strands.map r ++ [u₁, u₂, u₃] := by
    rw [hd1, hDdef, hVdef]
    have h0 := hpi 0 (by omega)
    have h1' := hpi 1 (by omega)
    have h2 := hpi 2 (by omega)
    rw [if_pos rfl, Nat.zero_add] at h0
    simp only [show (1:ℕ) ≠ 0 by omega, if_false, if_true] at h1'
    simp only [show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, if_false] at h2
    cases hb' : S.β <;>
      simp only [hb', Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [Diagram.juxt, Diagram.mapEnds, setStrands, vertexDiagram, hb', hu₁, hu₂, hu₃, hr, hf,
        hnv, hπ, End.map, End.tangle, End.leg, h0, h1', h2]
  have tne : ∀ {i j : ℕ}, i ≠ j → End.tangle i ≠ End.tangle j := fun h e =>
    h (ChordRel.tangle_inj.1 e)
  have lne : ∀ l i, End.leg nv l ≠ End.tangle i := fun l i => Diagram.leg_ne_tangle nv l i
  have l2 : S.out2.length = S.endsC + 4 := by simp [out2, out1]
  have l1 : S.out1.length = S.endsC + 2 := by simp [out1]
  -- the gluing to the second diagram
  set g₃ : Strand → Strand := fun s =>
    if S.β then
      (if s.2.2 = End.tangle (S.endsC + 4) then (s.1, s.2.1 ++ f ws, End.leg nv S.lS) else s)
    else
      (if s.1 = End.tangle (S.endsC + 5) then (End.leg nv S.lS, f ws ++ s.2.1, s.2.2) else s)
    with hg₃
  have hp1 : d1.strands.Perm (u₃ :: (C.strands.map r ++ [u₁, u₂])) := by
    rw [hs1, show C.strands.map r ++ [u₁, u₂, u₃] = (C.strands.map r ++ [u₁, u₂]) ++ [u₃] by simp]
    exact List.perm_append_singleton _ _
  have e3 : StrandPerm (Diagram.mk (S.endsC + 4) d1.vertices d1.caps
      ((C.strands.map r ++ [u₁, u₂]).map g₃) d1.loops d1.chords)
      (Diagram.rewire (glueLastWiring [S.out3] S.out2 (ArrowSpace.isGlueLast_append S.out2)) d1) ∧
      (Diagram.rewire (glueLastWiring [S.out3] S.out2 (ArrowSpace.isGlueLast_append S.out2))
        d1).boundary = S.out2 := by
    cases hb' : S.β
    · simp only [hg₃, hb', Bool.false_eq_true, if_false]
      simp only [hu₃, hb', Bool.false_eq_true, if_false] at hp1
      have := strandPerm_glueLast_stop (ArrowSpace.isGlueLast_append S.out2) v1 b1 hp1
        (by simp [l2]) (lne _ _)
      rw [l2] at this
      exact this
    · simp only [hg₃, hb', if_true]
      simp only [hu₃, hb', if_true] at hp1
      have := strandPerm_glueLast_start (ArrowSpace.isGlueLast_append S.out2) v1 b1 hp1
        (by simp [l2]) (lne _ _)
      rw [l2] at this
      exact this
  set d2 := Diagram.mk (S.endsC + 4) d1.vertices d1.caps
      ((C.strands.map r ++ [u₁, u₂]).map g₃) d1.loops d1.chords with hd2
  have v2 : d2.Valid := e3.1.symm.valid (v1.rewire _)
  have b2 : d2.boundary = [S.out2].flatten := by
    rw [List.flatten_singleton, ← e3.2]
    exact e3.1.symm.same.boundary_eq
  have hu₁' : g₃ u₁ = u₁ := by
    cases hb' : S.β <;>
      simp [hg₃, hb', hu₁, ChordRel.tangle_inj, Diagram.leg_ne_tangle]
  have hu₂' : g₃ u₂ = u₂ := by
    cases hb' : S.β <;>
      simp [hg₃, hb', hu₂, ChordRel.tangle_inj, Diagram.leg_ne_tangle]
  -- the gluing at the leaving edge
  set g₂ : Strand → Strand := fun s =>
    if s.1 = End.tangle (S.endsC + 3) then (End.leg nv S.lb, f wy ++ s.2.1, s.2.2) else s with hg₂
  have hp2 : d2.strands.Perm (u₂ :: ((C.strands.map r).map g₃ ++ [u₁])) := by
    rw [hd2, strands_mk, List.map_append, List.map_cons, List.map_cons, List.map_nil, hu₁', hu₂',
      show (C.strands.map r).map g₃ ++ [u₁, u₂] = ((C.strands.map r).map g₃ ++ [u₁]) ++ [u₂] by
        simp]
    exact List.perm_append_singleton _ _
  have e2 := strandPerm_glueLast_stop (ArrowSpace.isGlueLast_append S.out1) v2 b2 hp2
    (by simp [hu₂, l1]) (lne _ _)
  rw [show S.out1.length + 1 = S.endsC + 3 by omega, l1] at e2
  set d3 := Diagram.mk (S.endsC + 2) d2.vertices d2.caps
      (((C.strands.map r).map g₃ ++ [u₁]).map g₂) d2.loops d2.chords with hd3
  have e2' : StrandPerm d3
      (Diagram.rewire (glueLastWiring [S.out2] S.out1 (ArrowSpace.isGlueLast_append S.out1)) d2) :=
    e2.1
  have v3 : d3.Valid := e2'.symm.valid (v2.rewire _)
  have b3 : d3.boundary = [S.out1].flatten := by
    rw [List.flatten_singleton, ← e2.2]
    exact e2'.symm.same.boundary_eq
  have hu₁'' : g₂ u₁ = u₁ := by simp [hg₂, hu₁, ChordRel.tangle_inj]
  -- the gluing at the arriving edge
  set g₁ : Strand → Strand := fun s =>
    if s.2.2 = End.tangle S.endsC then (s.1, s.2.1 ++ f wx, End.leg nv S.la) else s with hg₁
  have hp3 : d3.strands.Perm (u₁ :: ((C.strands.map r).map g₃).map g₂) := by
    rw [hd3, strands_mk, List.map_append, List.map_cons, List.map_nil, hu₁'']
    exact List.perm_append_singleton _ _
  have e1 := strandPerm_glueLast_start (ArrowSpace.isGlueLast_append S.out) v3 b3 hp3
    (by simp [hu₁]) (lne _ _)
  rw [length_out] at e1
  set d4 := Diagram.mk S.endsC d3.vertices d3.caps
      ((((C.strands.map r).map g₃).map g₂).map g₁) d3.loops d3.chords with hd4
  have e1' : StrandPerm d4
      (Diagram.rewire (glueLastWiring [S.out1] S.out (ArrowSpace.isGlueLast_append S.out)) d3) :=
    e1.1
  have v4 : d4.Valid := e1'.symm.valid (v3.rewire _)
  have hfin : d4 = (S.closing C.vertices).finish (S.marked A b wx wy ws cs) := by
    have hstr : (((C.strands.map r).map g₃).map g₂).map g₁ = C.strands.map fun s =>
        (S.ren nv s.1, S.words (f wx) (f wy) (f ws) s.1 ++ s.2.1 ++
          (S.words (f wx) (f wy) (f ws) s.2.2).reverse, S.ren nv s.2.2) := by
      simp only [List.map_map]
      exact List.map_congr_left fun s hs => S.glued_strand hA hAb hb hbb nv _ _ _ hs
    rw [hd4, hstr, marked, ← hCdef]
    simp [Closing.finish, closing, dress, Diagram.mapEnds, setVertices, setStrands,
      setEnds, hd3, hd2, hd1, hDdef, hVdef, vertexDiagram, Diagram.juxt, hf, hnv,
      List.map_map, Function.comp_def]
  rw [← hfin]
  exact ⟨d1, d2, d3, v1, v2, v3, v4, h1.same, e3.1.same, e2'.same, e1'.same⟩

/-- **The wiring diagrams give the closing step.** -/
theorem stickRewire_of {A b : Diagram Unit} {cs : List Unit} (hA : A.Valid)
    (hAb : A.boundary = S.bdA) (hb : b.Valid) (hbb : b.boundary = S.bdB)
    (hV : (S.vertexDiagram wx wy ws cs).Valid) :
    ((S.closing (juxt A b).vertices).finish (S.marked A b wx wy ws cs)).Valid ∧
      S.stickRewire K (ArrowSpace.juxt K true
          (ArrowSpace.juxt K true (ArrowSpace.of K true A) (ArrowSpace.of K true b))
          (ArrowSpace.of K true (S.vertexDiagram wx wy ws cs))) =
        ArrowSpace.of K true
          ((S.closing (juxt A b).vertices).finish (S.marked A b wx wy ws cs)) := by
  obtain ⟨d₁, d₂, d₃, v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄⟩ :=
    S.exists_stick_steps hA hAb hb hbb hV
  refine ⟨v₄, ?_⟩
  have hJ := hA.juxt hb
  have hD := hJ.juxt hV
  unfold stickRewire
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ArrowSpace.juxt_of K true hA hb, ArrowSpace.juxt_of K true hJ hV,
    ArrowSpace.rewire_of K true _ hD, ← ArrowSpace.of_eq_of_same K true v₁ (hD.rewire _) e₁,
    ArrowSpace.rewire_of K true _ v₁, ← ArrowSpace.of_eq_of_same K true v₂ (v₁.rewire _) e₂,
    ArrowSpace.rewire_of K true _ v₂, ← ArrowSpace.of_eq_of_same K true v₃ (v₂.rewire _) e₃,
    ArrowSpace.rewire_of K true _ v₃, ← ArrowSpace.of_eq_of_same K true v₄ (v₃.rewire _) e₄]

end StickShape

end WFoamB
