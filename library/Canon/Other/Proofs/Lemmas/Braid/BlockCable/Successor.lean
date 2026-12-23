import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits

/-!
# The order of the crossings along a closed word

After a crossing the closed word passes the crossings below it on the strand that leaves it and
then those on the strand from the top below whose end it arrives.

## Main results

* `Canon.BraidWord.getElem_followingVisits`
-/

noncomputable section

namespace Canon.CableFormula

/-- A strand that meets no letter keeps its position. -/
theorem strandVisits_eq_nil : ∀ {v : List (ℕ × Bool)} {o p : ℕ}, strandVisits v o p = [] →
    (∀ a ∈ v, p ≠ a.1 ∧ p ≠ a.1 + 1) ∧ bottomPos v p = p
  | [], _, _, _ => ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩
  | a :: v, o, p, h => by
    rw [strandVisits, List.append_eq_nil_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    have hp : p ≠ a.1 ∧ p ≠ a.1 + 1 := by split_ifs at h₁ with e₁ e₂; simp_all
    rw [Equiv.swap_apply_of_ne_of_ne hp.1 hp.2] at h₂
    obtain ⟨h₃, h₄⟩ := strandVisits_eq_nil h₂
    rw [bottomPos_cons, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2]
    exact ⟨fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ hp) (h₃ b), h₄⟩

/-- The first crossing of a strand and the strand below it. -/
theorem strandVisits_eq_cons : ∀ {v : List (ℕ × Bool)} {o p : ℕ} {y : ℕ × Bool}
    {l : List (ℕ × Bool)}, strandVisits v o p = y :: l →
    ∃ (i : ℕ) (hi : i < v.length), y.1 = o + i ∧
      (∀ j (hj : j < v.length), j < i → p ≠ v[j].1 ∧ p ≠ v[j].1 + 1) ∧
      p = (if y.2 = v[i].2 then v[i].1 + 1 else v[i].1) ∧
      l = strandVisits (v.drop (i + 1)) (o + i + 1) (Equiv.swap v[i].1 (v[i].1 + 1) p) ∧
      bottomPos v p = bottomPos (v.drop (i + 1)) (Equiv.swap v[i].1 (v[i].1 + 1) p)
  | a :: v, o, p, y, l, h => by
    rw [strandVisits] at h
    by_cases hp : p = a.1 ∨ p = a.1 + 1
    · refine ⟨0, by simp, ?_, fun j _ hj => absurd hj (by omega), ?_, ?_, ?_⟩
      · rcases hp with hp | hp <;> simp [hp] at h <;> simp [← h.1]
      · rcases hp with hp | hp <;> simp [hp] at h <;> simp [← h.1, hp]
      · rcases hp with hp | hp <;> simp [hp] at h <;> simp [← h.2, hp]
      · exact bottomPos_cons a v p
    · push Not at hp
      rw [if_neg hp.1, if_neg hp.2, List.nil_append,
        Equiv.swap_apply_of_ne_of_ne hp.1 hp.2] at h
      obtain ⟨i, hi, h₁, h₂, h₃, h₄, h₅⟩ := strandVisits_eq_cons h
      refine ⟨i + 1, by simpa using hi, by omega, fun j hj hji => ?_, h₃, ?_, ?_⟩
      · rcases j with _ | j
        · exact hp
        · exact h₂ j (by simpa using hj) (by omega)
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h₄
      · rw [bottomPos_cons, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2]
        simpa using h₅

/-- A crossing on a strand is entered by the strand. -/
theorem exists_of_mem_strandVisits : ∀ {v : List (ℕ × Bool)} {o p : ℕ} {y : ℕ × Bool},
    y ∈ strandVisits v o p → ∃ (i : ℕ) (hi : i < v.length), y.1 = o + i ∧
      bottomPos (v.take i) p = if y.2 = v[i].2 then v[i].1 + 1 else v[i].1
  | a :: v, o, p, y, h => by
    rw [strandVisits] at h
    rcases List.mem_append.1 h with h | h
    · refine ⟨0, by simp, ?_, ?_⟩
      · split_ifs at h <;> simp_all
      · split_ifs at h <;> simp_all
    · obtain ⟨i, hi, h₁, h₂⟩ := exists_of_mem_strandVisits h
      exact ⟨i + 1, by simpa using hi, by omega, by simpa [bottomPos_cons] using h₂⟩

/-- A strand enters every crossing to which it comes. -/
theorem mem_strandVisits {v : List (ℕ × Bool)} {p i : ℕ} (o : ℕ) (hi : i < v.length) {b : Bool}
    (h : bottomPos (v.take i) p = if b = v[i].2 then v[i].1 + 1 else v[i].1) :
    (o + i, b) ∈ strandVisits v o p := by
  conv_lhs => rw [← List.take_append_drop i v, List.drop_eq_getElem_cons hi]
  rw [strandVisits_append, List.length_take, min_eq_left hi.le, strandVisits, h]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  by_cases hb : b = v[i].2
  · simp [hb]
  · simp [Bool.eq_not.2 hb]

/-- The crossings after a given one on a strand. -/
theorem strandVisits_eq_append_cons : ∀ {pre : List (ℕ × Bool)} {v : List (ℕ × Bool)} {o p : ℕ}
    {y : ℕ × Bool} {post : List (ℕ × Bool)}, strandVisits v o p = pre ++ y :: post →
    ∃ (i : ℕ) (hi : i < v.length), y.1 = o + i ∧
      post = strandVisits (v.drop (i + 1)) (o + i + 1) (Equiv.swap v[i].1 (v[i].1 + 1)
        (if y.2 = v[i].2 then v[i].1 + 1 else v[i].1)) ∧
      bottomPos v p = bottomPos (v.drop (i + 1)) (Equiv.swap v[i].1 (v[i].1 + 1)
        (if y.2 = v[i].2 then v[i].1 + 1 else v[i].1))
  | [], v, o, p, y, post, h => by
    obtain ⟨i, hi, h₁, -, h₃, h₄, h₅⟩ := strandVisits_eq_cons h
    exact ⟨i, hi, h₁, h₃ ▸ h₄, h₃ ▸ h₅⟩
  | y₀ :: pre, v, o, p, y, post, h => by
    obtain ⟨i, hi, -, -, -, h₄, h₅⟩ := strandVisits_eq_cons h
    obtain ⟨j, hj, k₁, k₂, k₃⟩ := strandVisits_eq_append_cons h₄.symm
    rw [List.length_drop] at hj
    refine ⟨i + 1 + j, by omega, by omega, ?_, ?_⟩
    · simpa [List.drop_drop, ← Nat.add_assoc] using k₂
    · rw [h₅]
      simpa [List.drop_drop, ← Nat.add_assoc] using k₃

end Canon.CableFormula

namespace Canon.BraidWord

open BraidGroup CableFormula LinkDiagram

variable {n : ℕ} (w : BraidWord n)

theorem natLetters_getElem (c : ℕ) (h : c < w.length) :
    (natLetters w)[c]'(by simpa [natLetters] using h) = ((w[c].1 : ℕ), w[c].2) := by
  simp [natLetters]
  rfl

/-- The position in which a strand enters a crossing: on the right when it is the upper one of a
positive crossing or the lower one of a negative one. -/
theorem slotPos_inSlot_eq_ite (c : Fin w.length) (b : Bool) :
    w.slotPos (c, w.closureDiagram.inSlot c b) =
      if b = (w.get c).2 then right (w.get c).1 else left (w.get c).1 := by
  show (if slotIsRight (w.get c).2
      (if b then (if (w.get c).2 then 3 else 1) else 0) then _ else _) = _
  cases b <;> cases (w.get c).2 <;> rfl

theorem slotOf_outSlot (c : Fin w.length) (b : Bool) :
    ((c, w.closureDiagram.outSlot c b) : Fin w.length × Fin 4) = slotOf w c true
      (Equiv.swap (left (w.get c).1) (right (w.get c).1)
        (w.slotPos (c, w.closureDiagram.inSlot c b))) := by
  have h : w.closureDiagram.outSlot c b =
      if b then (if (w.get c).2 then 1 else 3) else 2 := rfl
  rw [slotPos_inSlot_eq_ite, h, slotOf]
  refine Prod.ext rfl ?_
  cases b <;> cases (w.get c).2 <;>
    simp [slotAt, left_ne_right]

/-- A visit of the closed word by numbers. -/
def natVisit (x : Fin w.length × Bool) : ℕ × Bool := ((x.1 : ℕ), x.2)

theorem natVisit_injective : Function.Injective w.natVisit := fun x y h => by
  simp only [natVisit, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

/-- The position in which a strand leaves a crossing. -/
def leavingPos (x : Fin w.length × Bool) : Fin n :=
  Equiv.swap (left (w.get x.1).1) (right (w.get x.1).1)
    (w.slotPos (x.1, w.closureDiagram.inSlot x.1 x.2))

/-- The crossings after a visit: below it, then down from the top once more. -/
def followingVisits (x : Fin w.length × Bool) : List (ℕ × Bool) :=
  strandVisits ((natLetters w).drop (x.1 + 1)) (x.1 + 1) (w.leavingPos x) ++
    strandVisits (natLetters w) 0 (bottomPos ((natLetters w).drop (x.1 + 1)) (w.leavingPos x))

theorem touches_leavingPos (x : Fin w.length × Bool) : w.Touches x.1 (w.leavingPos x) :=
  touches_swap (w.touches_slotPos _)

/-- The visit at a crossing in the position in which it is entered. -/
theorem nextVisit_eq {x y : Fin w.length × Bool}
    (hc : w.nextCrossing (w.leavingPos x) x.1 = y.1)
    (hp : w.slotPos (y.1, w.closureDiagram.inSlot y.1 y.2) = w.leavingPos x) :
    w.closureDiagram.nextVisit x = y := by
  show w.closureDiagram.visitOfSlot (w.closureDiagram.edge
    ((x.1, w.closureDiagram.outSlot x.1 x.2) : Fin w.length × Fin 4)) = y
  rw [slotOf_outSlot]
  erw [edge_slotOf_out (w.touches_leavingPos x)]
  rw [hc, ← hp, slotOf_slotPos_inSlot]
  exact w.closureDiagram.visitOfSlot_inSlot _ _

theorem followingVisits_eq_cons (x : Fin w.length × Bool) :
    ∃ l, w.followingVisits x = w.natVisit (w.closureDiagram.nextVisit x) :: l ∧
      l <+: w.followingVisits (w.closureDiagram.nextVisit x) := by
  set q := w.leavingPos x with hq
  have hlen : (natLetters w).length = w.length := by simp [natLetters]
  have hidx : ∀ {i : ℕ}, i < (natLetters w).length → i < w.length := fun h => hlen ▸ h
  have hidx' : ∀ {i : ℕ}, i < w.length → i < (natLetters w).length := fun h => hlen.symm ▸ h
  have hmk : ∀ (i : ℕ) (hi : i < (natLetters w).length) (b : Bool),
      (q : ℕ) = (if b = (natLetters w)[i].2 then (natLetters w)[i].1 + 1
        else (natLetters w)[i].1) →
      w.slotPos (⟨i, hidx hi⟩, w.closureDiagram.inSlot ⟨i, hidx hi⟩ b) = q := by
    intro i hi b h
    rw [natLetters_getElem w i (hidx hi)] at h
    erw [slotPos_inSlot_eq_ite]
    refine Fin.ext (Eq.trans ?_ h.symm)
    simp only [List.get_eq_getElem, left, right]
    split_ifs <;> simp
  have hswap : ∀ (i : ℕ) (hi : i < (natLetters w).length) (b : Bool),
      w.slotPos (⟨i, hidx hi⟩, w.closureDiagram.inSlot ⟨i, hidx hi⟩ b) = q →
      (Equiv.swap (natLetters w)[i].1 ((natLetters w)[i].1 + 1) q : ℕ) =
        w.leavingPos (⟨i, hidx hi⟩, b) := by
    intro i hi b h
    rw [natLetters_getElem w i (hidx hi), leavingPos]
    erw [h]
    simp only [List.get_eq_getElem, Equiv.swap_apply_def, left, right, Fin.ext_iff]
    split_ifs <;> simp
  have hno : ∀ j : Fin w.length, w.Touches j q →
      ¬ ((q : ℕ) ≠ ((natLetters w)[(j : ℕ)]'(hidx' j.isLt)).1 ∧
        (q : ℕ) ≠ ((natLetters w)[(j : ℕ)]'(hidx' j.isLt)).1 + 1) := fun j hj => by
    rw [natLetters_getElem w j j.isLt]
    have := touches_iff.1 hj
    simp only [List.get_eq_getElem] at this
    tauto
  rcases hl : strandVisits ((natLetters w).drop (x.1 + 1)) (x.1 + 1) q with _ | ⟨y, l⟩
  · -- no crossing below
    obtain ⟨hnone, hbot⟩ := strandVisits_eq_nil hl
    have hafter : ∀ j : Fin w.length, x.1 < j → ¬ w.Touches j q := fun j hj ht => by
      refine hno j ht (hnone _ ?_)
      rw [List.mem_iff_getElem]
      refine ⟨j - (x.1 + 1), by simp [hlen]; omega, ?_⟩
      simp [show (x.1 : ℕ) + 1 + (j - (x.1 + 1)) = j by omega]
    rcases hl' : strandVisits (natLetters w) 0 q with _ | ⟨y, l⟩
    · exact absurd ((strandVisits_eq_nil hl').1 _ (List.getElem_mem (hidx' x.1.isLt)))
        (hno x.1 (w.touches_leavingPos x))
    obtain ⟨i, hi, hy, hbefore, hpos, hl₂, -⟩ := strandVisits_eq_cons hl'
    have hnext : w.nextCrossing q x.1 = ⟨i, hidx hi⟩ := by
      rcases nextCrossing_spec (w.touches_leavingPos x) with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact absurd (w.touches_nextCrossing (w.touches_leavingPos x)) (hafter _ h₁)
      · rcases lt_trichotomy (w.nextCrossing q x.1 : ℕ) i with h | h | h
        · exact absurd (hbefore _ (hidx' (Fin.isLt _)) h)
            (hno _ (w.touches_nextCrossing (w.touches_leavingPos x)))
        · exact Fin.ext h
        · exact absurd ((hmk i hi y.2 hpos) ▸ w.touches_slotPos _) (h₂ _ h)
    have hnv := w.nextVisit_eq (y := (⟨i, hidx hi⟩, y.2)) hnext (hmk i hi y.2 hpos)
    refine ⟨l, ?_, ?_⟩
    · rw [followingVisits, ← hq, hl, hbot, hl', hnv, List.nil_append]
      exact congrArg (· :: l) (Prod.ext (hy.trans (Nat.zero_add i)) rfl)
    · rw [hnv, followingVisits, hl₂, ← hswap i hi y.2 (hmk i hi y.2 hpos), Nat.zero_add]
      exact List.prefix_append _ _
  · -- the next crossing lies below
    obtain ⟨i, hi, hy, hbefore, hpos, hl₂, hbot⟩ := strandVisits_eq_cons hl
    have hi' : (x.1 : ℕ) + 1 + i < (natLetters w).length := by
      simp only [List.length_drop] at hi
      omega
    simp only [List.getElem_drop] at hbefore hpos hl₂ hbot
    have hmid : ∀ j : Fin w.length, x.1 < j → (j : ℕ) < x.1 + 1 + i → ¬ w.Touches j q := by
      intro j h₁ h₂ ht
      have := hbefore (j - (x.1 + 1)) (by simp [hlen]; omega) (by omega)
      simp only [show (x.1 : ℕ) + 1 + (j - (x.1 + 1)) = j by omega] at this
      exact hno j ht this
    have htouch : w.Touches ⟨x.1 + 1 + i, hidx hi'⟩ q :=
      (hmk _ hi' y.2 hpos) ▸ w.touches_slotPos _
    have hnext : w.nextCrossing q x.1 = ⟨x.1 + 1 + i, hidx hi'⟩ := by
      rcases nextCrossing_spec (w.touches_leavingPos x) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
      · rcases lt_trichotomy (w.nextCrossing q x.1 : ℕ) (x.1 + 1 + i) with h | h | h
        · exact absurd (w.touches_nextCrossing (w.touches_leavingPos x)) (hmid _ h₁ h)
        · exact Fin.ext h
        · exact absurd htouch (h₂ _ (Fin.lt_def.2 (by simp only; omega)) h)
      · exact absurd htouch (h₁ _ (Fin.lt_def.2 (by simp only; omega)))
    have hnv := w.nextVisit_eq (y := (⟨x.1 + 1 + i, hidx hi'⟩, y.2)) hnext (hmk _ hi' y.2 hpos)
    refine ⟨l ++ strandVisits (natLetters w) 0 (bottomPos ((natLetters w).drop (x.1 + 1)) q),
      ?_, ?_⟩
    · rw [followingVisits, ← hq, hl, hnv, List.cons_append]
      exact congrArg (· :: _) (Prod.ext hy rfl)
    · rw [hnv, followingVisits, hl₂, hbot, ← hswap _ hi' y.2 (hmk _ hi' y.2 hpos),
        List.drop_drop, Nat.add_assoc _ i 1]

/-- The following visits are met in turn. -/
theorem getElem_followingVisits : ∀ (j : ℕ) (x : Fin w.length × Bool)
    (h : j < (w.followingVisits x).length),
    (w.followingVisits x)[j] = w.natVisit (w.closureDiagram.nextVisit^[j + 1] x) := by
  intro j
  induction j with
  | zero =>
    intro x h
    obtain ⟨l, hl, -⟩ := w.followingVisits_eq_cons x
    simp [hl]
  | succ j ih =>
    intro x h
    obtain ⟨l, hl, hpre⟩ := w.followingVisits_eq_cons x
    simp only [hl, List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [hl, List.getElem_cons_succ, hpre.getElem h]
    exact (ih _ _).trans (congrArg w.natVisit (Function.iterate_succ_apply _ _ _).symm)

/-- The top of the strand through a visit in the list of a strand. -/
theorem topOf_of_mem_strandVisits {p : Fin n} {y : ℕ × Bool}
    (h : y ∈ strandVisits (natLetters w) 0 p) :
    ∃ hy : y.1 < w.length, topOf w y.1
      (w.slotPos (⟨y.1, hy⟩, w.closureDiagram.inSlot ⟨y.1, hy⟩ y.2)) = p := by
  obtain ⟨i, hi, hy, hb⟩ := exists_of_mem_strandVisits h
  rw [Nat.zero_add] at hy
  subst hy
  have hi' : y.1 < w.length := by simpa [natLetters] using hi
  refine ⟨hi', Fin.ext ?_⟩
  rw [natLetters_getElem w y.1 hi'] at hb
  rw [topOf, toPerm_ofWord_eq]
  erw [slotPos_inSlot_eq_ite]
  refine (Equiv.symm_apply_eq _).1 ?_ |>.symm
  rw [show natLetters (w.take y.1) = (natLetters w).take y.1 by simp [natLetters, List.map_take]]
  refine hb.trans ?_
  simp only [List.get_eq_getElem, left, right]
  split_ifs <;> simp

/-- Every visit is in the list of the strand from its top. -/
theorem natVisit_mem_strandVisits (x : Fin w.length × Bool) :
    w.natVisit x ∈ strandVisits (natLetters w) 0
      (topOf w x.1 (w.slotPos (x.1, w.closureDiagram.inSlot x.1 x.2)) : Fin n) := by
  have hx : (x.1 : ℕ) < (natLetters w).length := by simp [natLetters]
  have h := mem_strandVisits (v := natLetters w) (b := x.2)
    (p := (topOf w x.1 (w.slotPos (x.1, w.closureDiagram.inSlot x.1 x.2)) : Fin n)) 0 hx ?_
  · rwa [Nat.zero_add] at h
  rw [bottomPos, Equiv.symm_apply_eq, topOf, toPerm_ofWord_eq,
    show natLetters (w.take x.1) = (natLetters w).take x.1 by simp [natLetters, List.map_take],
    natLetters_getElem w x.1 x.1.isLt]
  refine congrArg _ ?_
  erw [slotPos_inSlot_eq_ite]
  simp only [List.get_eq_getElem, left, right]
  split_ifs <;> simp_all

/-- A visit in the list of a strand is followed by the rest of that list and the list of the
strand from the end of that one. -/
theorem followingVisits_eq {p : ℕ} {x : Fin w.length × Bool} {pre post : List (ℕ × Bool)}
    (h : strandVisits (natLetters w) 0 p = pre ++ w.natVisit x :: post) :
    w.followingVisits x =
      post ++ strandVisits (natLetters w) 0 (bottomPos (natLetters w) p) := by
  obtain ⟨i, hi, h₁, h₂, h₃⟩ := strandVisits_eq_append_cons h
  simp only [natVisit, Nat.zero_add] at h₁ h₂ h₃
  subst h₁
  have hq : (w.leavingPos x : ℕ) = Equiv.swap (natLetters w)[(x.1 : ℕ)].1
      ((natLetters w)[(x.1 : ℕ)].1 + 1) (if x.2 = (natLetters w)[(x.1 : ℕ)].2
        then (natLetters w)[(x.1 : ℕ)].1 + 1 else (natLetters w)[(x.1 : ℕ)].1) := by
    rw [natLetters_getElem w x.1 x.1.isLt, leavingPos]
    erw [slotPos_inSlot_eq_ite]
    simp only [List.get_eq_getElem, Equiv.swap_apply_def, left, right, Fin.ext_iff]
    split_ifs <;> simp_all
  rw [followingVisits, h₂, h₃, hq]
  rfl

end Canon.BraidWord

end
