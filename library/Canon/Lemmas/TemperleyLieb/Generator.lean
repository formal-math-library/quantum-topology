/-
The pairing of a Temperley–Lieb generator is crossingless, and it is a cup–cap pairing in the
sense of `Canon.Lemmas.TemperleyLieb.CupCap`. Every crossingless pairing on `n` strands is
reached from the identity pairing by stacking generators without closing a loop
(`TemperleyLiebB.induction_cupCapPartner`).
-/
import Canon.Lemmas.TemperleyLieb.Ops
import Canon.Lemmas.TemperleyLieb.CupCap
import Canon.Lemmas.TemperleyLieb.GeneratorRelations
import Canon.Lemmas.TemperleyLieb.Rank
import Canon.Lemmas.TemperleyLieb.Valid

namespace TemperleyLiebB

open Sum

variable {n : ℕ}

/-- The generator pairing joins the bottom points `i` and `i + 1`. -/
theorem cupCapPartner_inl_left (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the bottom points `i + 1` and `i`. -/
theorem cupCapPartner_inl_right (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inl ⟨i + 1, h⟩) = inl ⟨i, Nat.lt_of_succ_lt h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the top points `i` and `i + 1`. -/
theorem cupCapPartner_inr_left (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the top points `i + 1` and `i`. -/
theorem cupCapPartner_inr_right (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inr ⟨i + 1, h⟩) = inr ⟨i, Nat.lt_of_succ_lt h⟩ := by
  simp [cupCapPartner]

/-- Away from `i` and `i + 1` the generator pairing joins each bottom point to the top point
above it. -/
theorem cupCapPartner_inl_of_ne (i : ℕ) (h : i + 1 < n) (j : Fin n) (h1 : (j : ℕ) ≠ i)
    (h2 : (j : ℕ) ≠ i + 1) : cupCapPartner i h (inl j) = inr j := by
  simp [cupCapPartner, h1, h2]

/-- Away from `i` and `i + 1` the generator pairing joins each top point to the bottom point
below it. -/
theorem cupCapPartner_inr_of_ne (i : ℕ) (h : i + 1 < n) (j : Fin n) (h1 : (j : ℕ) ≠ i)
    (h2 : (j : ℕ) ≠ i + 1) : cupCapPartner i h (inr j) = inl j := by
  simp [cupCapPartner, h1, h2]

/-- The generator pairing is an involution. -/
theorem cupCapPartner_involutive (i : ℕ) (h : i + 1 < n) (x : Fin n ⊕ Fin n) :
    cupCapPartner i h (cupCapPartner i h x) = x := by
  rcases x with j | j
  · by_cases h1 : (j : ℕ) = i
    · have : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      subst this
      rw [cupCapPartner_inl_left, cupCapPartner_inl_right]
    · by_cases h2 : (j : ℕ) = i + 1
      · have : j = ⟨i + 1, h⟩ := Fin.ext h2
        subst this
        rw [cupCapPartner_inl_right, cupCapPartner_inl_left]
      · rw [cupCapPartner_inl_of_ne i h j h1 h2, cupCapPartner_inr_of_ne i h j h1 h2]
  · by_cases h1 : (j : ℕ) = i
    · have : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      subst this
      rw [cupCapPartner_inr_left, cupCapPartner_inr_right]
    · by_cases h2 : (j : ℕ) = i + 1
      · have : j = ⟨i + 1, h⟩ := Fin.ext h2
        subst this
        rw [cupCapPartner_inr_right, cupCapPartner_inr_left]
      · rw [cupCapPartner_inr_of_ne i h j h1 h2, cupCapPartner_inl_of_ne i h j h1 h2]

/-- The position of the partner of a boundary point under the generator pairing. -/
theorem boundaryPos_cupCapPartner (i : ℕ) (h : i + 1 < n) (x : Fin n ⊕ Fin n) :
    boundaryPos (cupCapPartner i h x) =
      if boundaryPos x = i then i + 1
      else if boundaryPos x = i + 1 then i
      else if boundaryPos x + i + 2 = 2 * n then boundaryPos x + 1
      else if boundaryPos x + i + 1 = 2 * n then boundaryPos x - 1
      else 2 * n - 1 - boundaryPos x := by
  rcases x with j | j
  · have hj := j.isLt
    by_cases h1 : (j : ℕ) = i
    · rw [cupCapPartner, if_pos h1, boundaryPos_inl, boundaryPos_inl, if_pos h1]
    · by_cases h2 : (j : ℕ) = i + 1
      · rw [cupCapPartner, if_neg h1, if_pos h2, boundaryPos_inl, boundaryPos_inl, if_neg h1,
          if_pos h2]
      · rw [cupCapPartner, if_neg h1, if_neg h2, boundaryPos_inl, boundaryPos_inr, if_neg h1,
          if_neg h2]
        split_ifs <;> omega
  · have hj := j.isLt
    by_cases h1 : (j : ℕ) = i
    · rw [cupCapPartner, if_pos h1, boundaryPos_inr, boundaryPos_inr]
      dsimp only
      split_ifs <;> omega
    · by_cases h2 : (j : ℕ) = i + 1
      · rw [cupCapPartner, if_neg h1, if_pos h2, boundaryPos_inr, boundaryPos_inr]
        dsimp only
        split_ifs <;> omega
      · rw [cupCapPartner, if_neg h1, if_neg h2, boundaryPos_inl, boundaryPos_inr]
        split_ifs <;> omega

/-- The pairing of a generator is crossingless. -/
theorem isDiagram_cupCapPartner (i : ℕ) (h : i + 1 < n) : IsDiagram (cupCapPartner i h) := by
  refine ⟨cupCapPartner_involutive i h, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · have := congrArg boundaryPos hx
    rw [boundaryPos_cupCapPartner] at this
    have hlt := boundaryPos_lt x
    split_ifs at this <;> omega
  · rw [boundaryPos_cupCapPartner] at hyx hxx
    rw [boundaryPos_cupCapPartner] at hxx
    have hx := boundaryPos_lt x
    have hy := boundaryPos_lt y
    split_ifs at hyx hxx <;> omega

/-- The pairing of a generator is an involution without fixed points. -/
theorem isPairing_cupCapPartner (i : ℕ) (h : i + 1 < n) : IsPairing (cupCapPartner i h) ∅ :=
  ⟨cupCapPartner_involutive i h, fun w => by simpa using (isDiagram_cupCapPartner i h).2.1 w⟩

/-- The pairing of the `i`-th generator is a cup–cap pairing at `i`. -/
theorem isCupCapAt_cupCapPartner (i : ℕ) (h : i + 1 < n) : IsCupCapAt (cupCapPartner i h) i :=
  ⟨h, cupCapPartner_inl_left i h, cupCapPartner_inr_left i h,
    fun j h1 h2 => cupCapPartner_inl_of_ne i h j h1 h2⟩

section Bend

variable {m : ℕ}

/-- The boundary points of a strip with `m + 1` points on each edge, placed among those of a
strip with `m + 2` points on each edge: the bottom points and the first `m` top points keep their
places, and the last top point is bent down to the last bottom point. The last two top points
of the wider strip are not reached. -/
def bendEmb (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1)
  | inl i => inl i.castSucc
  | inr j => if h : (j : ℕ) < m then inr ⟨j, by omega⟩ else inl (Fin.last (m + 1))

/-- A left inverse of `bendEmb`. -/
def bendInv (m : ℕ) : Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1) → Fin (m + 1) ⊕ Fin (m + 1)
  | inl i => if h : (i : ℕ) < m + 1 then inl ⟨i, h⟩ else inr (Fin.last m)
  | inr j => if h : (j : ℕ) < m then inr ⟨j, by omega⟩ else inr (Fin.last m)

/-- `bendInv` undoes `bendEmb`. -/
theorem bendInv_bendEmb (w : Fin (m + 1) ⊕ Fin (m + 1)) : bendInv m (bendEmb m w) = w := by
  rcases w with i | j
  · have := i.isLt
    simp only [bendEmb, bendInv, Fin.val_castSucc, this, dite_true]
  · by_cases h : (j : ℕ) < m
    · simp [bendEmb, bendInv, h]
    · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      simp [bendEmb, bendInv, hj]

/-- `bendEmb` undoes `bendInv` away from the last two top points. -/
theorem bendEmb_bendInv (v : Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1))
    (h : ∀ j : Fin (m + 1 + 1), v = inr j → (j : ℕ) < m) : bendEmb m (bendInv m v) = v := by
  rcases v with i | j
  · by_cases hi : (i : ℕ) < m + 1
    · simp [bendEmb, bendInv, hi]
    · have : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      simp [bendEmb, bendInv, this]
  · have hj := h j rfl
    simp [bendEmb, bendInv, hj]

/-- `bendEmb` does not reach the last two top points. -/
theorem lt_of_bendEmb_eq_inr (w : Fin (m + 1) ⊕ Fin (m + 1)) (j : Fin (m + 1 + 1))
    (h : bendEmb m w = inr j) : (j : ℕ) < m := by
  rcases w with i | k
  · simp [bendEmb] at h
  · by_cases hk : (k : ℕ) < m
    · simp only [bendEmb, hk, dite_true, inr.injEq] at h
      rw [← h]
      exact hk
    · simp [bendEmb, hk] at h

/-- `bendEmb` keeps the order of the points along the boundary. -/
theorem boundaryPos_bendEmb_lt_iff (w w' : Fin (m + 1) ⊕ Fin (m + 1)) :
    boundaryPos (bendEmb m w) < boundaryPos (bendEmb m w') ↔ boundaryPos w < boundaryPos w' := by
  have key : ∀ w : Fin (m + 1) ⊕ Fin (m + 1),
      (boundaryPos w ≤ m + 1 ∧ boundaryPos (bendEmb m w) = boundaryPos w) ∨
        (m + 1 < boundaryPos w ∧ boundaryPos (bendEmb m w) = boundaryPos w + 2) := by
    rintro (i | j)
    · left
      have := i.isLt
      exact ⟨by show (i : ℕ) ≤ m + 1; exact this.le, rfl⟩
    · have := j.isLt
      by_cases hj : (j : ℕ) < m
      · right
        simp only [bendEmb, hj, dite_true, boundaryPos]
        omega
      · left
        simp only [bendEmb, hj, dite_false, boundaryPos, Fin.val_last]
        omega
  rcases key w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key w' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

variable {f : Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1) → Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1)}

/-- For a pairing `f` whose last two top points are joined, the pairing read through `bendEmb`
corresponds to `f`. -/
theorem bendEmb_bendInv_apply (hf : IsDiagram f)
    (hcup : f (inr ⟨m, by omega⟩) = inr ⟨m + 1, by omega⟩) (w : Fin (m + 1) ⊕ Fin (m + 1)) :
    bendEmb m (bendInv m (f (bendEmb m w))) = f (bendEmb m w) := by
  have hcup' : f (inr ⟨m + 1, by omega⟩) = inr ⟨m, Nat.lt_of_succ_le (Nat.le_succ _)⟩ := by rw
      [← hcup, hf.1]
  apply bendEmb_bendInv
  intro j hj
  by_contra hlt
  have hj' := j.isLt
  have hw : bendEmb m w = f (inr j) := by rw [← hj, hf.1]
  rcases Nat.lt_or_ge (j : ℕ) (m + 1) with h1 | h1
  · have : j = ⟨m, by omega⟩ := Fin.ext (by simp only; omega)
    rw [this, hcup] at hw
    exact absurd (lt_of_bendEmb_eq_inr w _ hw) (by simp)
  · have : j = ⟨m + 1, Nat.lt_of_succ_le le_rfl⟩ := Fin.ext
      (by simp only; exact Nat.eq_of_le_of_lt_succ h1 j.2)
    rw [this, hcup'] at hw
    exact absurd (lt_of_bendEmb_eq_inr w _ hw) (by simp)

/-- A crossingless pairing whose last two top points are joined gives, read through `bendEmb`,
a crossingless pairing on one strand less. -/
theorem IsDiagram.bend (hf : IsDiagram f)
    (hcup : f (inr ⟨m, by omega⟩) = inr ⟨m + 1, by omega⟩) :
    IsDiagram fun w => bendInv m (f (bendEmb m w)) := by
  have key := bendEmb_bendInv_apply hf hcup
  refine ⟨fun w => ?_, fun w hw => ?_, fun x y h1 h2 h3 => ?_⟩
  · dsimp only
    rw [key, hf.1, bendInv_bendEmb]
  · have := congrArg (bendEmb m) hw
    dsimp only at this
    rw [key] at this
    exact hf.2.1 _ this
  · dsimp only at h2 h3
    refine hf.2.2 (bendEmb m x) (bendEmb m y) ((boundaryPos_bendEmb_lt_iff x y).2 h1) ?_ ?_
    · rw [← key]
      exact (boundaryPos_bendEmb_lt_iff _ _).2 h2
    · rw [← key x, ← key y]
      exact (boundaryPos_bendEmb_lt_iff _ _).2 h3

/-- A colouring is constant on the arcs of a pairing whose last two top points are joined
exactly when these two points have one colour and the colouring read through `bendEmb` is
constant on the arcs of the pairing read through `bendEmb`. -/
theorem compat_bend_iff {C : Type*} (hf : IsDiagram f)
    (hcup : f (inr ⟨m, by omega⟩) = inr ⟨m + 1, by omega⟩)
    (c : Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1) → C) :
    Compat f c ↔ c (inr ⟨m, by omega⟩) = c (inr ⟨m + 1, by omega⟩) ∧
      Compat (fun w => bendInv m (f (bendEmb m w))) (c ∘ bendEmb m) := by
  have key := bendEmb_bendInv_apply hf hcup
  have hcup' : f (inr ⟨m + 1, Nat.lt_of_succ_le le_rfl⟩) = inr
      ⟨m, Nat.lt_of_succ_le (Nat.le_succ _)⟩ := by rw
      [← hcup, hf.1]
  constructor
  · intro h
    refine ⟨?_, fun w => ?_⟩
    · rw [← h (inr ⟨m, Nat.lt_of_succ_le (Nat.le_succ _)⟩), hcup]
    · simp only [Function.comp_apply]
      rw [key]
      exact h _
  · rintro ⟨h1, h2⟩ v
    by_cases hv : ∃ j : Fin (m + 1 + 1), v = inr j ∧ m ≤ (j : ℕ)
    · obtain ⟨j, rfl, hj⟩ := hv
      have hj' := j.isLt
      rcases Nat.lt_or_ge (j : ℕ) (m + 1) with h3 | h3
      · have : j = ⟨m, Nat.lt_of_succ_le (Nat.le_succ _)⟩ := Fin.ext
          (by simp only; exact Nat.eq_of_le_of_lt_succ hj h3)
        rw [this, hcup, h1]
      · have : j = ⟨m + 1, Nat.lt_of_succ_le le_rfl⟩ := Fin.ext
          (by simp only; exact Nat.eq_of_le_of_lt_succ h3 j.2)
        rw [this, hcup', h1]
    · have e := bendEmb_bendInv v fun j hj => by
        by_contra hlt
        exact hv ⟨j, hj, not_lt.1 hlt⟩
      have := h2 (bendInv m v)
      simp only [Function.comp_apply] at this
      rw [key, e] at this
      exact this

/-- **A cup at the right end of the top edge is the last generator.** A crossingless pairing
`f` on `m + 2` strands whose last two top points are joined is obtained, without closing a loop,
by stacking the last generator on a crossingless pairing on `m + 1` strands with one more strand
to its right. -/
theorem exists_stack_tensorPartner_cupCapPartner (hf : IsDiagram f)
    (hcup : f (inr ⟨m, by omega⟩) = inr ⟨m + 1, by omega⟩) :
    ∃ g : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1), IsDiagram g ∧
      stack (tensorPartner g (idPartner 1)) (cupCapPartner m (Nat.lt_succ_self (m + 1))) =
        (f, 0) := by
  classical
  refine ⟨fun w => bendInv m (f (bendEmb m w)), hf.bend hcup, ?_⟩
  set g : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1) :=
    fun w => bendInv m (f (bendEmb m w)) with hg
  have hgD : IsDiagram g := hf.bend hcup
  have hgP : IsPairing g ∅ := ⟨hgD.1, fun w => by simpa using hgD.2.1 w⟩
  have hfP : IsPairing f ∅ := ⟨hf.1, fun w => by simpa using hf.2.1 w⟩
  have haP : IsPairing (tensorPartner g (idPartner 1)) ∅ :=
    isPairing_tensorPartner hgP (isPairing_idPartner 1)
  have huP := isPairing_cupCapPartner m (Nat.lt_succ_self (m + 1))
  have hu := isCupCapAt_cupCapPartner m (Nat.lt_succ_self (m + 1))
  -- compatibility of a colouring with the two factors
  have hA : ∀ X β : Fin (m + 1 + 1) → Bool,
      Compat (tensorPartner g (idPartner 1)) (Sum.elim X β) ↔
        Compat g (Sum.elim (fun i => X (Fin.castAdd 1 i)) (fun j => β (Fin.castAdd 1 j))) ∧
          X (Fin.last (m + 1)) = β (Fin.last (m + 1)) := by
    intro X β
    unfold Compat
    rw [forall_tensorPartner_elim_iff, forall_idPartner_iff]
    refine and_congr Iff.rfl ⟨fun h => h 0, fun h i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact h
  have hU : ∀ β Y : Fin (m + 1 + 1) → Bool,
      Compat (cupCapPartner m (Nat.lt_succ_self (m + 1))) (Sum.elim β Y) ↔
        β ⟨m, by omega⟩ = β ⟨m + 1, by omega⟩ ∧ Y ⟨m, by omega⟩ = Y ⟨m + 1, by omega⟩ ∧
          ∀ k : Fin (m + 1 + 1), (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 → β k = Y k := by
    intro β Y
    rw [compat_cupCap_iff huP hu]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.lt_succ_self (m + 1), h⟩⟩
  have h2 : colMatrix Bool (tensorPartner g (idPartner 1)) *
      colMatrix Bool (cupCapPartner m (Nat.lt_succ_self (m + 1))) = colMatrix Bool f := by
    ext X Y
    rw [Matrix.mul_apply]
    simp only [colMatrix]
    -- the only colouring of the middle points that can contribute
    set βs : Fin (m + 1 + 1) → Bool :=
      fun k => if (k : ℕ) < m then Y k else X (Fin.last (m + 1)) with hβs
    have hE : (Sum.elim X Y : Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1) → Bool) ∘ bendEmb m =
        Sum.elim (fun i => X (Fin.castAdd 1 i)) (fun j => βs (Fin.castAdd 1 j)) := by
      funext w
      rcases w with i | j
      · rfl
      · by_cases hj : (j : ℕ) < m
        · simp only [Function.comp_apply, bendEmb, hj, dite_true, Sum.elim_inr, hβs,
            Fin.val_castAdd, if_true]
          rfl
        · simp only [Function.comp_apply, bendEmb, hj, dite_false, Sum.elim_inl, Sum.elim_inr,
            hβs, Fin.val_castAdd, if_false]
    have hone : ∀ β : Fin (m + 1 + 1) → Bool,
        wt (tensorPartner g (idPartner 1)) (Sum.elim X β) *
          wt (cupCapPartner m (Nat.lt_succ_self (m + 1))) (Sum.elim β Y) =
            if β = βs then wt f (Sum.elim X Y) else 0 := by
      intro β
      by_cases hβ : β = βs
      · rw [if_pos hβ, hβ]
        have hF := compat_bend_iff hf hcup (Sum.elim X Y)
        rw [hE] at hF
        have hA' := hA X βs
        have hU' := hU βs Y
        have e1 : X (Fin.last (m + 1)) = βs (Fin.last (m + 1)) := by
          simp [hβs]
        have e2 : βs ⟨m, by omega⟩ = βs ⟨m + 1, by omega⟩ := by
          simp [hβs]
        have e3 : ∀ k : Fin (m + 1 + 1), (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 → βs k = Y k := by
          intro k hk hk'
          have := k.isLt
          simp only [hβs]
          rw [if_pos (by omega)]
        unfold wt
        by_cases hc : Compat f (Sum.elim X Y)
        · rw [if_pos hc, if_pos (hA'.2 ⟨(hF.1 hc).2, e1⟩), if_pos (hU'.2 ⟨e2, (hF.1 hc).1, e3⟩)]
        · rw [if_neg hc]
          by_cases hc1 : Compat (tensorPartner g (idPartner 1)) (Sum.elim X βs)
          · have hc2 : ¬ Compat (cupCapPartner m (Nat.lt_succ_self (m + 1))) (Sum.elim βs Y) :=
              fun hc2 => hc (hF.2 ⟨(hU'.1 hc2).2.1, (hA'.1 hc1).1⟩)
            rw [if_neg hc2, mul_zero]
          · rw [if_neg hc1, zero_mul]
      · rw [if_neg hβ]
        unfold wt
        by_cases hc1 : Compat (tensorPartner g (idPartner 1)) (Sum.elim X β)
        · by_cases hc2 : Compat (cupCapPartner m (Nat.lt_succ_self (m + 1))) (Sum.elim β Y)
          · exfalso
            apply hβ
            obtain ⟨-, a2⟩ := (hA X β).1 hc1
            obtain ⟨u1, -, u3⟩ := (hU β Y).1 hc2
            funext k
            have hk := k.isLt
            simp only [hβs]
            by_cases hkm : (k : ℕ) < m
            · rw [if_pos hkm]
              exact u3 k (by omega) (by omega)
            · rw [if_neg hkm, a2]
              rcases Nat.lt_or_ge (k : ℕ) (m + 1) with h3 | h3
              · have : k = ⟨m, by omega⟩ := Fin.ext (by simp only; omega)
                rw [this, u1]
                rfl
              · have : k = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
                rw [this]
          · rw [if_neg hc2, mul_zero]
        · rw [if_neg hc1, zero_mul]
    simp only [hone]
    rw [Finset.sum_ite_eq' Finset.univ βs, if_pos (Finset.mem_univ _)]
  have h1 := colMatrix_mul (C := Bool) haP huP
  rw [h2, Fintype.card_bool] at h1
  have h3 : (2 : ℕ) ^ 0 • colMatrix Bool f =
      2 ^ (stack (tensorPartner g (idPartner 1))
        (cupCapPartner m (Nat.lt_succ_self (m + 1)))).2 •
        colMatrix Bool (stack (tensorPartner g (idPartner 1))
          (cupCapPartner m (Nat.lt_succ_self (m + 1)))).1 := by
    rw [pow_zero, one_smul]
    exact h1
  have h4 := eq_of_pow_smul_colMatrix_eq hfP (isPairing_stack haP huP) h3
  exact Prod.ext h4.2.symm h4.1.symm

end Bend

section Generation

/-- A crossingless pairing on `n` strands other than the identity has an arc joining two
neighbouring top points. -/
theorem exists_inr_succ_of_ne_idPartner {n : ℕ} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hf : IsDiagram f) (h : f ≠ idPartner n) :
    ∃ (i : ℕ) (hi : i + 1 < n), f (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩ := by
  have key : ∃ b b', f (inr b) = inr b' := by
    by_contra hcon
    apply h
    have hflip : flipPartner f = idPartner n := by
      apply hf.flipPartner.eq_idPartner
      intro x x' hx
      apply hcon
      refine ⟨x, x', ?_⟩
      have := congrArg Sum.swap hx
      simpa [flipPartner] using this
    rw [← flipPartner_flipPartner f, hflip]
    funext w
    rcases w with w | w <;> rfl
  obtain ⟨b, b', hb⟩ := key
  exact hf.exists_inr_succ hb

/-- **Every crossingless pairing on `n` strands is a product of generators**
(Ridout–Saint-Aubin, Lemma 2.1).  As an induction principle: a property of pairings on `n`
strands that holds for the identity pairing, and is kept whenever a generator is stacked on a
crossingless pairing without closing a loop, holds for every crossingless pairing. -/
theorem induction_cupCapPartner :
    ∀ {n : ℕ} {P : (Fin n ⊕ Fin n → Fin n ⊕ Fin n) → Prop}, P (idPartner n) →
      (∀ (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (i : ℕ) (hi : i + 1 < n), IsDiagram f → P f →
        (stack f (cupCapPartner i hi)).2 = 0 → P (stack f (cupCapPartner i hi)).1) →
      ∀ {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}, IsDiagram f → P f := by
  intro n
  induction n with
  | zero =>
    intro P hid _ f _
    have : f = idPartner 0 := funext fun w => by rcases w with w | w <;> exact w.elim0
    rw [this]
    exact hid
  | succ k ih =>
    intro P hid hstep f hf
    by_cases hfid : f = idPartner (k + 1)
    · rw [hfid]
      exact hid
    obtain ⟨i, hi, hcup⟩ := exists_inr_succ_of_ne_idPartner hf hfid
    -- slide the arc to the right end of the top edge, by induction on the distance
    have slide : ∀ (d : ℕ) (f : Fin (k + 1) ⊕ Fin (k + 1) → Fin (k + 1) ⊕ Fin (k + 1)) (i : ℕ)
        (hi : i + 1 < k + 1), i + 1 + d = k → IsDiagram f →
        f (inr ⟨i, Nat.lt_of_succ_le hi.le⟩) = inr ⟨i + 1, hi⟩ → P f := by
      intro d
      induction d with
      | zero =>
        intro f i hi hd hf hcup
        obtain rfl : k = i + 1 := hd.symm
        obtain ⟨g, hg, hstack⟩ := exists_stack_tensorPartner_cupCapPartner hf hcup
        have h1P := isPairing_idPartner 1
        have hid1 := stack_idPartner_left h1P
        have hP : P (tensorPartner g (idPartner 1)) := by
          refine ih (P := fun g => P (tensorPartner g (idPartner 1))) ?_ ?_ hg
          · rw [tensorPartner_idPartner]
            exact hid
          · intro g' j hj hg' hPg' hloop
            have hg'P : IsPairing g' ∅ := ⟨hg'.1, fun w => by simpa using hg'.2.1 w⟩
            have huP := isPairing_cupCapPartner j hj
            obtain ⟨s1, s2⟩ := stack_tensorPartner hg'P huP h1P h1P
            have hu' : tensorPartner (cupCapPartner j hj) (idPartner 1) =
                cupCapPartner j (Nat.lt_succ_of_lt hj) :=
              IsCupCapAt.eq (isPairing_tensorPartner huP h1P) (isPairing_cupCapPartner j _)
                ((isCupCapAt_cupCapPartner j hj).tensorPartner_idPartner 1)
                (isCupCapAt_cupCapPartner j _)
            rw [hu'] at s1 s2
            rw [hid1.2] at s2
            rw [← s2]
            refine hstep _ j _ (hg'.tensorPartner (isDiagram_idPartner 1)) hPg' ?_
            rw [s1, hloop, hid1.1]
        have := hstep _ i hi (hg.tensorPartner (isDiagram_idPartner 1)) hP (by rw [hstack])
        rw [hstack] at this
        exact this
      | succ d ihd =>
        intro f i hi hd hf hcup
        have hi' : i + 1 + 1 < k + 1 := by omega
        have hfP : IsPairing f ∅ := ⟨hf.1, fun w => by simpa using hf.2.1 w⟩
        obtain ⟨s1, s2⟩ := stack_stack_cupCap_of_arc hfP (isPairing_cupCapPartner i hi)
          (isPairing_cupCapPartner (i + 1) hi') (isCupCapAt_cupCapPartner i hi)
          (isCupCapAt_cupCapPartner (i + 1) hi') (Or.inl rfl) (fun _ => hcup)
        have hf' : IsDiagram (stack f (cupCapPartner (i + 1) hi')).1 :=
          hf.stack (isDiagram_cupCapPartner (i + 1) hi')
        have hcup' : (stack f (cupCapPartner (i + 1) hi')).1 (inr ⟨i + 1, by omega⟩) =
            inr ⟨i + 1 + 1, hi'⟩ :=
          stack_inr_of_inr f _ (cupCapPartner_inr_left (i + 1) hi')
        have hP' := ihd _ (i + 1) hi' (by omega) hf' hcup'
        have := hstep _ i hi hf' hP' (by rw [s2])
        rw [s2] at this
        exact this
    exact slide (k - (i + 1)) f i hi (Nat.add_sub_of_le (Nat.le_of_lt_succ hi)) hf hcup

end Generation

end TemperleyLiebB
