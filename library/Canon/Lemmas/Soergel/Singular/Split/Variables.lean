import Canon.Soergel.Singular.BraidComplex

/-!
# The variables of a pair and of a triple of neighbouring slots

Beside colours `μ` on `n` slots and a position `j` stand colourings that agree with them away
from `j`, `j + 1`: colourings of `n` slots with colours `a`, `b` there, and of `n + 1` slots with
colours `a`, `b`, `c` at `j`, `j + 1`, `j + 2`.  Their variables are those of the blocks and the
other variables of `μ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `Soergel.Singular.Split.pairVar`, `Soergel.Singular.Split.tripleVar`.
-/

noncomputable section

namespace Soergel.Singular.Split

open Braid.BraidGroup

variable {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- A colouring with `a`, `b` at the slots of the crossing and `μ` elsewhere. -/
structure PairAt (ρ : Fin n → ℕ) (a b : ℕ) : Prop where
  fst : ρ (lo n j) = a
  snd : ρ (hi n j) = b
  outer : ∀ w, w ≠ lo n j → w ≠ hi n j → ρ w = μ w

/-- The slots away from three neighbouring ones, among one slot fewer. -/
def outerSlot (z : Fin (n + 1)) : Fin n :=
  if h : z.val < j.val + 1 then ⟨z.val, by omega⟩ else ⟨z.val - 1, by omega⟩

/-- A colouring of one slot more with `a`, `b`, `c` at three neighbouring slots and `μ`
elsewhere. -/
structure TripleAt (κ : Fin (n + 1) → ℕ) (a b c : ℕ) : Prop where
  fst : ∀ z, z.val = j.val → κ z = a
  snd : ∀ z, z.val = j.val + 1 → κ z = b
  thd : ∀ z, z.val = j.val + 2 → κ z = c
  outer : ∀ z, z.val < j.val ∨ j.val + 2 < z.val → κ z = μ (outerSlot j z)

variable {μ j} {ρ : Fin n → ℕ} {κ : Fin (n + 1) → ℕ} {a b c : ℕ}

theorem outerSlot_ne {z : Fin (n + 1)} (h : z.val < j.val ∨ j.val + 2 < z.val) :
    outerSlot j z ≠ lo n j ∧ outerSlot j z ≠ hi n j := by
  unfold outerSlot
  split_ifs <;> constructor <;> simp only [ne_eq, Fin.ext_iff, lo, hi] <;> omega

/-- The slot among one more of a slot away from the crossing. -/
def innerSlot (j : Fin (n - 1)) (w : Fin n) : Fin (n + 1) :=
  if w.val < j.val + 1 then ⟨w.val, by omega⟩ else ⟨w.val + 1, by omega⟩

theorem innerSlot_spec {w : Fin n} (h : w ≠ lo n j) (h' : w ≠ hi n j) :
    ((innerSlot j w).val < j.val ∨ j.val + 2 < (innerSlot j w).val) ∧
      outerSlot j (innerSlot j w) = w := by
  simp only [ne_eq, Fin.ext_iff, lo, hi] at h h'
  refine ⟨?_, Fin.ext ?_⟩
  · unfold innerSlot
    by_cases hw : w.val < j.val + 1
    · rw [if_pos hw]
      show w.val < j.val ∨ j.val + 2 < w.val
      omega
    · rw [if_neg hw]
      show w.val + 1 < j.val ∨ j.val + 2 < w.val + 1
      omega
  · unfold innerSlot outerSlot
    by_cases hw : w.val < j.val + 1
    · simp only [if_pos hw, dif_pos hw]
    · simp only [if_neg hw, dif_neg (show ¬ w.val + 1 < j.val + 1 by omega), Nat.add_sub_cancel]

theorem innerSlot_outerSlot {z : Fin (n + 1)} (h : z.val < j.val ∨ j.val + 2 < z.val) :
    innerSlot j (outerSlot j z) = z := by
  refine Fin.ext ?_
  unfold innerSlot outerSlot
  split_ifs <;> simp_all <;> omega

/-- A colour variable is determined by its slot and index. -/
theorem colourVar_ext {m : ℕ} {ν : Fin m → ℕ} {x y : ColourVar ν} (h : x.1 = y.1)
    (h' : x.2.val = y.2.val) : x = y := by
  obtain ⟨s, r⟩ := x
  obtain ⟨s', r'⟩ := y
  dsimp only at h
  subst h
  exact congrArg (Sigma.mk s) (Fin.ext h')

/-- The variables of a colouring of a pair. -/
def pairVar (H : PairAt μ j ρ a b) : ColourVar ρ ≃ (Fin a ⊕ Fin b) ⊕ OtherVar μ j where
  toFun x :=
    if h : x.1 = lo n j then .inl (.inl (Fin.cast (by rw [h, H.fst]) x.2))
    else if h' : x.1 = hi n j then .inl (.inr (Fin.cast (by rw [h', H.snd]) x.2))
    else .inr ⟨⟨x.1, Fin.cast (H.outer _ h h') x.2⟩, h, h'⟩
  invFun := Sum.elim
    (Sum.elim (fun r => ⟨lo n j, Fin.cast H.fst.symm r⟩) fun r => ⟨hi n j, Fin.cast H.snd.symm r⟩)
    fun y => ⟨y.1.1, Fin.cast (H.outer _ y.2.1 y.2.2).symm y.1.2⟩
  left_inv x := by
    by_cases h : x.1 = lo n j
    · simp only [h, dite_true, Sum.elim_inl]
      exact colourVar_ext h.symm rfl
    · by_cases h' : x.1 = hi n j
      · simp only [dif_neg h, dif_pos h', Sum.elim_inl, Sum.elim_inr]
        exact colourVar_ext h'.symm rfl
      · simp only [dif_neg h, dif_neg h', Sum.elim_inr]
        exact colourVar_ext rfl rfl
  right_inv y := by
    have hne : hi n j ≠ lo n j := fun h => by simp [Fin.ext_iff, lo, hi] at h
    rcases y with (r | r) | y
    · dsimp only [Sum.elim_inl]
      rw [dif_pos rfl]
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext rfl)
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [dif_neg hne, dif_pos rfl]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext rfl)
    · dsimp only [Sum.elim_inr]
      rw [dif_neg y.2.1, dif_neg y.2.2]
      exact congrArg Sum.inr (Subtype.ext (colourVar_ext rfl rfl))

/-- The degrees. -/
theorem weight_pairVar (H : PairAt μ j ρ a b) (x : ColourVar ρ) :
    Sum.elim (pairWeight a b) (fun y : OtherVar μ j => colourWeight μ y.1) (pairVar H x) =
      colourWeight ρ x := by
  change Sum.elim _ _ (dite _ _ _) = _
  split_ifs with h h'
  · simp [pairWeight, colourWeight, h, H.fst]
  · simp [pairWeight, colourWeight, h', H.snd]
  · simp [colourWeight, H.outer _ h h']

/-- The variables of a colouring of a triple. -/
def tripleVar (H : TripleAt μ j κ a b c) :
    ColourVar κ ≃ ((Fin a ⊕ Fin b) ⊕ Fin c) ⊕ OtherVar μ j where
  toFun x :=
    if h₁ : x.1.val = j.val then .inl (.inl (.inl (Fin.cast (H.fst _ h₁) x.2)))
    else if h₂ : x.1.val = j.val + 1 then .inl (.inl (.inr (Fin.cast (H.snd _ h₂) x.2)))
    else if h₃ : x.1.val = j.val + 2 then .inl (.inr (Fin.cast (H.thd _ h₃) x.2))
    else .inr ⟨⟨outerSlot j x.1, Fin.cast (H.outer _ (by omega)) x.2⟩,
      (outerSlot_ne (by omega)).1, (outerSlot_ne (by omega)).2⟩
  invFun := Sum.elim
    (Sum.elim
      (Sum.elim (fun r => ⟨⟨j.val, by omega⟩, Fin.cast (H.fst _ rfl).symm r⟩)
        fun r => ⟨⟨j.val + 1, by omega⟩, Fin.cast (H.snd _ rfl).symm r⟩)
      fun r => ⟨⟨j.val + 2, by omega⟩, Fin.cast (H.thd _ rfl).symm r⟩)
    fun y => ⟨innerSlot j y.1.1, Fin.cast (by
      rw [H.outer _ (innerSlot_spec y.2.1 y.2.2).1, (innerSlot_spec y.2.1 y.2.2).2]) y.1.2⟩
  left_inv x := by
    by_cases h₁ : x.1.val = j.val
    · simp only [h₁, dite_true, Sum.elim_inl]
      exact colourVar_ext (Fin.ext h₁.symm) rfl
    by_cases h₂ : x.1.val = j.val + 1
    · simp only [dif_neg h₁, dif_pos h₂, Sum.elim_inl, Sum.elim_inr]
      exact colourVar_ext (Fin.ext h₂.symm) rfl
    by_cases h₃ : x.1.val = j.val + 2
    · simp only [dif_neg h₁, dif_neg h₂, dif_pos h₃, Sum.elim_inl, Sum.elim_inr]
      exact colourVar_ext (Fin.ext h₃.symm) rfl
    · simp only [dif_neg h₁, dif_neg h₂, dif_neg h₃, Sum.elim_inr]
      exact colourVar_ext (innerSlot_outerSlot (by omega)) rfl
  right_inv y := by
    rcases y with ((r | r) | r) | y
    · dsimp only [Sum.elim_inl]
      rw [dif_pos rfl]
      exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Fin.ext rfl)
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [dif_neg (by omega), dif_pos rfl]
      exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Fin.ext rfl)
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext rfl)
    · obtain ⟨h, h'⟩ := innerSlot_spec y.2.1 y.2.2
      dsimp only [Sum.elim_inr]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      exact congrArg Sum.inr (Subtype.ext (colourVar_ext h' rfl))

/-- The degrees. -/
theorem weight_tripleVar (H : TripleAt μ j κ a b c) (x : ColourVar κ) :
    Sum.elim (Sum.elim (pairWeight a b) fun r : Fin c => 2 * ((c : ℤ) - r))
      (fun y : OtherVar μ j => colourWeight μ y.1) (tripleVar H x) = colourWeight κ x := by
  change Sum.elim _ _ (dite _ _ _) = _
  split_ifs with h₁ h₂ h₃
  · simp [pairWeight, colourWeight, H.fst _ h₁]
  · simp [pairWeight, colourWeight, H.snd _ h₂]
  · simp [colourWeight, H.thd _ h₃]
  · simp [colourWeight, H.outer _ (show x.1.val < j.val ∨ j.val + 2 < x.1.val by omega)]

/-- A variable of the first of three slots. -/
theorem tripleVar_fst (H : TripleAt μ j κ a b c) {x : ColourVar κ} (h : x.1.val = j.val) :
    tripleVar H x = .inl (.inl (.inl (Fin.cast (H.fst _ h) x.2))) :=
  dif_pos h

/-- A variable of the second of three slots. -/
theorem tripleVar_snd (H : TripleAt μ j κ a b c) {x : ColourVar κ} (h : x.1.val = j.val + 1) :
    tripleVar H x = .inl (.inl (.inr (Fin.cast (H.snd _ h) x.2))) :=
  (dif_neg (show ¬ x.1.val = j.val by omega)).trans (dif_pos h)

/-- A variable of the third of three slots. -/
theorem tripleVar_thd (H : TripleAt μ j κ a b c) {x : ColourVar κ} (h : x.1.val = j.val + 2) :
    tripleVar H x = .inl (.inr (Fin.cast (H.thd _ h) x.2)) :=
  (dif_neg (show ¬ x.1.val = j.val by omega)).trans
    ((dif_neg (show ¬ x.1.val = j.val + 1 by omega)).trans (dif_pos h))

/-- A variable of another slot. -/
theorem tripleVar_outer (H : TripleAt μ j κ a b c) {x : ColourVar κ}
    (h : x.1.val < j.val ∨ j.val + 2 < x.1.val) :
    tripleVar H x = .inr ⟨⟨outerSlot j x.1, Fin.cast (H.outer _ h) x.2⟩,
      (outerSlot_ne h).1, (outerSlot_ne h).2⟩ :=
  (dif_neg (show ¬ x.1.val = j.val by omega)).trans
    ((dif_neg (show ¬ x.1.val = j.val + 1 by omega)).trans
      (dif_neg (show ¬ x.1.val = j.val + 2 by omega)))

/-- Exchanging the pair. -/
theorem PairAt.swap (H : PairAt μ j ρ a b) : PairAt μ j (ρ ∘ adjSwap n j) b a where
  fst := (colour_swap_lo ρ j).trans H.snd
  snd := (colour_swap_hi ρ j).trans H.fst
  outer w h h' := by rw [Function.comp_apply, adjSwap_apply_of_ne j h h', H.outer w h h']

/-- Exchanging the first two of a triple. -/
theorem TripleAt.swapFst (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1)) (hi : i.val = j.val) :
    TripleAt μ j (κ ∘ adjSwap (n + 1) i) b a c where
  fst z hz := H.snd _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all)
  snd z hz := H.fst _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all)
  thd z hz := H.thd _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all)
  outer z hz := by
    rw [Function.comp_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne
      (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)]
    exact H.outer z hz

/-- Exchanging the last two of a triple. -/
theorem TripleAt.swapSnd (H : TripleAt μ j κ a b c) (i : Fin (n + 1 - 1))
    (hi : i.val = j.val + 1) : TripleAt μ j (κ ∘ adjSwap (n + 1) i) a c b where
  fst z hz := H.fst _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all; omega)
  snd z hz := H.thd _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all)
  thd z hz := H.snd _ (by
    simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all)
  outer z hz := by
    rw [Function.comp_apply, adjSwap, Equiv.swap_apply_of_ne_of_ne
      (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)]
    exact H.outer z hz

end Soergel.Singular.Split
