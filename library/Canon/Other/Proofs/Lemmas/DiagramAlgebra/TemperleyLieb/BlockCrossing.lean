import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalSlide

/-!
# Crossings of two bundles

A block of strands crossing a bundle is the bundle crossing the block, the crossing with the
opposite smoothings undoes it, and elements built from cups and caps pass through it. A half
turn takes such a crossing to itself.

## Main results

* `Canon.StrandShift.blockOver_eq_blockBack`, `Canon.StrandShift.blockBack_inv_mul_blockOver`
* `Canon.StrandShift.IsTurn.blockBack_mul_sh`
* `Canon.StrandShift.isTurn_blockBack`
* `Canon.StrandShift.blockOver_mul_sh_arcCup`
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  (A : Kˣ)

@[simp] theorem blockBack_zero_left (k n : ℕ) : S.blockBack A k 0 n = 1 := by rw [blockBack]

theorem blockBack_succ (k m n : ℕ) :
    S.blockBack A k (m + 1) n = S.blockBack A (k + 1) m n * S.strandBack A k n := by
  rw [blockBack]

@[simp] theorem blockBack_zero_right (k m : ℕ) : S.blockBack A k m 0 = 1 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => simp [blockBack_succ, ih]

/-- The last strand of a block may move last. -/
theorem blockBack_succ' (k m n : ℕ) :
    S.blockBack A k (m + 1) n = S.strandBack A (k + m) n * S.blockBack A k m n := by
  induction m generalizing k with
  | zero => simp [blockBack_succ]
  | succ m ih =>
    rw [blockBack_succ, ih, blockBack_succ S A k m, mul_assoc, show k + 1 + m =
        k + (m + 1) by omega]

theorem isHom_blockBack {k m n N : ℕ} (h : k + m + n ≤ N) :
    S.IsHom N N (S.blockBack A k m n) := by
  induction m generalizing k with
  | zero => simpa using IsHom.one
  | succ m ih =>
    rw [blockBack_succ]
    exact (ih (by omega)).mul (S.isHom_strandBack A (by omega))

theorem sh_blockBack {i k l : ℕ} (h : i + k = l) (m n : ℕ) :
    S.sh i (S.blockBack A k m n) = S.blockBack A l m n := by
  induction m generalizing k l with
  | zero => simp
  | succ m ih =>
    rw [blockBack_succ, blockBack_succ, map_mul, S.sh_strandBack A h,
      ih (k := k + 1) (l := l + 1) (by omega)]

/-- Moving back across two bundles. -/
theorem blockBack_add (k m n n' : ℕ) :
    S.blockBack A k m (n + n') = S.blockBack A k m n * S.blockBack A (k + n) m n' := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hc : S.blockBack A (k + 1 + n) m n' * S.strandBack A k n =
        S.strandBack A k n * S.blockBack A (k + 1 + n) m n' := by
      rw [← S.sh_blockBack A (show (k + n + 1) + 0 = k + 1 + n by omega)]
      exact ((S.isHom_strandBack A (m := k + n + 1) (by omega)).comm _ (j := 0) rfl rfl).symm
    rw [blockBack_succ, ih, S.strandBack_add, blockBack_succ, blockBack_succ,
      mul_assoc (S.blockBack A (k + 1) m n), ← mul_assoc (S.blockBack A (k + 1 + n) m n'), hc,
      show k + n + 1 = k + 1 + n by omega]
    simp only [mul_assoc]

/-- A block of two pieces moves back piece by piece. -/
theorem blockBack_block_add (k m m' n : ℕ) :
    S.blockBack A k (m + m') n = S.blockBack A (k + m) m' n * S.blockBack A k m n := by
  induction m' with
  | zero => simp
  | succ m' ih =>
    rw [← add_assoc, blockBack_succ', ih, blockBack_succ', mul_assoc, add_assoc]

theorem blockBack_one_right (k m : ℕ) : S.blockBack A k m 1 = S.strandOver A k m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [blockBack_succ, ih, show m + 1 = 1 + m from add_comm m 1, strandOver_add]
    simp [strandBack_succ, strandOver_succ]

/-- A block crosses a bundle as the bundle crosses it. -/
theorem blockOver_eq_blockBack (k m n : ℕ) : S.blockOver A k m n = S.blockBack A k n m := by
  induction m with
  | zero => simp [blockOver]
  | succ m ih => rw [blockOver, ih, blockBack_add, blockBack_one_right]

/-- The first strand of a block may move last. -/
theorem blockOver_succ' (k m n : ℕ) :
    S.blockOver A k (m + 1) n = S.strandOver A k n * S.blockOver A (k + 1) m n := by
  rw [blockOver_eq_blockBack, blockOver_eq_blockBack, add_comm m 1, blockBack_add,
    blockBack_one_right]

/-- Moving over two bundles. -/
theorem blockOver_add (k m n n' : ℕ) :
    S.blockOver A k m (n + n') = S.blockOver A (k + n) m n' * S.blockOver A k m n := by
  rw [blockOver_eq_blockBack, blockOver_eq_blockBack, blockOver_eq_blockBack, blockBack_block_add]

theorem isHom_blockOver {k m n N : ℕ} (h : k + m + n ≤ N) :
    S.IsHom N N (S.blockOver A k m n) :=
  S.blockOver_eq_blockBack A k m n ▸ S.isHom_blockBack A (by omega)

section Loop

variable {A} (hδ : δ = -qInt (A ^ 2) 2)
include hδ

/-- A block that returns with the opposite smoothings undoes the move. -/
theorem blockBack_inv_mul_blockOver (k m n : ℕ) :
    S.blockBack A⁻¹ k m n * S.blockOver A k m n = 1 := by
  induction m generalizing k with
  | zero => simp [blockOver]
  | succ m ih =>
    rw [blockBack_succ, blockOver_succ', mul_assoc, ← mul_assoc (S.strandBack A⁻¹ k n),
      S.strandBack_inv_mul_strandOver A hδ, one_mul, ih]

/-- A block that goes over again with the opposite smoothings undoes the return. -/
theorem blockOver_mul_blockBack_inv (k m n : ℕ) :
    S.blockOver A k m n * S.blockBack A⁻¹ k m n = 1 := by
  have h := S.blockBack_inv_mul_blockOver (A := A⁻¹) (by rwa [qInt_inv_sq_two]) k n m
  rw [inv_inv, S.blockOver_eq_blockBack A⁻¹] at h
  rwa [blockOver_eq_blockBack]

variable {S}

/-- A block crossing a bundle carries the elements of the bundle along. -/
theorem IsTurn.blockBack_mul_sh {c d : ℕ} {f f' : R} (h : S.IsTurn c d f f') (k m i j : ℕ) :
    S.blockBack A k m (i + d + j) * S.sh (k + i) f =
      S.sh (k + m + i) f * S.blockBack A k m (i + c + j) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [blockBack_succ, mul_assoc, (h.strandBack_mul_sh hδ k i j).1, ← mul_assoc, ih,
      blockBack_succ, mul_assoc, show k + 1 + m = k + (m + 1) by omega]

/-- A block on its way over a bundle carries the elements of the bundle along. -/
theorem IsTurn.blockOver_mul_sh {c d : ℕ} {f f' : R} (h : S.IsTurn c d f f') (k m : ℕ) :
    S.blockOver A k m d * S.sh (k + m) f = S.sh k f * S.blockOver A k m c := by
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
  have h' := h.blockBack_mul_sh hδ' k m 0 0
  simp only [zero_add, add_zero] at h'
  conv_lhs => rw [← mul_one (S.sh (k + m) f), ← S.blockBack_inv_mul_blockOver hδ k m c,
    ← mul_assoc (S.sh (k + m) f), ← h', ← mul_assoc, ← mul_assoc,
    S.blockOver_mul_blockBack_inv hδ, one_mul]

variable (S)

/-- A block passes through nested cups in the bundle it crosses. -/
theorem blockBack_mul_sh_arcCup (k m x : ℕ) :
    S.blockBack A k m (2 * x) * S.sh k (S.arcCup x) = S.sh (k + m) (S.arcCup x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h := (IsTurn.cup (S := S) (Nat.zero_le 0)).blockBack_mul_sh hδ k m x x
    rw [sh_zero, show x + (0 + 2) + x = 2 * (x + 1) by omega,
      show x + 0 + x = 2 * x by omega] at h
    rw [arcCup_succ, map_mul, map_mul, S.sh_sh rfl, S.sh_sh rfl, ← mul_assoc, h, mul_assoc, ih]

/-- A bundle crossed by nested cups goes round them. -/
theorem blockOver_mul_sh_arcCup (p n j : ℕ) :
    S.blockOver A p n j * S.sh (p + n) (S.arcCup j) =
      S.blockBack A⁻¹ (p + j) n j * S.sh p (S.arcCup j) := by
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
  rw [← S.blockBack_mul_sh_arcCup hδ' p n j, two_mul, blockBack_add, ← mul_assoc, ← mul_assoc,
    S.blockOver_mul_blockBack_inv hδ, one_mul]

end Loop

variable {S} {c d : ℕ} {f f' : R}

theorem IsTurn.symm (h : S.IsTurn c d f f') : S.IsTurn d c f' f := by
  induction h with
  | id c => exact .id c
  | @cup c k h =>
    simpa [show c - (c - k) = k by omega] using IsTurn.cap (S := S) (Nat.sub_le c k)
  | @cap c k h =>
    simpa [show c - (c - k) = k by omega] using IsTurn.cup (S := S) (Nat.sub_le c k)
  | comp _ _ hf hg => exact hg.comp hf
  | add _ _ hf hg => exact hf.add hg
  | smul a _ hf => exact hf.smul a

/-- Strands on both sides of a turned element change sides. -/
theorem IsTurn.pad (h : S.IsTurn c d f f') (i l : ℕ) :
    S.IsTurn (i + c + l) (i + d + l) (S.sh i f) (S.sh l f') := by
  have hl : ∀ l, S.IsTurn (c + l) (d + l) f (S.sh l f') := fun l => by
    induction l with
    | zero => simpa using h
    | succ l ih => rw [sh_succ']; exact ih.stable
  induction i with
  | zero => simpa using hl l
  | succ i ih =>
    rw [sh_succ', show i + 1 + c + l = i + c + l + 1 by omega,
      show i + 1 + d + l = i + d + l + 1 by omega]
    exact ih.symm.stable.symm

variable (S)

theorem isTurn_arcCup (x : ℕ) : S.IsTurn 0 (2 * x) (S.arcCup x) (S.arcCap x) := by
  induction x with
  | zero => exact .id 0
  | succ x ih =>
    have h : S.IsTurn (2 * x) (2 * x + 2) (S.sh x S.cup) (S.sh x S.cap) := by
      simpa [show 2 * x - x = x by omega] using IsTurn.cup (S := S) (k := x) (c := 2 * x) (by omega)
    exact ih.comp h

theorem isTurn_crossing : S.IsTurn 2 2 (S.crossing A 0) (S.crossing A 0) := by
  have h : S.IsTurn 2 2 (S.cup * S.cap) (S.cup * S.cap) := by
    simpa using (IsTurn.cap (S := S) (Nat.zero_le 0)).comp (IsTurn.cup (S := S) (Nat.zero_le 0))
  simpa [crossing] using ((IsTurn.id 2).smul _).add (h.smul _)

theorem isTurn_strandBack (n : ℕ) :
    S.IsTurn (n + 1) (n + 1) (S.strandBack A 0 n) (S.strandBack A 0 n) := by
  induction n with
  | zero => simpa using IsTurn.id (S := S) 1
  | succ n ih =>
    have h₁ := (S.isTurn_crossing A).pad n 0
    rw [sh_zero, S.sh_crossing A (add_zero n)] at h₁
    have h := h₁.comp ih.stable
    rw [show S.shift (S.strandBack A 0 n) = S.strandBack A 1 n from
      S.sh_strandBack A (i := 1) rfl n] at h
    convert h using 1
    · rw [strandBack_succ, zero_add]
    · rw [add_comm n 1, S.strandBack_add]
      simp [strandBack_succ]

/-- The crossing of two bundles turns to itself. -/
theorem isTurn_blockBack (m n : ℕ) :
    S.IsTurn (m + n) (m + n) (S.blockBack A 0 m n) (S.blockBack A 0 m n) := by
  induction m with
  | zero => simpa using IsTurn.id (S := S) n
  | succ m ih =>
    have h₁ := (S.isTurn_strandBack A n).pad 0 m
    rw [sh_zero, S.sh_strandBack A (add_zero m)] at h₁
    have h₂ := ih.pad 1 0
    rw [sh_zero, S.sh_blockBack A (add_zero 1), show 1 + (m + n) + 0 = 0 + (n + 1)
        + m by omega] at h₂
    have h := h₁.comp h₂
    rw [show 0 + (n + 1) + m = m + 1 + n by omega] at h
    convert h using 1
    · rw [blockBack_succ, zero_add]
    · rw [blockBack_succ', zero_add]

end Canon.StrandShift

end
