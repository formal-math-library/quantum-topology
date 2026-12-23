import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Crossings of two blocks of strands

For a sequence of units `T i` that satisfies the braid relations on the strands below `N`, the
word `blockCross T s a b` crosses the block of `a` strands that starts at the position `s` over
the following block of `b` strands. The rightmost letter acts first. The file proves how such
words decompose, how they carry the generators of one block to the other side, and that the
opposite crossing of inverse generators is the inverse.
-/

namespace QuiverSeries.RibbonSkein

variable {A : Type*} [Monoid A]

/-- The braid relations of the generators between the strands below `N`. -/
structure IsBraidSeq (T : ℕ → Aˣ) (N : ℕ) : Prop where
  /-- generators far apart commute -/
  comm : ∀ i j, i + 2 ≤ j → j + 1 < N → T i * T j = T j * T i
  /-- neighbouring generators braid -/
  braid : ∀ i, i + 2 < N → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)

/-- The inverse generators satisfy the braid relations. -/
theorem IsBraidSeq.inv {T : ℕ → Aˣ} {N : ℕ} (h : IsBraidSeq T N) :
    IsBraidSeq (fun i => (T i)⁻¹) N where
  comm i j hij hj := by
    rw [← mul_inv_rev, ← mul_inv_rev, h.comm i j hij hj]
  braid i hi := by
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← mul_assoc,
      h.braid i hi]

/-- The word `T s * T (s + 1) * ⋯ * T (s + k - 1)`. -/
def asc (T : ℕ → Aˣ) (s : ℕ) : ℕ → Aˣ
  | 0 => 1
  | k + 1 => asc T s k * T (s + k)

/-- The crossing of the block of `a` strands at `s` with the next `b` strands. -/
def blockCross (T : ℕ → Aˣ) (s a : ℕ) : ℕ → Aˣ
  | 0 => 1
  | b + 1 => asc T (s + b) a * blockCross T s a b

variable {T : ℕ → Aˣ}

/-- An ascending word in two pieces. -/
theorem asc_add (s k l : ℕ) : asc T s (k + l) = asc T s k * asc T (s + k) l := by
  induction l with
  | zero => simp [asc]
  | succ l ih => rw [← Nat.add_assoc, asc, ih, asc, mul_assoc, Nat.add_assoc s k l]

/-- An ascending word, split at its first letter. -/
theorem asc_succ' (s k : ℕ) : asc T s (k + 1) = T s * asc T (s + 1) k := by
  rw [Nat.add_comm k 1, asc_add]
  simp [asc]

/-- What commutes with the letters commutes with an ascending word. -/
theorem commute_asc {x : Aˣ} {s k : ℕ} (h : ∀ i, s ≤ i → i < s + k → Commute x (T i)) :
    Commute x (asc T s k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    exact (ih fun i hi hi' => h i hi (by omega)).mul_right (h _ (by omega) (by omega))

/-- What commutes with the letters commutes with a crossing of blocks. -/
theorem commute_blockCross {x : Aˣ} {s a b : ℕ}
    (h : ∀ i, s ≤ i → i + 1 < s + a + b → Commute x (T i)) :
    Commute x (blockCross T s a b) := by
  induction b with
  | zero => exact Commute.one_right x
  | succ b ih =>
    exact (commute_asc fun i hi hi' => h i (by omega) (by omega)).mul_right
      (ih fun i hi hi' => h i hi (by omega))

variable {N : ℕ} (hT : IsBraidSeq T N)
include hT

/-- Generators far apart commute, in either order. -/
theorem IsBraidSeq.commute {i j : ℕ} (hij : i + 2 ≤ j ∨ j + 2 ≤ i) (hi : i + 1 < N)
    (hj : j + 1 < N) : Commute (T i) (T j) := by
  rcases hij with h | h
  · exact hT.comm i j h hj
  · exact (hT.comm j i h hi).symm

/-- An ascending word shifts a generator by one. -/
theorem asc_mul_gen {t a l : ℕ} (hl : t ≤ l) (hl' : l + 1 < t + a) (hN : t + a < N) :
    asc T t a * T l = T (l + 1) * asc T t a := by
  obtain ⟨k, rfl⟩ : ∃ k, l = t + k := ⟨l - t, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, a = k + 2 + r := ⟨a - (k + 2), by omega⟩
  have h2 : asc T (t + (k + 2)) r * T (t + k) = T (t + k) * asc T (t + (k + 2)) r :=
    (commute_asc fun i _ _ => hT.commute (.inl (by omega)) (by omega) (by omega)).symm.eq
  have h1 : asc T t k * T (t + k + 1) = T (t + k + 1) * asc T t k :=
    (commute_asc fun i _ _ => hT.commute (.inr (by omega)) (by omega) (by omega)).symm.eq
  have e : asc T t (k + 2) = asc T t k * T (t + k) * T (t + k + 1) := rfl
  rw [asc_add, mul_assoc, h2, e]
  calc asc T t k * T (t + k) * T (t + k + 1) * (T (t + k) * asc T (t + (k + 2)) r)
      = asc T t k * (T (t + k) * T (t + k + 1) * T (t + k)) * asc T (t + (k + 2)) r := by
        simp only [mul_assoc]
    _ = asc T t k * (T (t + k + 1) * T (t + k) * T (t + k + 1)) * asc T (t + (k + 2)) r := by
        rw [hT.braid _ (by omega)]
    _ = asc T t k * T (t + k + 1) * (T (t + k) * T (t + k + 1) * asc T (t + (k + 2)) r) := by
        simp only [mul_assoc]
    _ = T (t + k + 1) * asc T t k * (T (t + k) * T (t + k + 1) * asc T (t + (k + 2)) r) := by
        rw [h1]
    _ = T (t + k + 1) * (asc T t k * T (t + k) * T (t + k + 1) * asc T (t + (k + 2)) r) := by
        simp only [mul_assoc]

/-- A crossing of blocks carries a generator inside the left block to the right. -/
theorem blockCross_mul_gen_left {s a b l : ℕ} (hl : s ≤ l) (hl' : l + 1 < s + a)
    (hN : s + a + b ≤ N) : blockCross T s a b * T l = T (l + b) * blockCross T s a b := by
  induction b with
  | zero => simp [blockCross]
  | succ b ih =>
    rw [blockCross, mul_assoc, ih (by omega), ← mul_assoc,
      asc_mul_gen hT (by omega) (by omega) (by omega), mul_assoc, Nat.add_assoc]

/-- A crossing of two unions of left blocks. -/
theorem blockCross_add_left (s a₁ a₂ b : ℕ) (hN : s + a₁ + a₂ + b ≤ N) :
    blockCross T s (a₁ + a₂) b = blockCross T s a₁ b * blockCross T (s + a₁) a₂ b := by
  induction b with
  | zero => simp [blockCross]
  | succ b ih =>
    have hc : asc T (s + b + a₁) a₂ * blockCross T s a₁ b =
        blockCross T s a₁ b * asc T (s + b + a₁) a₂ :=
      (commute_blockCross fun i _ hi => (commute_asc fun j hj hj' =>
        hT.commute (.inl (by omega)) (by omega) (by omega)).symm).eq
    rw [blockCross, blockCross, blockCross, asc_add, ih (by omega),
      show s + a₁ + b = s + b + a₁ by omega, mul_assoc, ← mul_assoc (asc T (s + b + a₁) a₂), hc]
    simp only [mul_assoc]

omit hT in
/-- A crossing of two unions of right blocks. -/
theorem blockCross_add_right (s a b₁ b₂ : ℕ) :
    blockCross T s a (b₁ + b₂) = blockCross T (s + b₁) a b₂ * blockCross T s a b₁ := by
  induction b₂ with
  | zero => simp [blockCross]
  | succ b₂ ih =>
    rw [← Nat.add_assoc, blockCross, blockCross, ih, ← mul_assoc, Nat.add_assoc s b₁ b₂]

omit hT in
/-- A block of no strands crosses by the empty word. -/
theorem blockCross_zero_left (s b : ℕ) : blockCross T s 0 b = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [blockCross, ih, asc, one_mul]

omit hT in
/-- The crossing of one strand over `b` strands undoes the word of the inverse generators. -/
theorem blockCross_one_mul_asc_inv (t k : ℕ) :
    blockCross T t 1 k * asc (fun i => (T i)⁻¹) t k = 1 := by
  induction k with
  | zero => simp [blockCross, asc]
  | succ k ih =>
    rw [blockCross]
    simp only [asc, Nat.add_zero, one_mul]
    rw [mul_assoc, ← mul_assoc (blockCross T t 1 k), ih, one_mul, mul_inv_cancel]

/-- The crossing of blocks with inverse generators is inverse to the crossing back. -/
theorem blockCross_mul_blockCross_inv (s a b : ℕ) (hN : s + a + b ≤ N) :
    blockCross T s b a * blockCross (fun i => (T i)⁻¹) s a b = 1 := by
  induction b with
  | zero => rw [blockCross_zero_left, blockCross, one_mul]
  | succ b ih =>
    rw [blockCross_add_left hT s b 1 a (by omega), blockCross, mul_assoc,
      ← mul_assoc (blockCross T (s + b) 1 a), blockCross_one_mul_asc_inv, one_mul, ih (by omega)]

/-- A crossing of blocks in four parts: the middle crossing acts first. -/
theorem blockCross_middle (s i u : ℕ) (hN : s + 2 * (u + i) ≤ N) :
    blockCross T s (u + i) (i + u) = blockCross T (s + i) u u * blockCross T (s + i + u) i u *
      blockCross T s u i * blockCross T (s + u) i i := by
  rw [blockCross_add_right, blockCross_add_left hT (s + i) u i u (by omega),
    blockCross_add_left hT s u i i (by omega)]
  simp only [mul_assoc]

end QuiverSeries.RibbonSkein
