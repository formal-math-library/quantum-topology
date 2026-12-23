/-
A layer of a drawn web, by the numbers of its strands.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# Layers of drawn webs, by the numbers of their strands

The drawing of a layer depends only on the number of strands on each side of its piece and on the
numbers of the lower and upper legs of the piece.

## Main definitions

* `Skein.WebDrawing.slab`: the drawing of a layer with given numbers.

## Main results

* `Skein.PlanarWebSignature.drawLayer_eq`: the drawing of a layer is that of its numbers.
-/

open Set Complex

namespace Skein.WebDrawing

/-- A layer with `a` strands on the left and `r` on the right of a piece with `m` lower and `n`
upper legs. -/
def slab (a m n r : ℕ) : Set ℂ :=
  {z | z.im ∈ Icc (-2 : ℝ) 0 ∧ ((∃ i < a, z.re = i) ∨
    (∃ i < r, z.re = a + m + i + (n - m) * ((z.im + 2) / 2)) ∨
    (∃ i < m, z.im ≤ -1 ∧ z.re = a + (m + n - 1) / 2 + (i - (m + n - 1) / 2) * (-1 - z.im)) ∨
    (∃ i < n, -1 ≤ z.im ∧ z.re = a + (m + n - 1) / 2 + (i - (m + n - 1) / 2) * (z.im + 1)) ∨
    (z.im = -1 ∧ z.re = a + (m + n - 1) / 2))}

/-- A set that has moved down by two. -/
theorem mem_shift_iff {A : Set ℂ} {z : ℂ} : z ∈ (fun z => z - 2 * I) '' A ↔ z + 2 * I ∈ A :=
  ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨_, h, by simp⟩⟩

/-- A function that goes from `0` to `1` between the heights `s` and `s + 2`. -/
noncomputable def ramp (s y : ℝ) : ℝ := max 0 (min 1 ((y - s) / 2))

/-- The distance of a height from the point of a piece, where all distances greater than one count
as one. -/
noncomputable def gap (s y : ℝ) : ℝ := min 1 |y - (s + 1)|

/-- A ramp is continuous. -/
theorem continuous_ramp (s : ℝ) : Continuous (ramp s) := by
  unfold ramp
  fun_prop

/-- Below its first height a ramp is zero. -/
theorem ramp_of_le {s y : ℝ} (h : y ≤ s) : ramp s y = 0 := by
  rw [ramp, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- Above its second height a ramp is one. -/
theorem ramp_of_ge {s y : ℝ} (h : s + 2 ≤ y) : ramp s y = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Between its heights a ramp is linear. -/
theorem ramp_of_mem {s y : ℝ} (h₁ : s ≤ y) (h₂ : y ≤ s + 2) : ramp s y = (y - s) / 2 := by
  rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The values of a ramp. -/
theorem ramp_mem (s y : ℝ) : ramp s y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The distance from the point of a piece is continuous. -/
theorem continuous_gap (s : ℝ) : Continuous (gap s) := by
  unfold gap
  fun_prop

/-- The distance from the point of a piece lies between zero and one. -/
theorem gap_mem (s y : ℝ) : gap s y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩

/-- Away from the point of a piece the distance is one. -/
theorem gap_of_le {s y : ℝ} (h : y ≤ s) : gap s y = 1 := by
  rw [gap, abs_of_nonpos (by linarith), min_eq_left (by linarith)]

/-- Away from the point of a piece the distance is one. -/
theorem gap_of_ge {s y : ℝ} (h : s + 2 ≤ y) : gap s y = 1 := by
  rw [gap, abs_of_nonneg (by linarith), min_eq_left (by linarith)]

/-- The distance below the point of a piece. -/
theorem gap_of_mem_left {s y : ℝ} (h : s ≤ y) (h' : y ≤ s + 1) : gap s y = s + 1 - y := by
  rw [gap, abs_of_nonpos (by linarith), min_eq_right (by linarith)]
  ring

/-- The distance above the point of a piece. -/
theorem gap_of_mem_right {s y : ℝ} (h : s + 1 ≤ y) (h' : y ≤ s + 2) : gap s y = y - (s + 1) := by
  rw [gap, abs_of_nonneg (by linarith), min_eq_right (by linarith)]

/-- The height of the point of a piece is that of the middle of its layer. -/
theorem gap_self (s : ℝ) : gap s (s + 1) = 0 := by
  rw [gap, sub_self, abs_zero, min_eq_right zero_le_one]

/-- At other heights than that of the point of a piece the distance is positive. -/
theorem gap_pos {s y : ℝ} (h : y ≠ s + 1) : 0 < gap s y :=
  lt_min one_pos (abs_pos.2 (sub_ne_zero.2 h))

/-- Above the point of a piece. -/
theorem ramp_eq_of_ge {s y : ℝ} (h : s + 1 ≤ y) : ramp s y = (1 + gap s y) / 2 := by
  rcases le_total y (s + 2) with h' | h'
  · rw [ramp_of_mem (by linarith) h', gap_of_mem_right h h']
    ring
  · rw [ramp_of_ge h', gap_of_ge h']
    norm_num

/-- Below the point of a piece. -/
theorem ramp_eq_of_le {s y : ℝ} (h : y ≤ s + 1) : ramp s y = (1 - gap s y) / 2 := by
  rcases le_total s y with h' | h'
  · rw [ramp_of_mem h' (by linarith), gap_of_mem_left h' h]
    ring
  · rw [ramp_of_le h', gap_of_le h']
    norm_num

/-- The number of strands taken up by a piece with `m` lower and `n` upper legs. -/
noncomputable def gain (m n : ℕ) (s y : ℝ) : ℝ := m + (n - m) * ramp s y

/-- The place of the leg number `i` of a piece with `m` lower and `n` upper legs. -/
noncomputable def arm (m n : ℕ) (s i y : ℝ) : ℝ :=
  (m + n - 1) / 2 + (i - (m + n - 1) / 2) * gap s y

variable {m n : ℕ} {s y : ℝ}

/-- The number of strands taken up by a piece is continuous in the height. -/
theorem continuous_gain (m n : ℕ) (s : ℝ) : Continuous (gain m n s) := by
  have := continuous_ramp s
  unfold gain
  fun_prop

/-- The place of a leg is continuous in the height. -/
theorem continuous_arm (m n : ℕ) (s i : ℝ) : Continuous (arm m n s i) := by
  have := continuous_gap s
  unfold arm
  fun_prop

/-- The legs begin in the point of their piece. -/
theorem arm_self (m n : ℕ) (s i : ℝ) : arm m n s i (s + 1) = (m + n - 1) / 2 := by
  rw [arm, gap_self, mul_zero, add_zero]

/-- Below its layer the legs of a piece are vertical. -/
theorem arm_of_le {i : ℝ} (h : y ≤ s) : arm m n s i y = i := by
  rw [arm, gap_of_le h, mul_one, add_sub_cancel]

/-- Above its layer the legs of a piece are vertical. -/
theorem arm_of_ge {i : ℝ} (h : s + 2 ≤ y) : arm m n s i y = i := by
  rw [arm, gap_of_ge h, mul_one, add_sub_cancel]

/-- Different legs meet at the height of the point of their piece only. -/
theorem eq_of_arm_eq {i j : ℝ} (hij : i ≠ j) (h : arm m n s i y = arm m n s j y) : y = s + 1 := by
  by_contra hy
  refine hij (sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (i - j) * gap s y = 0)).resolve_right
    (gap_pos hy).ne'))
  unfold arm at h
  linarith

/-- Below its layer a piece takes up its lower legs. -/
theorem gain_of_le (h : y ≤ s) : gain m n s y = m := by
  rw [gain, ramp_of_le h, mul_zero, add_zero]

/-- Above its layer a piece takes up its upper legs. -/
theorem gain_of_ge (h : s + 2 ≤ y) : gain m n s y = n := by
  rw [gain, ramp_of_ge h, mul_one, add_sub_cancel]

/-- At the height of its point a piece takes up the mean of its lower and upper legs. -/
theorem gain_self (m n : ℕ) (s : ℝ) : gain m n s (s + 1) = (m + n) / 2 := by
  rw [gain, ramp_of_mem (by linarith) (by linarith)]
  ring

/-- The number of strands taken up by a piece is not negative. -/
theorem gain_nonneg (m n : ℕ) (s y : ℝ) : 0 ≤ gain m n s y := by
  obtain ⟨h₁, h₂⟩ := ramp_mem s y
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold gain
  nlinarith

/-- The upper legs of a piece keep a distance from the strand on its right. -/
theorem arm_bounds_up {i : ℕ} (hi : i < n) (h : s + 1 ≤ y) :
    0 ≤ arm m n s i y ∧ arm m n s i y + (1 + gap s y) / 2 ≤ gain m n s y := by
  obtain ⟨h₁, h₂⟩ := gap_mem s y
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  rw [arm, gain, ramp_eq_of_ge h]
  constructor <;> nlinarith

/-- The lower legs of a piece keep a distance from the strand on its right. -/
theorem arm_bounds_down {i : ℕ} (hi : i < m) (h : y ≤ s + 1) :
    0 ≤ arm m n s i y ∧ arm m n s i y + (1 + gap s y) / 2 ≤ gain m n s y := by
  obtain ⟨h₁, h₂⟩ := gap_mem s y
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  rw [arm, gain, ramp_eq_of_le h]
  constructor <;> nlinarith

/-- The points of a piece with its first leg at the place `o`. -/
def PieceAt (m n : ℕ) (s o x y : ℝ) : Prop :=
  (∃ j < m, y ≤ s + 1 ∧ x = o + arm m n s j y) ∨ (∃ j < n, s + 1 ≤ y ∧ x = o + arm m n s j y) ∨
    y = s + 1 ∧ x = o + (m + n - 1) / 2

/-- A piece with legs consists of its legs. -/
theorem pieceAt_iff_of_pos {o x : ℝ} (h : 0 < m + n) : PieceAt m n s o x y ↔
    (∃ j < m, y ≤ s + 1 ∧ x = o + arm m n s j y) ∨ ∃ j < n, s + 1 ≤ y ∧ x = o + arm m n s j y := by
  rw [PieceAt, ← or_assoc, or_iff_left_iff_imp]
  rintro ⟨rfl, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inr ⟨0, by omega, le_rfl, by rw [arm_self]⟩
  · exact .inl ⟨0, hm, le_rfl, by rw [arm_self]⟩

/-- Below its layer one sees the lower legs of a piece. -/
theorem pieceAt_of_le {m n : ℕ} {s o x y : ℝ} (h : y ≤ s) :
    PieceAt m n s o x y ↔ ∃ j < m, x = o + (j : ℕ) := by
  have h₁ : y ≤ s + 1 := by linarith
  have h₂ : ¬s + 1 ≤ y := by linarith
  have h₃ : y ≠ s + 1 := by linarith
  simp [PieceAt, arm_of_le h, h₁, h₂, h₃]

/-- Above its layer one sees the upper legs of a piece. -/
theorem pieceAt_of_ge {m n : ℕ} {s o x y : ℝ} (h : s + 2 ≤ y) :
    PieceAt m n s o x y ↔ ∃ j < n, x = o + (j : ℕ) := by
  have h₁ : s + 1 ≤ y := by linarith
  have h₂ : ¬y ≤ s + 1 := by linarith
  have h₃ : y ≠ s + 1 := by linarith
  simp [PieceAt, arm_of_ge h, h₁, h₂, h₃]

/-- The points of a cup. -/
theorem pieceAt_cup {s o x y : ℝ} : PieceAt 0 2 s o x y ↔
    s + 1 ≤ y ∧ (x = o + (1 - gap s y) / 2 ∨ x = o + (1 + gap s y) / 2) := by
  have e₁ : arm 0 2 s (0 : ℕ) y = (1 - gap s y) / 2 := by norm_num [arm]; ring
  have e₂ : arm 0 2 s (1 : ℕ) y = (1 + gap s y) / 2 := by norm_num [arm]; ring
  rw [pieceAt_iff_of_pos two_pos, ← e₁, ← e₂]
  simp only [Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false, false_or,
    and_or_left]

/-- The points of a cap. -/
theorem pieceAt_cap {s o x y : ℝ} : PieceAt 2 0 s o x y ↔
    y ≤ s + 1 ∧ (x = o + (1 - gap s y) / 2 ∨ x = o + (1 + gap s y) / 2) := by
  have e₁ : arm 2 0 s (0 : ℕ) y = (1 - gap s y) / 2 := by norm_num [arm]; ring
  have e₂ : arm 2 0 s (1 : ℕ) y = (1 + gap s y) / 2 := by norm_num [arm]; ring
  rw [pieceAt_iff_of_pos two_pos, ← e₁, ← e₂]
  simp only [Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false, false_or, or_false,
    and_or_left]

/-- The points of a layer between the heights `s` and `s + 2`. -/
theorem mem_slab_iff {a m n r : ℕ} {s : ℝ} {w z : ℂ} (h₁ : w.re = z.re)
    (h₂ : w.im = z.im - (s + 2)) : w ∈ slab a m n r ↔ z.im ∈ Icc s (s + 2) ∧
      ((∃ i < a, z.re = i) ∨ PieceAt m n s a z.re z.im ∨
        ∃ i < r, z.re = a + gain m n s z.im + (i : ℕ)) := by
  simp only [slab, mem_ofPred_eq, h₁, h₂, PieceAt, mem_Icc]
  refine (and_congr_left' (and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith))).trans (and_congr_right fun ⟨h₃, h₄⟩ => ?_)
  rw [or_comm (b := ∃ i < r, _)]
  refine or_congr_right (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [gain, ramp_of_mem h₃ h₄]
    constructor <;> intro h <;> linarith
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by linarith, ?_⟩ <;>
      rw [e, arm, gap_of_mem_left h₃ (by linarith)] <;> ring
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by linarith, ?_⟩ <;>
      rw [e, arm, gap_of_mem_right (by linarith) h₄] <;> ring
  · exact and_congr_left' (by constructor <;> intro h <;> linarith)

/-- A layer turned upside down. -/
theorem mem_slab_comm {a m n r : ℕ} {w z : ℂ} (h₁ : w.re = z.re) (h₂ : w.im = -2 - z.im) :
    w ∈ slab a m n r ↔ z ∈ slab a n m r := by
  simp only [slab, mem_ofPred_eq, h₁, h₂, mem_Icc]
  rw [or_left_comm (a := ∃ i < m, _)]
  refine and_congr (by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith)
    (or_congr_right (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by linarith, ?_⟩ <;> rw [e] <;> ring
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by linarith, ?_⟩ <;> rw [e] <;> ring
  · constructor <;> rintro ⟨h, e⟩ <;> refine ⟨by linarith, ?_⟩ <;> rw [e] <;> ring

/-- Two layers, one above the other. -/
theorem layers_iff {a b c y : ℝ} {p q t : Prop} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : a ≤ y → y ≤ b → (p ↔ t)) (h₂ : b ≤ y → y ≤ c → (q ↔ t)) :
    y ∈ Icc a b ∧ p ∨ y ∈ Icc b c ∧ q ↔ y ∈ Icc a c ∧ t := by
  constructor
  · rintro (⟨h, hp⟩ | ⟨h, hq⟩)
    · exact ⟨⟨h.1, h.2.trans hbc⟩, (h₁ h.1 h.2).1 hp⟩
    · exact ⟨⟨hab.trans h.1, h.2⟩, (h₂ h.1 h.2).1 hq⟩
  · rintro ⟨h, ht⟩
    rcases le_total y b with h' | h'
    · exact .inl ⟨⟨h.1, h'⟩, (h₁ h.1 h').2 ht⟩
    · exact .inr ⟨⟨h', h.2⟩, (h₂ h' h.2).2 ht⟩

/-- The points of two layers. -/
theorem mem_two_slabs_iff {a m n r a' m' n' r' : ℕ} {z : ℂ} :
    z ∈ (fun z => z - 2 * I) '' slab a m n r ∪ slab a' m' n' r' ↔
      z.im ∈ Icc (-4) (-2) ∧ ((∃ i < a, z.re = (i : ℕ)) ∨ PieceAt m n (-4) a z.re z.im ∨
        ∃ i < r, z.re = a + gain m n (-4) z.im + (i : ℕ)) ∨
      z.im ∈ Icc (-2) 0 ∧ ((∃ i < a', z.re = (i : ℕ)) ∨ PieceAt m' n' (-2) a' z.re z.im ∨
        ∃ i < r', z.re = a' + gain m' n' (-2) z.im + (i : ℕ)) := by
  have e₁ : z + 2 * I ∈ slab a m n r ↔ _ :=
    mem_slab_iff (s := -4) (w := z + 2 * I) (z := z) (by simp) (by simp; ring)
  have e₂ : z ∈ slab a' m' n' r' ↔ _ := mem_slab_iff (s := -2) (w := z) (z := z) rfl (by simp)
  rw [mem_union, mem_shift_iff, e₁, e₂, show (-4 : ℝ) + 2 = -2 by norm_num,
    show (-2 : ℝ) + 2 = 0 by norm_num]

end Skein.WebDrawing

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature}

/-- The drawing of a layer depends only on the numbers of its strands and legs. -/
theorem drawLayer_eq (x : S.Layer) : drawLayer x =
    slab x.1.length x.2.1.dom.length x.2.1.cod.length x.2.2.length := by
  have e : ∀ (p q : ℝ), (⟨p, q⟩ : ℂ) = p + q * I := fun p q => by
    apply Complex.ext <;> simp
  have h₁ : ∀ {z : ℂ} (p q : ℝ), z ∈ segment ℝ ((p : ℂ) - 2 * I) q ↔
      z.im ∈ Icc (-2 : ℝ) 0 ∧ z.re = p + (q - p) * ((z.im + 2) / 2) := fun {z} p q => by
    rw [mem_segment_iff (by simp), mem_Icc, ← and_assoc]
    refine and_congr (by simp) ⟨fun h => ?_, fun h => ?_⟩
    · simp at h
      linarith
    · simp
      linarith
  have h₂ : ∀ {z : ℂ} (p q : ℝ), z ∈ segment ℝ ((p : ℂ) - 2 * I) (q - I) ↔
      z.im ∈ Icc (-2 : ℝ) (-1) ∧ z.re = p + (q - p) * (z.im + 2) := fun {z} p q => by
    rw [mem_segment_iff (by simp), mem_Icc, ← and_assoc]
    refine and_congr (by simp) ⟨fun h => ?_, fun h => ?_⟩
    · simp at h
      linarith
    · simp
      linarith
  have h₃ : ∀ {z : ℂ} (p q : ℝ), z ∈ segment ℝ ((p : ℂ) - I) q ↔
      z.im ∈ Icc (-1 : ℝ) 0 ∧ z.re = p + (q - p) * (z.im + 1) := fun {z} p q => by
    rw [mem_segment_iff (by simp), mem_Icc, ← and_assoc]
    refine and_congr (by simp) ⟨fun h => ?_, fun h => ?_⟩
    · simp at h
      linarith
    · simp
      linarith
  ext z
  generalize hm : x.2.1.dom.length = m
  generalize hn : x.2.1.cod.length = n
  generalize ha : x.1.length = a
  generalize hr : x.2.2.length = r
  have k₁ (i : ℕ) := h₁ (z := z) i i
  have k₂ (i : ℕ) := h₁ (z := z) (a + m + i) (a + n + i)
  have k₃ (i : ℕ) := h₂ (z := z) (a + i) (a + (m + n - 1) / 2)
  have k₄ (i : ℕ) := h₃ (z := z) (a + (m + n - 1) / 2) (a + i)
  have k₅ : z = a + (m + n - 1) / 2 - I ↔ z.im = -1 ∧ z.re = a + ((m : ℝ) + n - 1) / 2 := by
    have := e (a + ((m : ℝ) + n - 1) / 2) (-1)
    push_cast at this
    rw [show (a + (m + n - 1) / 2 - I : ℂ) = a + (m + n - 1) / 2 + -1 * I by ring, ← this,
      Complex.ext_iff, and_comm]
  push_cast at k₁ k₂ k₃ k₄
  simp only [drawLayer, slab, piecePoint, mem_union, mem_iUnion, exists_prop, mem_singleton_iff,
    hm, hn, ha, hr, k₁, k₂, k₃, k₄, k₅]
  constructor
  · rintro ((((⟨i, hi, h, e⟩ | ⟨i, hi, h, e⟩) | ⟨i, hi, h, e⟩) | ⟨i, hi, h, e⟩) | ⟨h, e⟩)
    · exact ⟨h, .inl ⟨i, hi, by linarith⟩⟩
    · exact ⟨h, .inr (.inl ⟨i, hi, by linarith⟩)⟩
    · exact ⟨⟨h.1, by linarith [h.2]⟩, .inr (.inr (.inl ⟨i, hi, h.2, by linarith⟩))⟩
    · exact ⟨⟨by linarith [h.1], h.2⟩, .inr (.inr (.inr (.inl ⟨i, hi, h.1, by linarith⟩)))⟩
    · exact ⟨by rw [h]; constructor <;> norm_num, .inr (.inr (.inr (.inr ⟨h, e⟩)))⟩
  · rintro ⟨h, ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, h', e⟩ | ⟨i, hi, h', e⟩ | h'⟩
    · exact .inl (.inl (.inl (.inl ⟨i, hi, h, by linarith⟩)))
    · exact .inl (.inl (.inl (.inr ⟨i, hi, h, by linarith⟩)))
    · exact .inl (.inl (.inr ⟨i, hi, ⟨h.1, h'⟩, by linarith⟩))
    · exact .inl (.inr ⟨i, hi, ⟨h', h.2⟩, by linarith⟩)
    · exact .inr h'

/-- The heights of a layer. -/
theorem im_mem_of_mem_drawLayer {x : S.Layer} {z : ℂ} (hz : z ∈ drawLayer x) :
    z.im ∈ Icc (-2) 0 := by
  rw [drawLayer_eq] at hz
  exact hz.1

/-- A drawing lies in the lower half plane. -/
theorem im_nonpos_of_mem_drawing {d : List S.Layer} {z : ℂ} (hz : z ∈ drawing d) : z.im ≤ 0 := by
  induction d using List.reverseRecOn generalizing z with
  | nil => simp at hz
  | append_singleton d x ih =>
    rw [drawing_concat] at hz
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · have := ih hw
      simp
      linarith
    · exact (im_mem_of_mem_drawLayer hz).2

end Skein.PlanarWebSignature
