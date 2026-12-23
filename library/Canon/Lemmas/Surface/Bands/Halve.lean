/-
Noncrossing bands cut lengthwise into two.
-/
import Canon.Lemmas.Surface.Bands.Basic

/-!
# Halved bands

When every band is cut lengthwise into two, every interval becomes two intervals and the circle
can be cut in the middle of one of the old ones.  Cut at the start of an old interval, the height
is zero outside the old bands and positive inside them; cut in the middle of one, it is zero only
there and in the middle of the other end of its band.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Bands.halve`: the bands of half the width.
-/

noncomputable section

open scoped Classical

namespace Surface

namespace Bands

variable {L : ℝ} (B : Bands L)

/-- The start of a half of an interval after the start of the interval. -/
def halfOffset (i : B.Index) (a : Bool) : ℝ :=
  if a then B.len i / 2 else 0

/-- The first half starts with the interval. -/
@[simp] theorem halfOffset_false (i : B.Index) : B.halfOffset i false = 0 :=
  rfl

/-- The second half starts in the middle. -/
@[simp] theorem halfOffset_true (i : B.Index) : B.halfOffset i true = B.len i / 2 :=
  rfl

/-- A half starts before the middle or there. -/
theorem halfOffset_mem (i : B.Index) (a : Bool) :
    0 ≤ B.halfOffset i a ∧ B.halfOffset i a ≤ B.len i / 2 := by
  have := B.len_pos i
  cases a <;> simp <;> linarith

/-- The offset between the halves of two intervals, when it is not negative. -/
theorem toIcoMod_half {i j : B.Index} {a b : Bool}
    (h : B.halfOffset i a ≤ B.pos i j + B.halfOffset j b) :
    toIcoMod B.L_pos 0 (B.start j + B.halfOffset j b - (B.start i + B.halfOffset i a)) =
      B.pos i j + B.halfOffset j b - B.halfOffset i a := by
  have := pos_add_len_le (B := B) i j
  have := B.len_pos j
  have := (B.halfOffset_mem i a).1
  have := (B.halfOffset_mem j b).2
  refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩,
    toIcoDiv B.L_pos 0 (B.start j - B.start i), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (B.start j - B.start i)
  simp only [pos]
  linarith

/-- Halves of different intervals have nonnegative offsets. -/
theorem halfOffset_le_of_ne {i j : B.Index} (h : j ≠ i) (a b : Bool) :
    B.halfOffset i a ≤ B.pos i j + B.halfOffset j b := by
  have h0 : B.pos i i < B.pos i j := by
    rw [pos_self]
    exact lt_of_le_of_ne pos_nonneg fun e => h (pos_injective i (pos_self.trans e)).symm
  have := pos_add_len_le_of_lt h0
  rw [pos_self] at this
  linarith [B.halfOffset_mem i a, B.halfOffset_mem j b, B.len_pos i]

/-- The offset from the first half of an interval to the second one. -/
theorem toIcoMod_half_self (i : B.Index) :
    toIcoMod B.L_pos 0 (B.start i + B.halfOffset i true - (B.start i + B.halfOffset i false)) =
      B.len i / 2 := by
  rw [B.toIcoMod_half (by simp; linarith [B.len_pos i])]
  simp

/-- The offset from the second half of an interval round to the first one. -/
theorem toIcoMod_half_self' (i : B.Index) :
    toIcoMod B.L_pos 0 (B.start i + B.halfOffset i false - (B.start i + B.halfOffset i true)) =
      L - B.len i / 2 := by
  have := pos_add_len_le (B := B) i i
  have := B.len_pos i
  rw [pos_self] at *
  exact (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by simp; ring⟩

/-- Seen from a half of the end which is used for a band, its halves do not cross the others. -/
private theorem half_noncrossing {k : B.Index}
    (hk : ∀ j, j ≠ k → B.pos k j < B.pos k (B.mate k) →
      B.pos k (B.mate j) < B.pos k (B.mate k))
    (b : Bool) (p : B.Index × Bool) (hp : p ≠ (k, b))
    (hlt : toIcoMod B.L_pos 0
        (B.start p.1 + B.halfOffset p.1 p.2 - (B.start k + B.halfOffset k b)) <
      toIcoMod B.L_pos 0
        (B.start (B.mate k) + B.halfOffset (B.mate k) (!b) - (B.start k + B.halfOffset k b))) :
    toIcoMod B.L_pos 0
        (B.start (B.mate p.1) + B.halfOffset (B.mate p.1) (!p.2) -
          (B.start k + B.halfOffset k b)) <
      toIcoMod B.L_pos 0
        (B.start (B.mate k) + B.halfOffset (B.mate k) (!b) - (B.start k + B.halfOffset k b)) := by
  obtain ⟨f, a⟩ := p
  have hμ := B.toIcoMod_half (B.halfOffset_le_of_ne (B.mate_ne k) b (!b))
  rw [hμ] at hlt ⊢
  simp only at hlt ⊢
  have hk0 := B.halfOffset_mem k b
  have hm0 := B.halfOffset_mem (B.mate k) (!b)
  have hlen := B.len_mate k
  have hl := B.len_pos k
  have hM := pos_add_len_le (B := B) k (B.mate k)
  have hlμ : B.pos k k + B.len k ≤ B.pos k (B.mate k) := pos_add_len_le_of_lt <| by
    rw [pos_self]
    exact lt_of_le_of_ne pos_nonneg
      fun e => B.mate_ne k (pos_injective k (pos_self.trans e)).symm
  rw [pos_self] at hlμ
  rcases eq_or_ne f k with rfl | hf
  · cases a <;> cases b <;> simp only [ne_eq, not_true_eq_false, Bool.not_true, Bool.not_false] at *
    · rw [B.toIcoMod_half_self' f] at hlt
      simp [hlen] at hlt ⊢
      linarith
    · rw [B.toIcoMod_half (B.halfOffset_le_of_ne (B.mate_ne f) _ _)]
      simp [hlen]
      linarith
  rw [B.toIcoMod_half (B.halfOffset_le_of_ne hf b a)] at hlt
  rcases eq_or_ne f (B.mate k) with rfl | hfμ
  · rw [B.mate_mate]
    cases a <;> cases b <;> simp [hlen] at hlt ⊢ <;> try linarith
    have := B.toIcoMod_half_self k
    simp only [halfOffset_true, halfOffset_false, add_zero, add_sub_cancel_left] at this
    rw [this]
    linarith
  have hf0 := B.halfOffset_mem f a
  have hfl := B.len_pos f
  have hlt' : B.pos k f < B.pos k (B.mate k) := by
    rcases lt_or_gt_of_ne fun e => hfμ (pos_injective k e) with h | h
    · exact h
    · have := pos_add_len_le_of_lt h
      linarith
  have hmf : B.mate f ≠ k := fun e => hfμ (by rw [← e, B.mate_mate])
  have := pos_add_len_le_of_lt (hk f hf hlt')
  rw [B.toIcoMod_half (B.halfOffset_le_of_ne hmf b (!a))]
  linarith [B.halfOffset_mem (B.mate f) (!a), B.len_mate f]

/-- The bands cut lengthwise into two. -/
abbrev halve : Bands L where
  Index := B.Index × Bool
  L_pos := B.L_pos
  start p := B.start p.1 + B.halfOffset p.1 p.2
  len p := B.len p.1 / 2
  mate p := (B.mate p.1, !p.2)
  len_pos p := half_pos (B.len_pos p.1)
  mate_mate p := by simp [B.mate_mate]
  mate_ne p h := B.mate_ne p.1 (congrArg Prod.fst h)
  len_mate p := by simp [B.len_mate]
  exists_mem t := by
    obtain ⟨i, hi⟩ := B.exists_mem t
    have h₀ := (toIcoMod_mem_Ico' B.L_pos (t - B.start i)).1
    have hd := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (t - B.start i)
    rcases lt_or_ge (toIcoMod B.L_pos 0 (t - B.start i)) (B.len i / 2) with h | h
    · exact ⟨(i, false), by simpa using h⟩
    · refine ⟨(i, true), ?_⟩
      have hL := pos_add_len_le (B := B) i i
      rw [pos_self] at hL
      rw [(toIcoMod_eq_iff (c := toIcoMod B.L_pos 0 (t - B.start i) - B.len i / 2) _).2
        ⟨⟨by linarith, by linarith [B.len_pos i]⟩, toIcoDiv B.L_pos 0 (t - B.start i),
          by simp only [halfOffset_true]; linarith⟩]
      linarith
  disjoint p q hpq := by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    have hl := B.len_pos i
    rcases eq_or_ne j i with rfl | h
    · cases a <;> cases b <;> simp only [ne_eq, not_true_eq_false] at hpq
      · rw [B.toIcoMod_half_self]
      · rw [B.toIcoMod_half_self']
        have := pos_add_len_le (B := B) j j
        rw [pos_self] at this
        linarith
    · rw [B.toIcoMod_half (B.halfOffset_le_of_ne h a b)]
      have h0 : B.pos i i < B.pos i j := by
        rw [pos_self]
        exact lt_of_le_of_ne pos_nonneg fun e => h (pos_injective i (pos_self.trans e)).symm
      have := pos_add_len_le_of_lt h0
      rw [pos_self] at this
      linarith [B.halfOffset_mem i a, B.halfOffset_mem j b]
  noncrossing p := by
    obtain ⟨i, a⟩ := p
    obtain ⟨k, hk, hin⟩ := B.noncrossing i
    rcases hk with rfl | rfl
    · exact ⟨(k, a), Or.inl rfl, fun q hq hlt => B.half_noncrossing hin a q hq hlt⟩
    · exact ⟨(B.mate i, !a), Or.inr rfl, fun q hq hlt => B.half_noncrossing hin (!a) q hq hlt⟩

variable {B} {r i : B.Index} {t : ℝ}

/-- Positions of the halves over the start of an interval. -/
theorem pos_halve (r i : B.Index) (a : Bool) :
    B.halve.pos (r, false) (i, a) = B.pos r i + B.halfOffset i a := by
  have := B.toIcoMod_half (i := r) (j := i) (a := false) (b := a)
    (by simp; linarith [pos_nonneg (B := B) (root := r) (i := i), B.halfOffset_mem i a])
  simpa [pos, halve] using this

/-- Over the start of an interval, a half comes first in its band when the interval does. -/
theorem isOpener_halve {a : Bool} :
    B.halve.IsOpener (r, false) (i, a) ↔ B.IsOpener r i := by
  show B.halve.pos (r, false) (i, a) < B.halve.pos (r, false) (B.mate i, !a) ↔ _
  rw [pos_halve, pos_halve]
  have := B.halfOffset_mem i a
  have := B.halfOffset_mem (B.mate i) (!a)
  have := B.len_pos i
  have := B.len_mate i
  refine ⟨fun h => ?_, fun h => by linarith [pos_add_len_le_of_lt h]⟩
  by_contra h'
  have := pos_add_len_le_of_lt (lt_of_le_of_ne (not_lt.1 h')
    fun e => B.mate_ne i (pos_injective r e))
  linarith

/-- Outside all bands the height is zero. -/
theorem levelHeight_halve_eq_zero
    (h : ∀ i, B.IsOpener r i → t ≤ B.pos r i ∨ B.pos r (B.mate i) + B.len i ≤ t) :
    B.halve.levelHeight (r, false) t = 0 := by
  refine levelHeight_eq_zero fun ⟨i, a⟩ hi => ?_
  show _ ∨ B.halve.pos (r, false) (B.mate i, !a) + B.len i / 2 ≤ t
  rw [pos_halve, pos_halve]
  rcases h i (isOpener_halve.1 hi) with h | h
  · exact Or.inl (by linarith [B.halfOffset_mem i a])
  · exact Or.inr (by linarith [B.halfOffset_mem (B.mate i) (!a), B.len_mate i])

/-- Inside a band the height is positive. -/
theorem levelHeight_halve_pos (hi : B.IsOpener r i) (h₀ : B.pos r i < t)
    (h₁ : t < B.pos r (B.mate i) + B.len i) : 0 < B.halve.levelHeight (r, false) t := by
  have ho : B.halve.IsOpener (r, false) (i, false) := isOpener_halve.2 hi
  have h := levelHeight_lt_of_between ho (v := 0) (t := t) le_rfl (half_pos (B.len_pos i))
    (by rw [pos_halve]; simpa using h₀)
    (by
      show t < B.halve.pos (r, false) (B.mate i, true) + B.len i / 2 - 0
      rw [pos_halve, halfOffset_true, B.len_mate]
      linarith)
  linarith [levelHeight_nonneg (B := B.halve) (root := ((r, false) : B.halve.Index))
    (t := B.halve.pos (r, false) (i, false) + 0)]

/-- Over the middle of an interval the middle of the other end of its band has height zero. -/
theorem levelHeight_mid (r : B.Index) :
    B.halve.levelHeight (r, true) (B.pos r (B.mate r)) = 0 ∧ 0 < B.pos r (B.mate r) ∧
      B.pos r (B.mate r) < L ∧
      ∀ t, 0 < t → t < L → B.halve.levelHeight (r, true) t = 0 → t = B.pos r (B.mate r) := by
  have h0 : B.pos r r < B.pos r (B.mate r) := by
    rw [pos_self]
    exact lt_of_le_of_ne pos_nonneg
      fun e => B.mate_ne r (pos_injective r (pos_self.trans e)).symm
  have hM := pos_add_len_le_of_lt h0
  rw [pos_self] at hM h0
  have hl := B.len_pos r
  have hlm := B.len_mate r
  have hML := pos_add_len_le (B := B) r (B.mate r)
  have p₁ : B.halve.pos (r, true) (B.mate r, false) = B.pos r (B.mate r) - B.len r / 2 :=
    (B.toIcoMod_half (B.halfOffset_le_of_ne (B.mate_ne r) true false)).trans (by simp)
  have p₂ : B.halve.pos (r, true) (B.mate r, true) = B.pos r (B.mate r) :=
    (B.toIcoMod_half (B.halfOffset_le_of_ne (B.mate_ne r) true true)).trans (by simp [hlm])
  have p₃ : B.halve.pos (r, true) (r, false) = L - B.len r / 2 := B.toIcoMod_half_self' r
  have p₀ : B.halve.pos (r, true) (r, true) = 0 := pos_self
  have o₁ : B.halve.IsOpener (r, true) (r, true) := by
    show B.halve.pos (r, true) (r, true) < B.halve.pos (r, true) (B.mate r, false)
    rw [p₀, p₁]
    linarith
  have o₂ : B.halve.IsOpener (r, true) (B.mate r, true) := by
    show B.halve.pos (r, true) (B.mate r, true) < B.halve.pos (r, true) (B.mate (B.mate r), false)
    rw [B.mate_mate, p₂, p₃]
    linarith
  have z : B.halve.levelHeight (r, true) (B.pos r (B.mate r)) = 0 := by
    have h := (levelHeight_pair o₁ (u := 0) le_rfl (half_pos hl).le).1
    change B.halve.levelHeight (r, true) (B.halve.pos (r, true) (r, true) + 0) =
      B.halve.levelHeight (r, true)
        (B.halve.pos (r, true) (B.mate r, false) + B.len r / 2 - 0) at h
    rw [p₀, add_zero, levelHeight_zero, p₁] at h
    rw [h]
    congr 1
    ring
  refine ⟨z, h0, by linarith, fun t ht₀ ht₁ ht => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := levelHeight_lt_of_between o₁ (v := 0) (t := t) le_rfl (half_pos hl)
      (by rw [p₀]; linarith)
      (by
        show t < B.halve.pos (r, true) (B.mate r, false) + B.len r / 2 - 0
        rw [p₁]
        linarith)
    rw [p₀, add_zero, levelHeight_zero, ht] at this
    exact this.false
  · have := levelHeight_lt_of_between o₂ (v := 0) (t := t) le_rfl
      (half_pos (B.len_pos _)) (by rw [p₂]; linarith)
      (by
        show t < B.halve.pos (r, true) (B.mate (B.mate r), false) + B.len (B.mate r) / 2 - 0
        rw [B.mate_mate, p₃, hlm]
        linarith)
    rw [p₂, add_zero, z, ht] at this
    exact this.false

end Bands

end Surface

end
