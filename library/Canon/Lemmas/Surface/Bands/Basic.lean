/-
Noncrossing bands along a circle and the height function folding it into a tree.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Noncrossing bands along a circle

The circle of length `L` is cut into finitely many intervals, and every interval is matched with
another one of its length, the two being the ends of a band.  When bands do not cross, gluing the
two ends of every band to each other, one of them reversed, folds the circle into a tree.  Cut at
the start of an interval, the root, the circle becomes `[0, L]`, the height in the tree over the
root goes up along the first end of every band and down along the second one, and the points
identified in the tree are those of equal height with nothing lower between them.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions and results

* `Surface.Bands`: the intervals and the matching.
* `Surface.Bands.pos`, `Surface.Bands.levelHeight`: positions and height over a root.
* `Surface.Bands.Level`: the points of one node of the tree.
* `Surface.Bands.Level.induction`: a relation which holds at the two ends of every band holds
  within every node.
-/

noncomputable section

open Finset

open scoped Classical

namespace Surface

/-- Intervals which cut a circle of length `L`, matched into bands without crossings. -/
structure Bands (L : ℝ) where
  /-- The intervals. -/
  Index : Type
  /-- There are finitely many. -/
  [fintypeIndex : Fintype Index]
  /-- The circle has a length. -/
  L_pos : 0 < L
  /-- The start of an interval, read on the line over the circle. -/
  start : Index → ℝ
  /-- The length of an interval. -/
  len : Index → ℝ
  /-- The other end of a band. -/
  mate : Index → Index
  /-- No interval is empty. -/
  len_pos : ∀ i, 0 < len i
  /-- The other end of the other end is the end itself. -/
  mate_mate : ∀ i, mate (mate i) = i
  /-- The two ends of a band are different intervals. -/
  mate_ne : ∀ i, mate i ≠ i
  /-- The two ends of a band have one length. -/
  len_mate : ∀ i, len (mate i) = len i
  /-- Every point is in an interval. -/
  exists_mem : ∀ t, ∃ i, toIcoMod L_pos 0 (t - start i) < len i
  /-- The intervals do not overlap. -/
  disjoint : ∀ i j, i ≠ j → len i ≤ toIcoMod L_pos 0 (start j - start i)
  /-- Seen from one of its two ends, a band has with an end of another band also its other end. -/
  noncrossing : ∀ i, ∃ k, (k = i ∨ k = mate i) ∧ ∀ j, j ≠ k →
    toIcoMod L_pos 0 (start j - start k) < toIcoMod L_pos 0 (start (mate k) - start k) →
    toIcoMod L_pos 0 (start (mate j) - start k) < toIcoMod L_pos 0 (start (mate k) - start k)

namespace Bands

variable {L : ℝ} (B : Bands L)

/-- The intervals form a finite type. -/
instance instFintypeIndex : Fintype B.Index :=
  B.fintypeIndex

/-- The position of an interval when the circle is cut at the root. -/
def pos (root i : B.Index) : ℝ :=
  toIcoMod B.L_pos 0 (B.start i - B.start root)

variable {B} {root i j : B.Index}

/-- Positions are not negative. -/
theorem pos_nonneg : 0 ≤ B.pos root i :=
  (toIcoMod_mem_Ico' B.L_pos _).1

/-- Positions are less than the length of the circle. -/
theorem pos_lt : B.pos root i < L :=
  (toIcoMod_mem_Ico' B.L_pos _).2

/-- The root is at position zero. -/
@[simp] theorem pos_self : B.pos root root = 0 := by
  rw [pos, sub_self, toIcoMod_apply_left]

/-- Differences of positions are differences of starts up to turns. -/
theorem exists_pos_sub_pos (root i j : B.Index) :
    ∃ z : ℤ, B.start j - B.start i = B.pos root j - B.pos root i + z • L := by
  refine ⟨toIcoDiv B.L_pos 0 (B.start j - B.start root) -
    toIcoDiv B.L_pos 0 (B.start i - B.start root), ?_⟩
  have h₁ := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (B.start j - B.start root)
  have h₂ := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (B.start i - B.start root)
  simp only [pos, sub_smul]
  linarith

/-- The offset of a later interval is the difference of the positions. -/
theorem toIcoMod_sub_of_le (h : B.pos root i ≤ B.pos root j) :
    toIcoMod B.L_pos 0 (B.start j - B.start i) = B.pos root j - B.pos root i := by
  obtain ⟨z, hz⟩ := exists_pos_sub_pos root i j
  have := pos_lt (B := B) (root := root) (i := j)
  have := pos_nonneg (B := B) (root := root) (i := i)
  refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, z, hz⟩

/-- The offset of an earlier interval goes round the root. -/
theorem toIcoMod_sub_of_lt (h : B.pos root j < B.pos root i) :
    toIcoMod B.L_pos 0 (B.start j - B.start i) = L + B.pos root j - B.pos root i := by
  obtain ⟨z, hz⟩ := exists_pos_sub_pos root i j
  have := pos_lt (B := B) (root := root) (i := i)
  have := pos_nonneg (B := B) (root := root) (i := j)
  refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, z - 1, ?_⟩
  rw [hz, sub_smul, one_smul]
  ring

/-- Different intervals have different positions. -/
theorem pos_injective (root : B.Index) : Function.Injective (B.pos root) := by
  intro i j h
  by_contra hne
  have := B.disjoint i j hne
  rw [toIcoMod_sub_of_le h.le, h, sub_self] at this
  linarith [B.len_pos i]

/-- An interval ends before a later one starts. -/
theorem pos_add_len_le_of_lt (h : B.pos root i < B.pos root j) :
    B.pos root i + B.len i ≤ B.pos root j := by
  have := B.disjoint i j fun e => (e ▸ h).false
  rw [toIcoMod_sub_of_le h.le] at this
  linarith

/-- No interval reaches over the root. -/
theorem pos_add_len_le (root i : B.Index) : B.pos root i + B.len i ≤ L := by
  rcases eq_or_ne i root with rfl | hne
  · by_contra h
    rcases eq_or_ne (B.mate i) i with e | e
    · exact B.mate_ne i e
    · have := B.disjoint i (B.mate i) e.symm
      rw [toIcoMod_sub_of_le (root := i) (by rw [pos_self]; exact pos_nonneg)] at this
      simp only [pos_self, sub_zero, zero_add, not_le] at *
      linarith [pos_lt (B := B) (root := i) (i := B.mate i)]
  · have h0 : B.pos root root < B.pos root i := by
      rw [pos_self]
      exact lt_of_le_of_ne pos_nonneg fun e =>
        hne (pos_injective root ((pos_self).trans e)).symm
    have := B.disjoint i root hne
    rw [toIcoMod_sub_of_lt h0, pos_self] at this
    linarith

/-- Every point of the cut circle is in an interval. -/
theorem exists_pos_le_lt (root : B.Index) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < L) :
    ∃ i, B.pos root i ≤ t ∧ t < B.pos root i + B.len i := by
  obtain ⟨i, hi⟩ := B.exists_mem (t + B.start root)
  refine ⟨i, ?_⟩
  have hu := toIcoMod_mem_Ico' B.L_pos (t + B.start root - B.start i)
  have hd := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (t + B.start root - B.start i)
  have hp := toIcoMod_add_toIcoDiv_zsmul B.L_pos 0 (B.start i - B.start root)
  have hle := pos_add_len_le root i
  have hp0 := pos_nonneg (B := B) (root := root) (i := i)
  have : B.pos root i + toIcoMod B.L_pos 0 (t + B.start root - B.start i) = t := by
    have h' : toIcoMod B.L_pos 0 t =
        B.pos root i + toIcoMod B.L_pos 0 (t + B.start root - B.start i) := by
      refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith [hu.1], by linarith⟩,
        toIcoDiv B.L_pos 0 (t + B.start root - B.start i) +
          toIcoDiv B.L_pos 0 (B.start i - B.start root), ?_⟩
      simp only [pos, add_smul]
      linarith
    rw [← h']
    exact (toIcoMod_eq_self B.L_pos).2 ⟨h₀, by linarith⟩
  exact ⟨by linarith [hu.1], by linarith⟩

/-- The end of an interval is the start of another one or the end of the circle. -/
theorem exists_pos_eq_end (h : B.pos root i + B.len i < L) :
    ∃ j, B.pos root j = B.pos root i + B.len i := by
  have := pos_nonneg (B := B) (root := root) (i := i)
  have := B.len_pos i
  obtain ⟨j, hj₁, hj₂⟩ := exists_pos_le_lt root (t := B.pos root i + B.len i) (by linarith) h
  refine ⟨j, le_antisymm hj₁ ?_⟩
  rcases lt_trichotomy (B.pos root i) (B.pos root j) with hlt | heq | hlt
  · exact pos_add_len_le_of_lt hlt
  · obtain rfl := pos_injective root heq
    linarith
  · have := pos_add_len_le_of_lt hlt
    linarith [B.len_pos i]

/-! ### Nesting -/

variable (B) in
/-- The first end of a band when the circle is cut at the root. -/
def IsOpener (root i : B.Index) : Prop :=
  B.pos root i < B.pos root (B.mate i)

/-- Exactly one end of every band is the first one. -/
theorem isOpener_mate_iff : B.IsOpener root (B.mate i) ↔ ¬ B.IsOpener root i := by
  simp only [IsOpener, B.mate_mate, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => B.mate_ne i (pos_injective root e)⟩

/-- The root comes first in its band. -/
theorem isOpener_root (root : B.Index) : B.IsOpener root root :=
  lt_of_le_of_ne (pos_self.trans_le pos_nonneg) fun e =>
    B.mate_ne root (pos_injective root e).symm

/-- An interval from which the root is no nearer than the other end comes first in its band. -/
theorem isOpener_of_offset (hne : B.mate i ≠ root)
    (h : toIcoMod B.L_pos 0 (B.start (B.mate i) - B.start i) ≤
      toIcoMod B.L_pos 0 (B.start root - B.start i)) : B.IsOpener root i := by
  by_contra hop
  have hμ : 0 < B.pos root (B.mate i) :=
    lt_of_le_of_ne pos_nonneg fun e => hne (pos_injective root (pos_self.trans e)).symm
  have hlt : B.pos root (B.mate i) < B.pos root i :=
    lt_of_le_of_ne (not_lt.1 hop) fun e => B.mate_ne i (pos_injective root e)
  rw [toIcoMod_sub_of_lt hlt,
    toIcoMod_sub_of_lt (show B.pos root root < B.pos root i by rw [pos_self]; linarith),
    pos_self] at h
  linarith

/-- An end inside a band has its other end inside it. -/
theorem mem_Ioo_mate (h₁ : B.pos root i < B.pos root j)
    (h₂ : B.pos root j < B.pos root (B.mate i)) :
    B.pos root i < B.pos root (B.mate j) ∧ B.pos root (B.mate j) < B.pos root (B.mate i) := by
  have hne : ∀ {a b : B.Index}, a ≠ b → B.pos root a ≠ B.pos root b :=
    fun h e => h (pos_injective root e)
  have hji : B.mate j ≠ i := fun e => by
    rw [← e, B.mate_mate] at h₂
    exact h₂.false
  have hjmi : B.mate j ≠ B.mate i := fun e => by
    have := congrArg B.mate e
    rw [B.mate_mate, B.mate_mate] at this
    exact (this ▸ h₁).false
  obtain ⟨k, hk, hin⟩ := B.noncrossing i
  rcases hk with rfl | rfl
  · have hj := hin j fun e => (e ▸ h₁).false
    rw [toIcoMod_sub_of_le h₁.le, toIcoMod_sub_of_le (h₁.trans h₂).le] at hj
    have := hj (by linarith)
    rcases lt_or_gt_of_ne (hne hji) with hlt | hlt
    · rw [toIcoMod_sub_of_lt hlt] at this
      linarith [pos_lt (B := B) (root := root) (i := B.mate k),
        pos_nonneg (B := B) (root := root) (i := B.mate j)]
    · rw [toIcoMod_sub_of_le hlt.le] at this
      exact ⟨hlt, by linarith⟩
  · rw [B.mate_mate] at hin
    by_contra hout
    rw [not_and_or, not_lt, not_lt] at hout
    have hmj := hin (B.mate j) hjmi
    rw [toIcoMod_sub_of_lt (h₁.trans h₂), B.mate_mate, toIcoMod_sub_of_lt h₂] at hmj
    have : toIcoMod B.L_pos 0 (B.start (B.mate j) - B.start (B.mate i)) <
        L + B.pos root i - B.pos root (B.mate i) := by
      rcases hout with hle | hle
      · rw [toIcoMod_sub_of_lt (lt_of_le_of_lt hle (h₁.trans h₂))]
        linarith [lt_of_le_of_ne hle (hne hji)]
      · rw [toIcoMod_sub_of_le hle]
        linarith [pos_lt (B := B) (root := root) (i := B.mate j),
          pos_nonneg (B := B) (root := root) (i := i)]
    linarith [hmj this]

/-- Another band lies inside, around, before or after a band. -/
theorem cases_of_isOpener (hi : B.IsOpener root i) (hj : B.IsOpener root j) (hne : j ≠ i) :
    (B.pos root i + B.len i ≤ B.pos root j ∧
        B.pos root (B.mate j) + B.len j ≤ B.pos root (B.mate i)) ∨
      (B.pos root j + B.len j ≤ B.pos root i ∧
        B.pos root (B.mate i) + B.len i ≤ B.pos root (B.mate j)) ∨
      B.pos root (B.mate j) + B.len j ≤ B.pos root i ∨
      B.pos root (B.mate i) + B.len i ≤ B.pos root j := by
  have hle : ∀ {a b : B.Index}, B.pos root a < B.pos root b →
      B.pos root a + B.len a ≤ B.pos root b := fun h => pos_add_len_le_of_lt h
  have hle' : ∀ {a b : B.Index}, B.pos root (B.mate a) < B.pos root b →
      B.pos root (B.mate a) + B.len a ≤ B.pos root b := fun {a _} h => B.len_mate a ▸ hle h
  rcases lt_or_gt_of_ne fun e => hne (pos_injective root e) with h | h
  · rcases lt_trichotomy (B.pos root (B.mate j)) (B.pos root i) with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl (hle' h')))
    · exfalso
      have e := pos_injective root h'
      rw [← e] at hi
      simp only [IsOpener, B.mate_mate] at hi
      linarith
    · refine Or.inr (Or.inl ⟨hle h, hle' (mem_Ioo_mate h h').2⟩)
  · rcases lt_trichotomy (B.pos root j) (B.pos root (B.mate i)) with h' | h' | h'
    · exact Or.inl ⟨hle h, hle' (mem_Ioo_mate h h').2⟩
    · exfalso
      have e := pos_injective root h'
      rw [e] at hj
      simp only [IsOpener, B.mate_mate] at hj
      linarith
    · exact Or.inr (Or.inr (Or.inr (hle' h')))

/-! ### Height -/

variable (B)

/-- The part of an interval before a point. -/
def ramp (root i : B.Index) (t : ℝ) : ℝ :=
  max 0 (min (B.len i) (t - B.pos root i))

/-- The height of a point in one band alone. -/
def profile (root i : B.Index) (t : ℝ) : ℝ :=
  B.ramp root i t - B.ramp root (B.mate i) t

/-- The height in the tree over the root. -/
def levelHeight (root : B.Index) (t : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (B.IsOpener root), B.profile root i t

/-- The two points of the cut circle are one point of the tree. -/
def Level (root : B.Index) (u w : ℝ) : Prop :=
  B.levelHeight root u = B.levelHeight root w ∧
    ∀ t, min u w ≤ t → t ≤ max u w → B.levelHeight root u ≤ B.levelHeight root t

variable {B} {t u w : ℝ}

/-- Before an interval its ramp is zero. -/
theorem ramp_of_le (h : t ≤ B.pos root i) : B.ramp root i t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- After an interval its ramp is the whole length. -/
theorem ramp_of_ge (h : B.pos root i + B.len i ≤ t) : B.ramp root i t = B.len i := by
  rw [ramp, min_eq_left (by linarith), max_eq_right (B.len_pos i).le]

/-- Within an interval the ramp goes up with slope one. -/
theorem ramp_of_mem (h₀ : B.pos root i ≤ t) (h₁ : t ≤ B.pos root i + B.len i) :
    B.ramp root i t = t - B.pos root i := by
  rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Before a band its profile is zero. -/
theorem profile_of_le (hi : B.IsOpener root i) (h : t ≤ B.pos root i) :
    B.profile root i t = 0 := by
  have := hi.le
  rw [profile, ramp_of_le h, ramp_of_le (by linarith), sub_zero]

/-- After a band its profile is zero. -/
theorem profile_of_ge (hi : B.IsOpener root i)
    (h : B.pos root (B.mate i) + B.len i ≤ t) : B.profile root i t = 0 := by
  have := hi.le
  rw [profile, ramp_of_ge (by linarith), ramp_of_ge (by rw [B.len_mate]; linarith), B.len_mate,
    sub_self]

/-- Between the two ends of a band its profile is the length. -/
theorem profile_of_between (h : B.pos root i + B.len i ≤ t) (h' : t ≤ B.pos root (B.mate i)) :
    B.profile root i t = B.len i := by
  rw [profile, ramp_of_ge h, ramp_of_le h', sub_zero]

/-- Profiles are not negative. -/
theorem profile_nonneg (hi : B.IsOpener root i) : 0 ≤ B.profile root i t := by
  have h := hi.le
  simp only [profile, ramp, B.len_mate]
  have : min (B.len i) (t - B.pos root (B.mate i)) ≤ min (B.len i) (t - B.pos root i) :=
    min_le_min_left _ (by linarith)
  have := max_le_max_left 0 this
  linarith

/-- A point outside every band has height zero. -/
theorem levelHeight_eq_zero
    (h : ∀ i, B.IsOpener root i → t ≤ B.pos root i ∨ B.pos root (B.mate i) + B.len i ≤ t) :
    B.levelHeight root t = 0 :=
  sum_eq_zero fun i hi => (h i (mem_filter.1 hi).2).elim (profile_of_le (mem_filter.1 hi).2)
    (profile_of_ge (mem_filter.1 hi).2)

/-- Heights are not negative. -/
theorem levelHeight_nonneg : 0 ≤ B.levelHeight root t :=
  sum_nonneg fun _ hi => profile_nonneg (mem_filter.1 hi).2

/-- The height at the root is zero. -/
theorem levelHeight_zero : B.levelHeight root 0 = 0 :=
  sum_eq_zero fun _ hi => profile_of_le (mem_filter.1 hi).2 pos_nonneg

/-- The height is zero again after the whole turn. -/
theorem levelHeight_L : B.levelHeight root L = 0 :=
  sum_eq_zero fun i hi => profile_of_ge (mem_filter.1 hi).2
    (by simpa [B.len_mate] using pos_add_len_le root (B.mate i))

/-- The band of an opener, at a point from its first end to its last one. -/
theorem profile_of_mem {u : ℝ} (hi : B.IsOpener root i) (hu : u ≤ B.len i)
    (h₀ : B.pos root i + u ≤ t) (h₁ : t ≤ B.pos root (B.mate i) + B.len i - u) :
    u ≤ B.profile root i t := by
  have := pos_add_len_le_of_lt hi
  rcases le_total u 0 with hu0 | hu0
  · linarith [profile_nonneg (t := t) hi]
  rcases le_total t (B.pos root i + B.len i) with h | h
  · rcases le_total (B.pos root i) t with h' | h'
    · rw [profile, ramp_of_mem h' h, ramp_of_le (by linarith), sub_zero]
      linarith
    · linarith [profile_nonneg (t := t) hi]
  · rcases le_total t (B.pos root (B.mate i)) with h' | h'
    · rw [profile_of_between h h']
      exact hu
    · rw [profile, ramp_of_ge h, ramp_of_mem h' (by rw [B.len_mate]; linarith)]
      linarith [profile_nonneg (t := t) hi]

/-- Another band is lowest at the two ends of a band. -/
private theorem profile_le_of_ne (hi : B.IsOpener root i) (hj : B.IsOpener root j) (hne : j ≠ i)
    {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ B.len i)
    (h₀ : B.pos root i + u ≤ t) (h₁ : t ≤ B.pos root (B.mate i) + B.len i - u) :
    B.profile root j (B.pos root i + u) =
        B.profile root j (B.pos root (B.mate i) + B.len i - u) ∧
      B.profile root j (B.pos root i + u) ≤ B.profile root j t := by
  have := pos_add_len_le_of_lt hi
  rcases cases_of_isOpener hi hj hne with ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
  · rw [profile_of_le hj (by linarith), profile_of_ge hj (by linarith)]
    exact ⟨rfl, profile_nonneg hj⟩
  · rw [profile_of_between (by linarith) (by linarith),
      profile_of_between (t := B.pos root (B.mate i) + B.len i - u) (by linarith) (by linarith),
      profile_of_between (t := t) (by linarith) (by linarith)]
    exact ⟨rfl, le_rfl⟩
  · rw [profile_of_ge hj (by linarith), profile_of_ge hj (by linarith)]
    exact ⟨rfl, profile_nonneg hj⟩
  · rw [profile_of_le hj (by linarith), profile_of_le hj (by linarith)]
    exact ⟨rfl, profile_nonneg hj⟩

/-- The height split into one band and all the others. -/
private theorem levelHeight_eq_add (hi : B.IsOpener root i) (t : ℝ) :
    B.levelHeight root t = B.profile root i t +
      ∑ j ∈ (univ.filter (B.IsOpener root)).erase i, B.profile root j t :=
  (add_sum_erase _ (fun j => B.profile root j t) (mem_filter.2 ⟨mem_univ i, hi⟩)).symm

/-- Between the two ends of a band nothing is lower than they are. -/
theorem levelHeight_pair (hi : B.IsOpener root i) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ B.len i) :
    B.levelHeight root (B.pos root i + u) =
        B.levelHeight root (B.pos root (B.mate i) + B.len i - u) ∧
      ∀ t, B.pos root i + u ≤ t → t ≤ B.pos root (B.mate i) + B.len i - u →
        B.levelHeight root (B.pos root i + u) + (B.profile root i t - u) ≤
          B.levelHeight root t := by
  have hle := pos_add_len_le_of_lt hi
  have he₁ : B.profile root i (B.pos root i + u) = u := by
    rw [profile, ramp_of_mem (by linarith) (by linarith), ramp_of_le (by linarith)]
    ring
  have he₂ : B.profile root i (B.pos root (B.mate i) + B.len i - u) = u := by
    rw [profile, ramp_of_ge (by linarith),
      ramp_of_mem (by linarith) (by rw [B.len_mate]; linarith)]
    ring
  refine ⟨?_, fun t h₀ h₁ => ?_⟩
  · rw [levelHeight_eq_add hi, levelHeight_eq_add hi, he₁, he₂]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    obtain ⟨hne, hj⟩ := mem_erase.1 hj
    exact (profile_le_of_ne hi (mem_filter.1 hj).2 hne hu₀ hu₁ le_rfl (by linarith)).1
  · rw [levelHeight_eq_add hi, levelHeight_eq_add hi t, he₁]
    have : ∑ j ∈ (univ.filter (B.IsOpener root)).erase i, B.profile root j (B.pos root i + u) ≤
        ∑ j ∈ (univ.filter (B.IsOpener root)).erase i, B.profile root j t :=
      sum_le_sum fun j hj => by
      obtain ⟨hne, hj⟩ := mem_erase.1 hj
      exact (profile_le_of_ne hi (mem_filter.1 hj).2 hne hu₀ hu₁ h₀ h₁).2
    linarith

/-- Along an opener the height goes up. -/
theorem levelHeight_of_isOpener (hi : B.IsOpener root i) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv₁ : v ≤ B.len i) :
    B.levelHeight root (B.pos root i + v) = B.levelHeight root (B.pos root i) + v := by
  have := pos_add_len_le_of_lt hi
  rw [levelHeight_eq_add hi, levelHeight_eq_add hi (B.pos root i),
    profile_of_le hi le_rfl, profile, ramp_of_mem (by linarith) (by linarith),
    ramp_of_le (by linarith)]
  have hrest : ∀ j ∈ (univ.filter (B.IsOpener root)).erase i,
      B.profile root j (B.pos root i + v) = B.profile root j (B.pos root i) := fun j hj => by
    obtain ⟨hne, hj⟩ := mem_erase.1 hj
    have hj := (mem_filter.1 hj).2
    rcases cases_of_isOpener hi hj hne with ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
    · rw [profile_of_le hj (by linarith), profile_of_le hj (by linarith)]
    · rw [profile_of_between (by linarith) (by linarith),
        profile_of_between (t := B.pos root i) h (by linarith)]
    · rw [profile_of_ge hj (by linarith), profile_of_ge hj h]
    · rw [profile_of_le hj (by linarith), profile_of_le hj (by linarith)]
  rw [sum_congr rfl hrest]
  ring

/-- Along a closer the height goes down. -/
theorem levelHeight_of_not_isOpener (hi : ¬ B.IsOpener root i) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv₁ : v ≤ B.len i) :
    B.levelHeight root (B.pos root i + v) = B.levelHeight root (B.pos root i) - v := by
  have ho : B.IsOpener root (B.mate i) := isOpener_mate_iff.2 hi
  have e₁ := (levelHeight_pair ho (u := B.len i - v) (by linarith)
    (by rw [B.len_mate]; linarith)).1
  have e₂ := (levelHeight_pair ho (u := B.len i) (B.len_pos i).le (by rw [B.len_mate])).1
  rw [B.mate_mate, B.len_mate, show B.pos root i + B.len i - (B.len i - v) = B.pos root i + v by
    ring] at e₁
  rw [B.mate_mate, B.len_mate, add_sub_cancel_right] at e₂
  have r₁ := levelHeight_of_isOpener ho (v := B.len i - v) (by linarith)
    (by rw [B.len_mate]; linarith)
  have r₂ := levelHeight_of_isOpener ho (v := B.len i) (B.len_pos i).le (by rw [B.len_mate])
  linarith

/-- Within an open band the height stays above its first end. -/
theorem levelHeight_lt_of_between (hi : B.IsOpener root i) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv₁ : v < B.len i) (h₀ : B.pos root i + v < t)
    (h₁ : t < B.pos root (B.mate i) + B.len i - v) :
    B.levelHeight root (B.pos root i + v) < B.levelHeight root t := by
  have hle := pos_add_len_le_of_lt hi
  have h := (levelHeight_pair hi hv₀ hv₁.le).2 t h₀.le h₁.le
  have : v < B.profile root i t := by
    rcases le_total t (B.pos root i + B.len i) with h' | h'
    · rw [profile, ramp_of_mem (by linarith) h', ramp_of_le (by linarith)]
      linarith
    · rcases le_total t (B.pos root (B.mate i)) with h'' | h''
      · rw [profile_of_between h' h'']
        exact hv₁
      · rw [profile, ramp_of_ge h', ramp_of_mem h'' (by rw [B.len_mate]; linarith)]
        linarith
  linarith

/-! ### Nodes -/

/-- Every point is at its own node. -/
theorem level_refl (u : ℝ) : B.Level root u u :=
  ⟨rfl, fun _ h₀ h₁ => by
    rw [min_self] at h₀
    rw [max_self] at h₁
    rw [le_antisymm h₀ h₁]⟩

/-- Being at one node is symmetric. -/
theorem Level.symm (h : B.Level root u w) : B.Level root w u :=
  ⟨h.1.symm, fun t h₀ h₁ => h.1 ▸ h.2 t (by rwa [min_comm]) (by rwa [max_comm])⟩

/-- Being at one node is transitive. -/
theorem Level.trans {z : ℝ} (h : B.Level root u w) (h' : B.Level root w z) :
    B.Level root u z := by
  refine ⟨h.1.trans h'.1, fun t h₀ h₁ => ?_⟩
  by_cases hin : min u w ≤ t ∧ t ≤ max u w
  · exact h.2 t hin.1 hin.2
  · refine h.1 ▸ h'.2 t ?_ ?_ <;> rcases not_and_or.1 hin with hin | hin <;>
      simp only [min_le_iff, le_max_iff, not_or] at *
    · exact Or.inr (h₀.resolve_left hin.1)
    · exact Or.inl (not_le.1 hin.2).le
    · exact Or.inl (not_le.1 hin.2).le
    · exact Or.inr (h₁.resolve_left hin.1)

/-- All points of height zero are at one node. -/
theorem level_of_eq_zero (hu : B.levelHeight root u = 0) (hw : B.levelHeight root w = 0) :
    B.Level root u w :=
  ⟨hu.trans hw.symm, fun _ _ _ => hu ▸ levelHeight_nonneg⟩

/-- The two ends of a band are at one node. -/
theorem level_pair (hi : B.IsOpener root i) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ B.len i) :
    B.Level root (B.pos root i + v) (B.pos root (B.mate i) + B.len i - v) := by
  obtain ⟨he, hbetween⟩ := levelHeight_pair hi hv₀ hv₁
  have := pos_add_len_le_of_lt hi
  refine ⟨he, fun t h₀ h₁ => ?_⟩
  rw [min_eq_left (by linarith)] at h₀
  rw [max_eq_right (by linarith)] at h₁
  linarith [hbetween t h₀ h₁, profile_of_mem hi hv₁ h₀ h₁]

/-- A reflexive and transitive relation with the pairs of the openers holds from left to right
within a node. -/
theorem Level.induction_le {S : ℝ → ℝ → Prop} (hrefl : ∀ x, 0 ≤ x → x ≤ L → S x x)
    (htrans : ∀ x y z, 0 ≤ y → y ≤ L → S x y → S y z → S x z)
    (hpair : ∀ i v, B.IsOpener root i → 0 ≤ v → v < B.len i →
      S (B.pos root i + v) (B.pos root (B.mate i) + B.len i - v))
    (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ L) (h : B.Level root u w) : S u w := by
  obtain ⟨n, hn⟩ : ∃ n, #(univ.filter fun k => u < B.pos root k + B.len k) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases huw.eq_or_lt with rfl | hlt
    · exact hrefl u hu hw
    obtain ⟨i, hi₀, hi₁⟩ := exists_pos_le_lt root hu (hlt.trans_le hw)
    obtain ⟨v, rfl⟩ : ∃ v, u = B.pos root i + v := ⟨u - B.pos root i, by ring⟩
    by_cases hi : B.IsOpener root i
    · have hle := pos_add_len_le_of_lt hi
      have hend : B.pos root (B.mate i) + B.len i - v ≤ w := by
        by_contra hcon
        have := levelHeight_lt_of_between hi (by linarith) (by linarith) hlt (not_le.1 hcon)
        linarith [h.1]
      have hend' : B.pos root (B.mate i) + B.len i ≤ L := by
        have := pos_add_len_le root (B.mate i)
        rwa [B.len_mate] at this
      refine htrans _ (B.pos root (B.mate i) + B.len i - v) _ (by linarith) (by linarith)
        (hpair i v hi (by linarith) (by linarith))
        (ih _ ?_ (by linarith) hend ((level_pair hi (by linarith) (by linarith)).symm.trans h) rfl)
      refine hn ▸ card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hk ⊢
        linarith
      · have hmem := hsub (x := i) (by simp only [mem_filter, mem_univ, true_and]; linarith)
        simp only [mem_filter, mem_univ, true_and] at hmem
        linarith
    · exfalso
      obtain ⟨δ, hδ₀, hδ₁, hδ₂⟩ : ∃ δ, 0 < δ ∧ v + δ ≤ B.len i ∧ B.pos root i + v + δ ≤ w :=
        ⟨min (B.len i - v) (w - (B.pos root i + v)),
          lt_min (by linarith) (by linarith),
          by linarith [min_le_left (B.len i - v) (w - (B.pos root i + v))],
          by linarith [min_le_right (B.len i - v) (w - (B.pos root i + v))]⟩
      have hlow := h.2 (B.pos root i + (v + δ)) (by rw [min_eq_left huw]; linarith)
        (by rw [max_eq_right huw]; linarith)
      rw [levelHeight_of_not_isOpener hi (by linarith) hδ₁,
        levelHeight_of_not_isOpener hi (by linarith) (by linarith)] at hlow
      linarith

/-- An equivalence with the pairs of all bands holds within every node. -/
theorem Level.induction {S : ℝ → ℝ → Prop} (hrefl : ∀ x, 0 ≤ x → x ≤ L → S x x)
    (hsymm : ∀ x y, S x y → S y x)
    (htrans : ∀ x y z, 0 ≤ y → y ≤ L → S x y → S y z → S x z)
    (hpair : ∀ i v, B.IsOpener root i → 0 ≤ v → v < B.len i →
      S (B.pos root i + v) (B.pos root (B.mate i) + B.len i - v))
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ L) (hw₀ : 0 ≤ w) (hw₁ : w ≤ L) (h : B.Level root u w) : S u w := by
  rcases le_total u w with huw | huw
  · exact h.induction_le hrefl htrans hpair hu₀ huw hw₁
  · exact hsymm _ _ (h.symm.induction_le hrefl htrans hpair hw₀ huw hu₁)

end Bands

end Surface

end
