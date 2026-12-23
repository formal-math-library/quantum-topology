/-
Distant pieces of a drawn web exchange their heights.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Legs

/-!
# Distant pieces exchange their heights

Two layers of a drawn web, with pieces that do not meet, are carried onto the layers in which the
pieces have exchanged their heights, by a homeomorphism of the plane that moves only points of the
two layers. The pieces have any numbers of lower and upper legs, and the legs of a vertex are
carried to the corresponding legs.

## Main definitions

* `Skein.WebDrawing.sidePicture`: two pieces side by side, each at its own height.

## Main results

* `Skein.WebDrawing.exists_homeomorph_exchange`: the homeomorphism.
-/

open Set Complex Jordan Topology

namespace Skein.WebDrawing

/-! ### Two pieces side by side -/

variable (a b : ℕ) (m n : Bool → ℕ) (s : Bool → ℝ)

/-- The place of the first leg of each of two pieces, of which `false` is on the left. -/
noncomputable def place : Bool → ℝ → ℝ
  | false => fun _ => a
  | true => fun y => a + gain (m false) (n false) (s false) y + b

/-- The strands beside two pieces. -/
noncomputable def sideStrand (k : ℕ) (y : ℝ) : ℝ :=
  k + (if a ≤ k then gain (m false) (n false) (s false) y else 0) +
    if a + b ≤ k then gain (m true) (n true) (s true) y else 0

/-- The walls between the pieces and the strands. One of them is not a strand but separates the two
pieces. -/
noncomputable def sideWall (k : ℕ) (y : ℝ) : ℝ :=
  if k ≤ a then k - 1 else if k = a + 1 then
    a + gain (m false) (n false) (s false) y - 3 / 4 + gap (s true) y / 2
  else sideStrand a b m n s (k - 2) y

/-- The point of a piece. -/
noncomputable def center (i : Bool) : ℂ :=
  ⟨place a b m n s i (s i + 1) + (m i + n i - 1) / 2, s i + 1⟩

/-- Points in the columns between the walls, in the columns of the pieces their points. -/
noncomputable def columnCenter (k : ℕ) : ℂ :=
  if k = a then center a b m n s false else if k = a + b + 1 then center a b m n s true else
    ⟨(sideWall a b m n s k (-2) + sideWall a b m n s (k + 1) (-2)) / 2, -2⟩

/-- The legs of a piece, the lower ones first. -/
def leg (i : Bool) : Fin (m i) ⊕ Fin (n i) → Set ℂ
  | .inl j => graph (fun y => place a b m n s i y + arm (m i) (n i) (s i) (j : ℕ) y) (-4) (s i + 1)
  | .inr j => graph (fun y => place a b m n s i y + arm (m i) (n i) (s i) (j : ℕ) y) (s i + 1) 0

/-- The ends of the legs of a piece. -/
noncomputable def foot (i : Bool) : Fin (m i) ⊕ Fin (n i) → ℂ
  | .inl j => ⟨place a b m n s i (-4) + (j : ℕ), -4⟩
  | .inr j => ⟨place a b m n s i 0 + (j : ℕ), 0⟩

/-- Two pieces side by side with the strands beside them, from the left to the right. -/
def sidePicture (r : ℕ) : Set ℂ :=
  {z | z.im ∈ Icc (-4) 0 ∧ ((∃ k < a, z.re = (k : ℕ)) ∨
    PieceAt (m false) (n false) (s false) (place a b m n s false z.im) z.re z.im ∨
    (∃ k < b, z.re = a + gain (m false) (n false) (s false) z.im + (k : ℕ)) ∨
    PieceAt (m true) (n true) (s true) (place a b m n s true z.im) z.re z.im ∨
    ∃ k < r, z.re = a + gain (m false) (n false) (s false) z.im + b +
      gain (m true) (n true) (s true) z.im + (k : ℕ))}

variable {a b m n s} {r : ℕ}

/-- The places of the pieces are continuous in the height. -/
theorem continuous_place (i : Bool) : Continuous (place a b m n s i) := by
  have := continuous_gain (m false) (n false) (s false)
  cases i
  · exact continuous_const
  · unfold place
    fun_prop

/-- The walls are continuous. -/
theorem continuous_sideWall (k : ℕ) : Continuous (sideWall a b m n s k) := by
  have h₁ := continuous_gain (m false) (n false) (s false)
  have h₂ := continuous_gain (m true) (n true) (s true)
  have h₃ := continuous_gap (s true)
  unfold sideWall sideStrand
  split_ifs <;> fun_prop

/-- The walls on the left of both pieces. -/
theorem sideWall_of_le {k : ℕ} (h : k ≤ a) (y : ℝ) : sideWall a b m n s k y = k - 1 := if_pos h

/-- The wall that separates the two pieces. -/
theorem sideWall_succ (y : ℝ) : sideWall a b m n s (a + 1) y =
    a + gain (m false) (n false) (s false) y - 3 / 4 + gap (s true) y / 2 := by
  rw [sideWall, if_neg (by omega), if_pos rfl]

/-- The other walls are strands. -/
theorem sideWall_add_two {k : ℕ} (h : a ≤ k) (y : ℝ) :
    sideWall a b m n s (k + 2) y = sideStrand a b m n s k y := by
  rw [sideWall, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-- The strands between the two pieces. -/
theorem sideStrand_of_lt {k : ℕ} (h : a ≤ k) (h' : k < a + b) (y : ℝ) :
    sideStrand a b m n s k y = k + gain (m false) (n false) (s false) y := by
  rw [sideStrand, if_pos h, if_neg h'.not_ge, add_zero]

/-- The strands on the right of both pieces. -/
theorem sideStrand_of_ge {k : ℕ} (h : a + b ≤ k) (y : ℝ) : sideStrand a b m n s k y =
    k + gain (m false) (n false) (s false) y + gain (m true) (n true) (s true) y := by
  rw [sideStrand, if_pos (by omega), if_pos h]

/-- The walls follow each other from the left to the right. -/
theorem sideWall_lt (k : ℕ) (y : ℝ) : sideWall a b m n s k y < sideWall a b m n s (k + 1) y := by
  have h₁ := gain_nonneg (m false) (n false) (s false) y
  have h₂ := gain_nonneg (m true) (n true) (s true) y
  have h₃ := gap_mem (s true) y
  rcases lt_trichotomy k a with h | rfl | h
  · rw [sideWall_of_le h.le, sideWall_of_le h]
    push_cast
    linarith
  · rw [sideWall_of_le le_rfl, sideWall_succ]
    linarith [h₃.1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  rcases j with - | j
  · rw [add_zero, sideWall_succ, sideWall_add_two le_rfl]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [sideStrand_of_ge (by omega)]
      linarith [h₃.2]
    · rw [sideStrand_of_lt le_rfl (by omega)]
      linarith [h₃.2]
  · rw [show a + (j + 1) + 1 = a + j + 2 by omega, show a + j + 2 + 1 = a + j + 1 + 2 by omega,
      sideWall_add_two (by omega), sideWall_add_two (by omega)]
    rcases lt_trichotomy (a + j + 1) (a + b) with hb | hb | hb
    · rw [sideStrand_of_lt (by omega) (by omega), sideStrand_of_lt (by omega) hb]
      push_cast
      linarith
    · rw [sideStrand_of_lt (by omega) (by omega), sideStrand_of_ge hb.ge]
      push_cast
      linarith
    · rw [sideStrand_of_ge (by omega), sideStrand_of_ge (by omega)]
      push_cast
      linarith

/-- The wall on the left of a piece. -/
theorem sideWall_left (i : Bool) (y : ℝ) : sideWall a b m n s (cond i (a + b + 1) a) y ≤
    place a b m n s i y - 3 / 4 + gap (s i) y / 2 := by
  have h₃ := gap_mem (s i) y
  cases i
  · rw [cond_false, sideWall_of_le le_rfl, place]
    linarith [h₃.1]
  · rw [cond_true, place]
    rcases b with - | b
    · rw [add_zero, sideWall_succ]
      norm_num
    · rw [show a + (b + 1) + 1 = a + b + 2 by omega, sideWall_add_two (by omega),
        sideStrand_of_lt (by omega) (by omega)]
      push_cast
      linarith [h₃.1]

/-- The wall on the right of a piece. -/
theorem sideWall_right (hs : |s true - s false| = 2) (i : Bool) (y : ℝ) :
    place a b m n s i y + gain (m i) (n i) (s i) y - (1 + gap (s i) y) / 2 <
      sideWall a b m n s (cond i (a + b + 1) a + 1) y := by
  have h₃ := gap_mem (s i) y
  cases i
  · rw [cond_false, place, sideWall_succ]
    have : 1 ≤ gap (s true) y + gap (s false) y := by
      have h₄ := gap_mem (s true) y
      rw [gap] at h₃ h₄ ⊢
      rw [gap]
      by_contra! h
      have h₁ : |y - (s true + 1)| < 1 := by
        by_contra! h'
        rw [min_eq_left h'] at h
        linarith [h₃.1]
      have h₂ : |y - (s false + 1)| < 1 := by
        by_contra! h'
        rw [min_eq_left h'] at h
        linarith [h₄.1]
      have := abs_sub (y - (s false + 1)) (y - (s true + 1))
      rw [show y - (s false + 1) - (y - (s true + 1)) = s true - s false by ring, hs] at this
      linarith
    linarith
  · rw [cond_true, place, sideWall_add_two (by omega), sideStrand_of_ge le_rfl]
    push_cast
    linarith [h₃.1]

/-- The point of a piece lies between the walls beside it. -/
theorem center_mem (hs : |s true - s false| = 2) (i : Bool) :
    (center a b m n s i).re ∈ Ioo (sideWall a b m n s (cond i (a + b + 1) a) (s i + 1))
      (sideWall a b m n s (cond i (a + b + 1) a + 1) (s i + 1)) := by
  have h₁ := sideWall_left (a := a) (b := b) (m := m) (n := n) (s := s) i (s i + 1)
  have h₂ := sideWall_right (a := a) (b := b) (m := m) (n := n) hs i (s i + 1)
  have hm : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  rw [gap_self] at h₁ h₂
  rw [gain_self] at h₂
  simp only [center]
  constructor <;> linarith

/-- The legs of a piece are arcs. -/
theorem isArc_leg {i : Bool} (h₁ : -4 ≤ s i) (h₂ : s i ≤ -2) (x : Fin (m i) ⊕ Fin (n i)) :
    IsArc (leg a b m n s i x) (center a b m n s i) (foot a b m n s i x) := by
  have hc (j : ℝ) : Continuous fun y => place a b m n s i y + arm (m i) (n i) (s i) j y :=
    (continuous_place i).add (continuous_arm _ _ _ _)
  rcases x with j | j
  · have := (isArc_graph (hc (j : ℕ)).continuousOn (by linarith : -4 < s i + 1)).symm
    rwa [arm_self, arm_of_le h₁] at this
  · have := isArc_graph (hc (j : ℕ)).continuousOn (by linarith : s i + 1 < 0)
    rwa [arm_self, arm_of_ge (by linarith)] at this

/-- Two legs of a piece meet only in its point. -/
theorem leg_inter_leg {i : Bool} (h₁ : -4 ≤ s i) (h₂ : s i ≤ -2) {x y : Fin (m i) ⊕ Fin (n i)}
    (hxy : x ≠ y) : leg a b m n s i x ∩ leg a b m n s i y = {center a b m n s i} := by
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
    ⟨(isArc_leg h₁ h₂ x).left_mem, (isArc_leg h₁ h₂ y).left_mem⟩)
  have key {j : ℝ} (h : z.re = place a b m n s i z.im + arm (m i) (n i) (s i) j z.im)
      (h' : z.im = s i + 1) : z = center a b m n s i :=
    Complex.ext (by rw [h, h', arm_self]; rfl) h'
  have key' {j k : ℕ} (hjk : j ≠ k)
      (h : z.re = place a b m n s i z.im + arm (m i) (n i) (s i) j z.im)
      (h' : z.re = place a b m n s i z.im + arm (m i) (n i) (s i) k z.im) :
      z = center a b m n s i :=
    key h (eq_of_arm_eq (Nat.cast_injective.ne hjk) (add_left_cancel (h.symm.trans h')))
  rcases x with j | j <;> rcases y with k | k
  · exact key' (fun e => hxy (congrArg _ (Fin.ext e))) hz.1.2 hz.2.2
  · exact key hz.1.2 (le_antisymm hz.1.1.2 hz.2.1.1)
  · exact key hz.1.2 (le_antisymm hz.2.1.2 hz.1.1.1)
  · exact key' (fun e => hxy (congrArg _ (Fin.ext e))) hz.1.2 hz.2.2

/-- The point in the column of a piece. -/
theorem columnCenter_cond (i : Bool) :
    columnCenter a b m n s (cond i (a + b + 1) a) = center a b m n s i := by
  cases i
  · exact if_pos rfl
  · exact (if_neg (by simp only [cond_true]; omega)).trans (if_pos rfl)

/-- Two pieces side by side form stars between walls. -/
theorem isStripStars_side (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2) (hs' : |s true - s false| = 2) :
    IsStripStars 4 (a + b + r + 2) (sideWall a b m n s)
      (fun x : Σ i, Fin (m i) ⊕ Fin (n i) => cond x.1 (a + b + 1) a) (columnCenter a b m n s)
      (fun x => foot a b m n s x.1 x.2) fun x => leg a b m n s x.1 x.2 := by
  have him : ∀ i, (center a b m n s i).im ∈ Ioo (-4) 0 := fun i =>
    ⟨by simp only [center]; linarith [hs i], by simp only [center]; linarith [hs i]⟩
  refine ⟨fun x => ?_, fun k hk => ?_, fun x => ?_, fun x => ?_, fun x z hz => ?_,
    fun x y hxy hκ => ?_⟩
  · cases x.1
    · simp only [cond_false]
      omega
    · simp only [cond_true]
      omega
  · unfold columnCenter
    split_ifs with h₁ h₂
    · subst h₁
      exact ⟨him false, center_mem hs' false⟩
    · subst h₂
      exact ⟨him true, center_mem hs' true⟩
    · have := sideWall_lt (a := a) (b := b) (m := m) (n := n) (s := s) k (-2)
      exact ⟨⟨by norm_num, by norm_num⟩, by dsimp only; linarith, by dsimp only; linarith⟩
  · rw [columnCenter_cond]
    exact isArc_leg (hs x.1).1 (hs x.1).2 x.2
  · rcases x with ⟨i, j | j⟩
    · exact .inr rfl
    · exact .inl rfl
  · have h₁ := sideWall_left (a := a) (b := b) (m := m) (n := n) (s := s) x.1 z.im
    have h₂ := sideWall_right (a := a) (b := b) (m := m) (n := n) hs' x.1 z.im
    have h₃ := gap_mem (s x.1) z.im
    have h₄ := hs x.1
    rcases x with ⟨i, j | j⟩ <;> obtain ⟨⟨h₅, h₆⟩, e⟩ := hz <;> dsimp only at *
    · have := arm_bounds_down (n := n i) j.2 h₆
      refine ⟨⟨by linarith [h₃.2], by linarith⟩, h₅.eq_or_lt.imp (fun h => Complex.ext ?_ h.symm)
        fun h => ⟨h, by linarith⟩⟩
      rw [e, ← h, arm_of_le h₄.1]
      rfl
    · have := arm_bounds_up (m := m i) j.2 h₅
      refine ⟨⟨by linarith [h₃.2], by linarith⟩, h₆.eq_or_lt.imp (fun h => Complex.ext ?_ h)
        fun h => ⟨by linarith, h⟩⟩
      rw [e, show z.im = 0 from h, arm_of_ge (by linarith)]
      rfl
  · rw [columnCenter_cond]
    obtain ⟨i, x⟩ := x
    obtain ⟨i', y⟩ := y
    obtain rfl : i = i' := by
      cases i <;> cases i' <;> simp only [cond_true, cond_false] at hκ <;> first | rfl | omega
    exact leg_inter_leg (hs i).1 (hs i).2 fun e => hxy (congrArg (Sigma.mk i) e)

/-- The strands, as walls. -/
theorem exists_sideWall_iff {x y : ℝ} :
    (∃ k, (1 ≤ k ∧ k ≠ a + 1 ∧ k ≤ a + b + r + 1) ∧ x = sideWall a b m n s k y) ↔
      ∃ k < a + b + r, x = sideStrand a b m n s k y := by
  constructor
  · rintro ⟨k, ⟨h₁, h₂, h₃⟩, e⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    rcases lt_or_ge k a with h | h
    · refine ⟨k, by omega, ?_⟩
      rw [e, sideWall_of_le h, sideStrand, if_neg (by omega), if_neg (by omega)]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      exact ⟨k, by omega, by rw [e, sideWall_add_two (by omega)]⟩
  · rintro ⟨k, hk, e⟩
    rcases lt_or_ge k a with h | h
    · refine ⟨k + 1, by omega, ?_⟩
      rw [e, sideWall_of_le h, sideStrand, if_neg (by omega), if_neg (by omega)]
      push_cast
      ring
    · exact ⟨k + 2, by omega, by rw [e, sideWall_add_two h]⟩

/-- The first piece below the second. -/
theorem exchange_eq_left (h₀ : s false = -4) (h₁ : s true = -2) :
    (fun z => z - 2 * I) '' slab a (m false) (n false) (b + m true + r) ∪
        slab (a + n false + b) (m true) (n true) r = sidePicture a b m n s r := by
  ext z
  rw [mem_two_slabs_iff]
  refine layers_iff (by norm_num) (by norm_num) (fun _ h => ?_) fun h _ => ?_
  · simp only [place, h₀, h₁, pieceAt_of_le (s := -2) h, gain_of_le (s := -2) h, exists_lt_add_iff,
      Nat.cast_add, add_assoc]
  · have h' : (-4 : ℝ) + 2 ≤ z.im := by linarith
    simp only [place, h₀, h₁, pieceAt_of_ge h', gain_of_ge h', exists_lt_add_iff, Nat.cast_add,
      add_assoc, or_assoc]

/-- The first piece above the second. -/
theorem exchange_eq_right (h₀ : s false = -2) (h₁ : s true = -4) :
    (fun z => z - 2 * I) '' slab (a + m false + b) (m true) (n true) r ∪
        slab a (m false) (n false) (b + n true + r) = sidePicture a b m n s r := by
  ext z
  rw [mem_two_slabs_iff]
  refine layers_iff (by norm_num) (by norm_num) (fun _ h => ?_) fun h _ => ?_
  · simp only [place, h₀, h₁, pieceAt_of_le (s := -2) h, gain_of_le (s := -2) h, exists_lt_add_iff,
      Nat.cast_add, add_assoc, or_assoc]
  · have h' : (-4 : ℝ) + 2 ≤ z.im := by linarith
    simp only [place, h₀, h₁, pieceAt_of_ge h', gain_of_ge h', exists_lt_add_iff, Nat.cast_add,
      add_assoc]

/-- The points of a piece are those of its legs and its point. -/
theorem pieceAt_iff {i : Bool} (h₁ : -4 ≤ s i) (h₂ : s i ≤ -2) {z : ℂ} :
    z.im ∈ Icc (-4) 0 ∧ PieceAt (m i) (n i) (s i) (place a b m n s i z.im) z.re z.im ↔
      (∃ x, z ∈ leg a b m n s i x) ∨ z = center a b m n s i := by
  constructor
  · rintro ⟨h, ⟨j, hj, h₃, e⟩ | ⟨j, hj, h₃, e⟩ | ⟨h₃, e⟩⟩
    · exact .inl ⟨.inl ⟨j, hj⟩, ⟨h.1, h₃⟩, e⟩
    · exact .inl ⟨.inr ⟨j, hj⟩, ⟨h₃, h.2⟩, e⟩
    · exact .inr (Complex.ext (by rw [e, h₃]; rfl) h₃)
  · rintro (⟨j | j, ⟨h₃, h₄⟩, e⟩ | rfl)
    · exact ⟨⟨h₃, by linarith⟩, .inl ⟨j, j.2, h₄, e⟩⟩
    · exact ⟨⟨by linarith, h₄⟩, .inr (.inl ⟨j, j.2, h₃, e⟩)⟩
    · exact ⟨⟨by simp only [center]; linarith, by simp only [center]; linarith⟩,
        .inr (.inr ⟨rfl, rfl⟩)⟩

/-- Two pieces side by side consist of walls, legs and points. -/
theorem sidePicture_eq (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2) : sidePicture a b m n s r =
    {z | z.im ∈ Icc (-4) 0 ∧
      ∃ k, (1 ≤ k ∧ k ≠ a + 1 ∧ k ≤ a + b + r + 1) ∧ z.re = sideWall a b m n s k z.im} ∪
    ((⋃ x : Σ i, Fin (m i) ⊕ Fin (n i), leg a b m n s x.1 x.2) ∪
      {center a b m n s false, center a b m n s true}) := by
  ext z
  have h₀ := pieceAt_iff (a := a) (b := b) (m := m) (n := n) (hs false).1 (hs false).2 (z := z)
  have h₁ := pieceAt_iff (a := a) (b := b) (m := m) (n := n) (hs true).1 (hs true).2 (z := z)
  have h₂ : (∃ k < a + b + r, z.re = sideStrand a b m n s k z.im) ↔ (∃ k < a, z.re = (k : ℕ)) ∨
      (∃ k < b, z.re = a + gain (m false) (n false) (s false) z.im + (k : ℕ)) ∨
      ∃ k < r, z.re = a + gain (m false) (n false) (s false) z.im + b +
        gain (m true) (n true) (s true) z.im + (k : ℕ) := by
    rw [exists_lt_add_iff, exists_lt_add_iff, or_assoc]
    refine or_congr ?_ (or_congr ?_ ?_) <;>
      refine exists_congr fun k => and_congr_right fun hk => ?_
    · rw [sideStrand, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [sideStrand_of_lt (by omega) (by omega), Nat.cast_add, add_right_comm]
    · rw [sideStrand_of_ge (by omega)]
      push_cast
      constructor <;> intro h <;> linarith
  simp only [sidePicture, mem_union, mem_iUnion, Sigma.exists, Bool.exists_bool, mem_insert_iff,
    mem_singleton_iff, mem_ofPred_eq, exists_sideWall_iff, h₂]
  rw [or_or_or_comm, ← h₀, ← h₁, ← and_or_left, ← and_or_left]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true]
  · rintro ((h | h | h) | h | h) <;> simp only [h, true_or, or_true]

/-- The end of a leg does not depend on the heights of the pieces. -/
theorem foot_congr {s' : Bool → ℝ} (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2)
    (hs' : ∀ i, -4 ≤ s' i ∧ s' i ≤ -2) (i : Bool) : foot a b m n s i = foot a b m n s' i := by
  have h₁ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) →
      gain (m false) (n false) (s false) (-4) = m false := fun h => gain_of_le (h false).1
  have h₂ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) →
      gain (m false) (n false) (s false) 0 = n false := fun h =>
    gain_of_ge (by linarith [(h false).2])
  funext x
  rcases x with j | j <;> cases i <;> simp only [foot, place, h₁ hs, h₁ hs', h₂ hs, h₂ hs']

/-- At the sides of the two layers the walls do not depend on the heights of the pieces. -/
theorem sideWall_congr {s' : Bool → ℝ} (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2)
    (hs' : ∀ i, -4 ≤ s' i ∧ s' i ≤ -2) (k : ℕ) {y : ℝ} (hy : y = 0 ∨ y = -4) :
    sideWall a b m n s k y = sideWall a b m n s' k y := by
  have h₁ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) → ∀ i,
      gain (m i) (n i) (s i) (-4) = m i := fun h i => gain_of_le (h i).1
  have h₂ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) → ∀ i,
      gain (m i) (n i) (s i) 0 = n i := fun h i => gain_of_ge (by linarith [(h i).2])
  have h₃ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) → ∀ i, gap (s i) (-4) = 1 :=
    fun h i => gap_of_le (h i).1
  have h₄ : ∀ {s : Bool → ℝ}, (∀ i, -4 ≤ s i ∧ s i ≤ -2) → ∀ i, gap (s i) 0 = 1 :=
    fun h i => gap_of_ge (by linarith [(h i).2])
  rcases hy with rfl | rfl <;> simp only [sideWall, sideStrand, h₁ hs, h₁ hs', h₂ hs, h₂ hs', h₃ hs,
    h₃ hs', h₄ hs, h₄ hs']

/-- Distant pieces exchange their heights. -/
theorem exists_homeomorph_sidePicture {s' : Bool → ℝ} (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2)
    (hs' : ∀ i, -4 ≤ s' i ∧ s' i ≤ -2) (hd : |s true - s false| = 2)
    (hd' : |s' true - s' false| = 2) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → g z = z) ∧
      g '' sidePicture a b m n s r = sidePicture a b m n s' r ∧
      (∀ i, g (center a b m n s i) = center a b m n s' i) ∧
      ∀ i x, g '' leg a b m n s i x = leg a b m n s' i x := by
  have H := isStripStars_side (a := a) (b := b) (m := m) (n := n) (r := r) hs' hd'
  rw [show (fun x : Σ i, Fin (m i) ⊕ Fin (n i) => foot a b m n s' x.1 x.2) =
    fun x => foot a b m n s x.1 x.2 from funext fun x => by rw [foot_congr hs' hs]] at H
  obtain ⟨g, h₁, h₂, h₃, h₄⟩ := (isStripStars_side hs hd).exists_homeomorph H four_pos
    continuous_sideWall continuous_sideWall (fun k _ y _ => sideWall_lt k y)
    (fun k _ y _ => sideWall_lt k y) (fun k _ => sideWall_congr hs hs' k (.inl rfl))
    fun k _ => sideWall_congr hs hs' k (.inr rfl)
  have h₅ : ∀ i, g (center a b m n s i) = center a b m n s' i := fun i => by
    rw [← columnCenter_cond, h₃ _ (by cases i <;> simp only [cond_true, cond_false] <;> omega),
      columnCenter_cond]
  refine ⟨g, h₁, ?_, h₅, fun i x => h₄ ⟨i, x⟩⟩
  rw [sidePicture_eq hs, sidePicture_eq hs', image_union, image_union, image_iUnion, image_pair,
    h₅, h₅, iUnion_congr h₄, image_walls fun k hk => h₂ k (by omega)]

/-- Near its point one sees the upper legs of a piece as straight segments. -/
theorem eventually_mem_leg_iff (hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2) (hd : |s true - s false| = 2)
    {i : Bool} (hm : m i = 0) (j : Fin (n i)) : ∀ᶠ w in 𝓝 (center a b m n s i),
      w ∈ leg a b m n s i (.inr j) ↔ w ∈ segment ℝ (center a b m n s i)
        (center a b m n s i + PlanarWebSignature.legDirection (n i) j) := by
  have h₀ : (center a b m n s i).im < 0 := by
    simp only [center]
    linarith [hs i]
  have h₁ : (center a b m n s i).re = place a b m n s i (s i + 1) + (n i - 1) / 2 := by
    simp only [center, hm, Nat.cast_zero, zero_add]
  have h₄ : leg a b m n s i (.inr j) = graph (fun y => place a b m n s i y +
      arm (m i) (n i) (s i) (j : ℕ) y) (center a b m n s i).im 0 := rfl
  rw [h₄]
  refine eventually_mem_graph_iff h₀ h₁ rfl fun y h₂ h₃ => ?_
  rw [hm]
  congr 1
  cases i
  · rfl
  · have key : gain (m false) (n false) (s false) y =
        gain (m false) (n false) (s false) (s true + 1) := by
      rcases abs_choice (s true - s false) with h | h <;> rw [h] at hd
      · rw [gain_of_ge (by linarith), gain_of_ge (by linarith)]
      · rw [gain_of_le (by linarith), gain_of_le (by linarith)]
    simp only [place, key]

/-- Distant pieces exchange their heights by a homeomorphism of the plane that does not move the
points off the two layers. The vertices are carried to their new places with their legs. -/
theorem exists_homeomorph_exchange (a b r m₀ n₀ m₁ n₁ : ℕ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → g z = z) ∧
      g '' ((fun z => z - 2 * I) '' slab a m₀ n₀ (b + m₁ + r) ∪ slab (a + n₀ + b) m₁ n₁ r) =
        (fun z => z - 2 * I) '' slab (a + m₀ + b) m₁ n₁ r ∪ slab a m₀ n₀ (b + n₁ + r) ∧
      (m₀ = 0 → CarriesLegs g n₀ 0 ⟨a + (n₀ - 1) / 2, -3⟩ ⟨a + (n₀ - 1) / 2, -1⟩) ∧
      (m₁ = 0 → CarriesLegs g n₁ 0 ⟨a + n₀ + b + (n₁ - 1) / 2, -1⟩
        ⟨a + m₀ + b + (n₁ - 1) / 2, -3⟩) := by
  let m : Bool → ℕ := fun i => cond i m₁ m₀
  let n : Bool → ℕ := fun i => cond i n₁ n₀
  let s : Bool → ℝ := fun i => cond i (-2) (-4)
  let s' : Bool → ℝ := fun i => cond i (-4) (-2)
  have hs : ∀ i, -4 ≤ s i ∧ s i ≤ -2 := fun i => by cases i <;> norm_num [s]
  have hs' : ∀ i, -4 ≤ s' i ∧ s' i ≤ -2 := fun i => by cases i <;> norm_num [s']
  have hd : |s true - s false| = 2 := by norm_num [s]
  have hd' : |s' true - s' false| = 2 := by norm_num [s']
  obtain ⟨g, h₁, h₂, h₃, h₄⟩ := exists_homeomorph_sidePicture (a := a) (b := b) (m := m) (n := n)
    (r := r) hs hs' hd hd'
  have key (i : Bool) (hm : m i = 0) :
      CarriesLegs g (n i) 0 (center a b m n s i) (center a b m n s' i) :=
    carriesLegs_of_image (a := fun j => leg a b m n s i (.inr j)) (h₃ i)
      (fun j => by
        rw [add_zero, Nat.mod_eq_of_lt j.2]
        exact eventually_mem_leg_iff hs hd hm j)
      (eventually_mem_leg_iff hs' hd' hm) fun j => h₄ i (.inr j)
  rw [← exchange_eq_left rfl rfl, ← exchange_eq_right rfl rfl] at h₂
  refine ⟨g, h₁, h₂, fun h => ?_, fun h => ?_⟩
  · convert key false h using 1
    all_goals first | rfl | apply Complex.ext <;> norm_num [center, place, m, n, s, s', h]
  · have e₁ : gain (m false) (n false) (s false) (s true + 1) = n₀ :=
      gain_of_ge (by norm_num [s])
    have e₂ : gain (m false) (n false) (s' false) (s' true + 1) = m₀ :=
      gain_of_le (by norm_num [s'])
    convert key true h using 1
    all_goals first | rfl | apply Complex.ext <;> simp only [center, place, e₁, e₂] <;>
      norm_num [m, n, s, s', h]

end Skein.WebDrawing
