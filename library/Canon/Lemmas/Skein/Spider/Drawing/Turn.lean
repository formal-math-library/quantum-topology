/-
A turned vertex of a drawn web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Legs
import Canon.Lemmas.Skein.Spider.Drawing.Zigzag

/-!
# Turned vertices of drawn webs

Three layers in which the first leg of a vertex is bent over to the last place are carried onto a
vertex on top of vertical strands by a homeomorphism of the plane that moves only points of these
layers. The first leg becomes the last, and each other leg takes the place before it.

## Main definitions

* `Skein.WebDrawing.turnedLeg`: the legs of a vertex whose first leg is bent over.

## Main results

* `Skein.WebDrawing.exists_homeomorph_turn`: the homeomorphism.
-/

open Set Complex Jordan Topology

namespace Skein.WebDrawing

/-- The leg number `j` of a vertex with `n` legs on top of vertical strands. -/
def vertexLeg (l n j : ℕ) : Set ℂ := graph (fun y => l + arm 0 n (-2) j y) (-1) 0

/-- A vertex on top of vertical strands. -/
theorem vertex_eq (l r : ℕ) {n : ℕ} (hn : 0 < n) :
    (fun z => z - 2 * I) '' vertical 4 (l + r) ∪ slab l 0 n r =
      sideStrands 6 l r (gain 0 n (-2)) ∪ ⋃ j : Fin n, vertexLeg l n j := by
  ext z
  have e₁ : z ∈ (fun z => z - 2 * I) '' vertical 4 (l + r) ↔
      z.im ∈ Icc (-6) (-2) ∧ ∃ i < l + r, z.re = (i : ℕ) := by
    rw [mem_shift_iff, vertical, mem_ofPred_eq]
    refine and_congr ?_ (by simp)
    simp only [add_im, mul_im, re_ofNat, I_im, im_ofNat, I_re, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have e₂ : z ∈ slab l 0 n r ↔ _ := mem_slab_iff (s := -2) (w := z) (z := z) rfl (by simp)
  have e₃ : z ∈ sideStrands 6 l r (gain 0 n (-2)) ∪ ⋃ j : Fin n, vertexLeg l n j ↔
      z.im ∈ Icc (-6) 0 ∧ ((∃ k < l, z.re = (k : ℕ)) ∨
        (∃ k < r, z.re = l + (k : ℕ) + gain 0 n (-2) z.im) ∨
          ∃ j < n, -1 ≤ z.im ∧ z.re = l + arm 0 n (-2) (j : ℕ) z.im) := by
    simp only [sideStrands, vertexLeg, graph, mem_union, mem_iUnion, mem_ofPred_eq, Fin.exists_iff]
    constructor
    · rintro (⟨h, h' | h'⟩ | ⟨j, hj, ⟨h, h'⟩, e⟩)
      · exact ⟨h, .inl h'⟩
      · exact ⟨h, .inr (.inl h')⟩
      · exact ⟨⟨by linarith, h'⟩, .inr (.inr ⟨j, hj, h, e⟩)⟩
    · rintro ⟨h, h' | h' | ⟨j, hj, h', e⟩⟩
      · exact .inl ⟨h, .inl h'⟩
      · exact .inl ⟨h, .inr h'⟩
      · exact .inr ⟨j, hj, ⟨h', h.2⟩, e⟩
  rw [mem_union, e₁, e₂, e₃, pieceAt_iff_of_pos (by omega), show (-2 : ℝ) + 2 = 0 by norm_num,
    show (-2 : ℝ) + 1 = -1 by norm_num]
  refine layers_iff (by norm_num) (by norm_num) (fun _ h => ?_) fun h _ => ?_
  · have h₁ : ¬-1 ≤ z.im := by linarith
    simp [exists_lt_add_iff, gain_of_le h, h₁]
  · simp [add_right_comm, or_comm]

/-- The legs of a vertex on top of vertical strands form a star between strands. -/
theorem isSideStar_vertex {h : ℝ} (hh : 2 ≤ h) (l n : ℕ) :
    IsSideStar h l (gain 0 n (-2)) ⟨l + (n - 1) / 2, -1⟩ (fun j : Fin n => ⟨l + (j : ℕ), 0⟩)
      fun j => vertexLeg l n j := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h₀ : (-2 : ℝ) + 1 = -1 := by norm_num
  have h₁ (i : ℝ) : arm 0 n (-2) i (-1) = (n - 1) / 2 := by
    rw [← h₀, arm_self, Nat.cast_zero, zero_add]
  have h₂ (i : ℝ) : arm 0 n (-2) i 0 = i := arm_of_ge (by norm_num)
  refine ⟨continuous_gain 0 n (-2), fun y _ => gain_nonneg 0 n (-2) y, ⟨?_, ?_⟩, fun j => ?_,
    fun j => .inl rfl, fun j z hz => ?_, fun i j hij => ?_⟩
  · constructor <;> simp only <;> linarith
  · have h₃ := gain_self 0 n (-2)
    rw [h₀] at h₃
    rw [h₃]
    constructor <;> push_cast <;> linarith
  · have := isArc_graph (f := fun y => l + arm 0 n (-2) (j : ℕ) y) (u := -1) (v := 0)
      (continuous_const.add (continuous_arm _ _ _ _)).continuousOn (by norm_num)
    rwa [h₁, h₂] at this
  · obtain ⟨⟨h₃, h₄⟩, e⟩ := hz
    have := arm_bounds_up (m := 0) j.2 (h₀.trans_le h₃)
    have h₅ := gap_mem (-2) z.im
    rw [e]
    exact ⟨⟨by linarith, by linarith [h₅.1]⟩, h₄.eq_or_lt.imp
      (fun h => Complex.ext (by simp only [e, h, h₂]) h) fun h => ⟨by linarith, h⟩⟩
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨-, e⟩, -, e'⟩
      have h₃ := (eq_of_arm_eq (Nat.cast_injective.ne (Fin.val_injective.ne hij))
        (add_left_cancel (e.symm.trans e'))).trans h₀
      exact Complex.ext (by simp only [e, h₃, h₁]) h₃
    · rintro z rfl
      exact ⟨⟨⟨le_rfl, by norm_num⟩, by simp only [h₁]⟩, ⟨le_rfl, by norm_num⟩, by simp only [h₁]⟩

/-- The number of strands taken up by a vertex with `n + 1` legs whose first leg is bent over. -/
noncomputable def bend (n : ℕ) (y : ℝ) : ℝ :=
  gain 0 2 (-6) y + gain 0 (n + 1) (-4) y + gain 2 0 (-2) y - 2

/-- The leg number `i` of the vertex, which is not bent over. -/
noncomputable def straightLeg (l n : ℕ) (i y : ℝ) : ℝ :=
  l + arm 0 (n + 1) (-4) i y + gain 2 0 (-2) y - 1

/-- The part of the first leg that goes up from the vertex to the cap. -/
noncomputable def firstPart (l n : ℕ) (y : ℝ) : ℝ :=
  l + arm 0 (n + 1) (-4) 0 y + (1 + gap (-2) y) / 2

/-- The part of the first leg that goes down from the cap to the cup. -/
noncomputable def secondPart (l : ℕ) (y : ℝ) : ℝ := l + 1 - (gap (-2) y + gap (-6) y) / 2

/-- The part of the first leg that goes up from the cup to the last place. -/
noncomputable def thirdPart (l n : ℕ) (y : ℝ) : ℝ :=
  l + (1 + gap (-6) y) / 2 + gain 0 (n + 1) (-4) y + gain 2 0 (-2) y - 2

/-- The first leg, which is bent over to the last place. -/
def bentLeg (l n : ℕ) : Set ℂ :=
  graph (firstPart l n) (-3) (-1) ∪ (graph (secondPart l) (-5) (-1) ∪ graph (thirdPart l n) (-5) 0)

/-- The parts of the first leg are continuous in the height. -/
theorem continuous_parts (l n : ℕ) :
    Continuous (firstPart l n) ∧ Continuous (secondPart l) ∧ Continuous (thirdPart l n) := by
  have h₁ := continuous_arm 0 (n + 1) (-4) 0
  have h₂ := continuous_gap (-2)
  have h₃ := continuous_gap (-6)
  have h₄ := continuous_gain 0 (n + 1) (-4)
  have h₅ := continuous_gain 2 0 (-2)
  unfold firstPart secondPart thirdPart
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop

variable {y : ℝ}

/-- The parts in the lowest layer. -/
theorem parts_of_le (l n : ℕ) (h : y ≤ -4) : bend n y = gain 0 2 (-6) y ∧
    secondPart l y = l + (1 - gap (-6) y) / 2 ∧ thirdPart l n y = l + (1 + gap (-6) y) / 2 := by
  have k₁ := gap_of_le (by linarith : y ≤ -2)
  have k₂ : gain 2 0 (-2) y = 2 := gain_of_le (by linarith)
  have k₃ : gain 0 (n + 1) (-4) y = 0 := (gain_of_le h).trans Nat.cast_zero
  refine ⟨?_, ?_, ?_⟩ <;> simp only [bend, secondPart, thirdPart, k₁, k₂, k₃] <;> ring

/-- The parts in the middle layer. -/
theorem parts_of_mem (l n : ℕ) (h : -4 ≤ y) (h' : y ≤ -2) :
    bend n y = 2 + gain 0 (n + 1) (-4) y ∧ firstPart l n y = l + 1 + arm 0 (n + 1) (-4) 0 y ∧
      secondPart l y = l ∧ thirdPart l n y = l + 1 + gain 0 (n + 1) (-4) y ∧
        ∀ i, straightLeg l n i y = l + 1 + arm 0 (n + 1) (-4) i y := by
  have k₁ := gap_of_le h'
  have k₂ : gap (-6) y = 1 := gap_of_ge (by linarith)
  have k₃ : gain 2 0 (-2) y = 2 := gain_of_le h'
  have k₄ : gain 0 2 (-6) y = 2 := gain_of_ge (by linarith)
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩ <;>
    simp only [bend, firstPart, secondPart, thirdPart, straightLeg, k₁, k₂, k₃, k₄] <;> ring

/-- The parts in the highest layer. -/
theorem parts_of_ge (l n : ℕ) (h : -2 ≤ y) : bend n y = gain 2 0 (-2) y + (n + 1) ∧
    firstPart l n y = l + (1 + gap (-2) y) / 2 ∧ secondPart l y = l + (1 - gap (-2) y) / 2 ∧
      thirdPart l n y = l + gain 2 0 (-2) y + n ∧
        ∀ i, straightLeg l n (i + 1) y = l + gain 2 0 (-2) y + i := by
  have k₁ : gap (-6) y = 1 := gap_of_ge (by linarith)
  have k₂ : gain 0 2 (-6) y = 2 := gain_of_ge (by linarith)
  have k₃ : gain 0 (n + 1) (-4) y = n + 1 := (gain_of_ge (by linarith)).trans (by push_cast; ring)
  have k₄ (i : ℝ) : arm 0 (n + 1) (-4) i y = i := arm_of_ge (by linarith)
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩ <;>
    simp only [bend, firstPart, secondPart, thirdPart, straightLeg, k₁, k₂, k₃, k₄] <;> ring

/-- The number of strands taken up by the legs of a cap. -/
theorem gain_cap (h : y ≤ -1) : gain 2 0 (-2) y = 1 + gap (-2) y := by
  rw [gain, ramp_eq_of_le (by linarith)]
  push_cast
  ring

/-- The number of strands taken up by the legs of a cup. -/
theorem gain_cup (h : -5 ≤ y) : gain 0 2 (-6) y = 1 + gap (-6) y := by
  rw [gain, ramp_eq_of_ge (by linarith)]
  push_cast
  ring

/-- The bent leg is an arc. -/
theorem isArc_bentLeg (l n : ℕ) : IsArc (bentLeg l n) ⟨l + 1 + n / 2, -3⟩ ⟨l + n, 0⟩ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have harm {y : ℝ} (h : -3 ≤ y) : 0 ≤ arm 0 (n + 1) (-4) 0 y ∧
      arm 0 (n + 1) (-4) 0 y + (1 + gap (-4) y) / 2 ≤ gain 0 (n + 1) (-4) y := by
    simpa using arm_bounds_up (m := 0) n.succ_pos (by linarith : -4 + 1 ≤ y)
  obtain ⟨c₁, c₂, c₃⟩ := continuous_parts l n
  have h := isArc_three c₁ c₂ c₃ (p := -3) (u := -5) (v := -1) (q := 0) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (fun y h₁ _ h₂ => ne_of_gt ?_)
    (fun y h₁ h₂ _ => ne_of_lt ?_) fun y h₁ _ h₂ _ => ne_of_lt ?_
  · have h₁ : arm 0 (n + 1) (-4) 0 (-3) = n / 2 := by
      rw [show (-3 : ℝ) = -4 + 1 by norm_num, arm_self]
      push_cast
      ring
    have h₂ : gain 2 0 (-2) 0 = 0 := (gain_of_ge (by norm_num)).trans Nat.cast_zero
    rwa [(parts_of_mem l n (by norm_num) (by norm_num)).2.1,
      (parts_of_ge l n (by norm_num)).2.2.2.1, h₁, h₂, add_zero] at h
  · obtain ⟨-, e₁, e₂, -⟩ := parts_of_ge l n (by norm_num : (-2 : ℝ) ≤ -1)
    rw [e₁, e₂, show gap (-2) (-1) = 0 by norm_num [gap]]
    ring
  · obtain ⟨-, e₁, e₂⟩ := parts_of_le l n (by norm_num : (-5 : ℝ) ≤ -4)
    rw [e₁, e₂, show gap (-6) (-5) = 0 by norm_num [gap]]
    ring
  · rcases le_total y (-2) with h | h
    · obtain ⟨-, e₁, e₂, -⟩ := parts_of_mem l n (by linarith) h
      rw [e₁, e₂]
      linarith [(harm h₁).1]
    · obtain ⟨-, e₁, e₂, -⟩ := parts_of_ge l n h
      rw [e₁, e₂]
      linarith [gap_pos (by linarith : y ≠ -2 + 1)]
  · rcases le_total y (-4) with h | h
    · obtain ⟨-, e₁, e₂⟩ := parts_of_le l n h
      rw [e₁, e₂]
      linarith [gap_pos (by linarith : y ≠ -6 + 1)]
    rcases le_total y (-2) with h' | h'
    · obtain ⟨-, -, e₁, e₂, -⟩ := parts_of_mem l n h h'
      rw [e₁, e₂]
      linarith [gain_nonneg 0 (n + 1) (-4) y]
    · obtain ⟨-, -, e₁, e₂, -⟩ := parts_of_ge l n h'
      rw [e₁, e₂, gain_cap h₂]
      linarith [(gap_mem (-2) y).1]
  · rcases le_total y (-2) with h | h
    · obtain ⟨-, e₁, -, e₂, -⟩ := parts_of_mem l n (by linarith) h
      rw [e₁, e₂]
      linarith [(harm h₁).2, (gap_mem (-4) y).1]
    · obtain ⟨-, e₁, -, e₂, -⟩ := parts_of_ge l n h
      rw [e₁, e₂, gain_cap h₂]
      linarith [(gap_mem (-2) y).1]

/-- The legs of a vertex with `n + 1` legs whose first leg is bent over, in the order of their upper
ends. -/
def turnedLeg (l n j : ℕ) : Set ℂ :=
  if j < n then graph (straightLeg l n (j + 1)) (-3) 0 else bentLeg l n

/-- The three layers of a vertex whose first leg is bent over. -/
theorem turned_eq (l r n : ℕ) :
    (fun z => z - 2 * I) '' ((fun z => z - 2 * I) '' slab l 0 2 r ∪
        slab (l + 1) 0 (n + 1) (1 + r)) ∪ slab l 2 0 (n + 1 + r) =
      sideStrands 6 l r (bend n) ∪ ⋃ j : Fin (n + 1), turnedLeg l n j := by
  ext z
  have e₁ : z + 2 * I + 2 * I ∈ slab l 0 2 r ↔ _ :=
    mem_slab_iff (s := -6) (z := z) (by simp) (by simp; ring)
  have e₂ : z + 2 * I ∈ slab (l + 1) 0 (n + 1) (1 + r) ↔ _ :=
    mem_slab_iff (s := -4) (z := z) (by simp) (by simp; ring)
  have e₃ : z ∈ slab l 2 0 (n + 1 + r) ↔ _ := mem_slab_iff (s := -2) (z := z) rfl (by simp)
  have e₄ : z ∈ sideStrands 6 l r (bend n) ∪ ⋃ j : Fin (n + 1), turnedLeg l n j ↔
      z.im ∈ Icc (-6) 0 ∧ ((∃ k < l, z.re = (k : ℕ)) ∨
        (∃ k < r, z.re = l + (k : ℕ) + bend n z.im) ∨
          (-3 ≤ z.im ∧ z.im ≤ -1 ∧ z.re = firstPart l n z.im) ∨
            (-5 ≤ z.im ∧ (z.im ≤ -1 ∧ z.re = secondPart l z.im ∨ z.re = thirdPart l n z.im)) ∨
              ∃ j < n, -3 ≤ z.im ∧ z.re = straightLeg l n ((j : ℕ) + 1) z.im) := by
    have hlegs : z ∈ ⋃ j : Fin (n + 1), turnedLeg l n j ↔
        z ∈ bentLeg l n ∨ ∃ j < n, z ∈ graph (straightLeg l n ((j : ℕ) + 1)) (-3) 0 := by
      simp only [mem_iUnion, Fin.exists_iff, exists_prop, Nat.exists_lt_succ_right, turnedLeg,
        lt_irrefl, if_false, or_comm (a := z ∈ bentLeg l n)]
      exact or_congr_left (exists_congr fun j => and_congr_right fun hj => by rw [if_pos hj])
    rw [mem_union, hlegs]
    constructor
    · rintro (⟨h, h' | h'⟩ | (⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩) | ⟨j, hj, ⟨h, h'⟩, e⟩)
      · exact ⟨h, .inl h'⟩
      · exact ⟨h, .inr (.inl h')⟩
      · exact ⟨⟨by linarith, by linarith⟩, .inr (.inr (.inl ⟨h, h', e⟩))⟩
      · exact ⟨⟨by linarith, by linarith⟩, .inr (.inr (.inr (.inl ⟨h, .inl ⟨h', e⟩⟩)))⟩
      · exact ⟨⟨by linarith, h'⟩, .inr (.inr (.inr (.inl ⟨h, .inr e⟩)))⟩
      · exact ⟨⟨by linarith, h'⟩, .inr (.inr (.inr (.inr ⟨j, hj, h, e⟩)))⟩
    · rintro ⟨h, h' | h' | ⟨h₁, h₂, e⟩ | ⟨h₁, ⟨h₂, e⟩ | e⟩ | ⟨j, hj, h₁, e⟩⟩
      · exact .inl ⟨h, .inl h'⟩
      · exact .inl ⟨h, .inr h'⟩
      · exact .inr (.inl (.inl ⟨⟨h₁, h₂⟩, e⟩))
      · exact .inr (.inl (.inr (.inl ⟨⟨h₁, h₂⟩, e⟩)))
      · exact .inr (.inl (.inr (.inr ⟨⟨h₁, h.2⟩, e⟩)))
      · exact .inr (.inr ⟨j, hj, ⟨h₁, h.2⟩, e⟩)
  rw [mem_union, mem_shift_iff, mem_union, mem_shift_iff, e₁, e₂, e₃, e₄]
  norm_num only
  refine (or_congr_left (layers_iff (by norm_num) (by norm_num) (fun _ h => ?_)
    fun h h' => ?_)).trans (layers_iff (by norm_num) (by norm_num) (fun _ _ => Iff.rfl)
    fun h _ => ?_)
  · have h₁ : ¬-3 ≤ z.im := by linarith
    have h₂ : z.im ≤ -1 := by linarith
    obtain ⟨e₁, e₂, e₃⟩ := parts_of_le l n h
    simp only [pieceAt_cup, h₁, h₂, e₁, e₂, e₃, false_and, and_false, exists_false, or_false,
      false_or, true_and, show (-6 : ℝ) + 1 = -5 by norm_num, add_right_comm _ (gain _ _ _ _)]
    exact or_congr_right or_comm
  · have h₁ : -5 ≤ z.im := by linarith
    have h₂ : z.im ≤ -1 := by linarith
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := parts_of_mem l n h h'
    have e₆ (k : ℕ) : l + k + bend n z.im = l + 1 + gain 0 (n + 1) (-4) z.im + (1 + k) := by
      rw [e₁]
      ring
    rw [pieceAt_iff_of_pos (by omega), Nat.exists_lt_succ_left (n := n)]
    simp only [h₁, h₂, e₂, e₃, e₄, e₅, e₆, exists_lt_add_iff, Nat.lt_one_iff, exists_eq_left,
      Nat.not_lt_zero, false_and, exists_false, false_or, true_and, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, add_zero, show (-4 : ℝ) + 1 = -3 by norm_num]
    constructor
    · rintro ((h | h) | (h | h) | h | h) <;> simp only [h, true_or, or_true, true_and]
    · rintro (h | h | h | (h | h) | h) <;> simp only [h, true_or, or_true, true_and]
  · have h₁ : -3 ≤ z.im := by linarith
    have h₂ : -5 ≤ z.im := by linarith
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := parts_of_ge l n h
    have e₆ (k : ℕ) : l + k + bend n z.im = l + gain 2 0 (-2) z.im + (n + 1 + k) := by
      rw [e₁]
      ring
    simp only [pieceAt_cap, h₁, h₂, e₂, e₃, e₄, e₅, e₆, exists_lt_add_iff, Nat.lt_one_iff,
      exists_eq_left, true_and, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      show (-2 : ℝ) + 1 = -1 by norm_num]
    constructor
    · rintro (h | ⟨h, h' | h'⟩ | (h | h) | h) <;> simp only [*, true_or, or_true, true_and]
    · rintro (h | h | h | (h | h) | h) <;> simp only [h, true_or, or_true, true_and]

/-- The upper legs of the vertex keep a distance from the strand on its right. -/
theorem arm_bounds_vertex {n i : ℕ} (hi : i < n + 1) (h : -3 ≤ y) :
    0 ≤ arm 0 (n + 1) (-4) i y ∧ arm 0 (n + 1) (-4) i y < gain 0 (n + 1) (-4) y := by
  obtain ⟨h₁, h₂⟩ := arm_bounds_up (m := 0) hi (by linarith : -4 + 1 ≤ y)
  exact ⟨h₁, by linarith [(gap_mem (-4) y).1]⟩

/-- The bent leg runs between the strands beside the vertex. -/
theorem bentLeg_bounds {l n : ℕ} {z : ℂ} (hz : z ∈ bentLeg l n) :
    z.im ∈ Icc (-5) 0 ∧ z.re ∈ Ico (l : ℝ) (l + bend n z.im) ∧ (z.im = 0 → z.re = l + n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨g₁, g₂⟩ := gap_mem (-2) z.im
  obtain ⟨g₃, g₄⟩ := gap_mem (-6) z.im
  have g₅ := gain_nonneg 0 (n + 1) (-4) z.im
  have g₆ := gain_nonneg 2 0 (-2) z.im
  have harm (h : -3 ≤ z.im) := arm_bounds_vertex n.succ_pos h
  rw [Nat.cast_zero] at harm
  rcases le_total z.im (-4) with h | h
  · obtain ⟨e₁, e₂, e₃⟩ := parts_of_le l n h
    rcases hz with ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩
    · linarith
    all_goals
      rw [e, e₁, gain_cup h₁]
      first | rw [e₂] | rw [e₃]
      exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  rcases le_total z.im (-2) with h' | h'
  · obtain ⟨e₁, e₂, e₃, e₄, -⟩ := parts_of_mem l n h h'
    rcases hz with ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩
    all_goals
      rw [e, e₁]
      first | rw [e₂] | rw [e₃] | rw [e₄]
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [(harm h₁).1], by linarith [(harm h₁).2]⟩,
        fun h => by linarith⟩
    all_goals
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by linarith⟩
  · obtain ⟨e₁, e₂, e₃, e₄, -⟩ := parts_of_ge l n h'
    rcases hz with ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩
    all_goals
      rw [e, e₁]
      first | rw [e₂] | rw [e₃] | rw [e₄]
    · rw [gain_cap h₂]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => by linarith⟩
    · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
      rw [h, gain_of_ge (by norm_num), Nat.cast_zero, add_zero]

/-- The other legs run between the strands beside the vertex. -/
theorem straightLeg_bounds {n i : ℕ} (l : ℕ) (hi : i < n) (h : -3 ≤ y) :
    straightLeg l n (i + 1) y ∈ Ico (l : ℝ) (l + bend n y) := by
  rcases le_total y (-2) with h' | h'
  · obtain ⟨h₁, h₂⟩ := arm_bounds_vertex (Nat.succ_lt_succ hi) h
    obtain ⟨e₁, -, -, -, e₂⟩ := parts_of_mem l n (by linarith) h'
    push_cast at h₁ h₂
    rw [e₁, e₂]
    constructor <;> linarith
  · have h₁ := gain_nonneg 2 0 (-2) y
    have h₂ : (i : ℝ) < n := Nat.cast_lt.2 hi
    obtain ⟨e₁, -, -, -, e₂⟩ := parts_of_ge l n h'
    rw [e₁, e₂]
    constructor <;> linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The bent leg meets the other legs at the height of the vertex only. -/
theorem im_eq_of_mem_bentLeg {l n i : ℕ} (hi : i < n) {z : ℂ}
    (hz : z ∈ graph (straightLeg l n (i + 1)) (-3) 0) (hz' : z ∈ bentLeg l n) : z.im = -3 := by
  obtain ⟨⟨h₁, h₂⟩, e⟩ := hz
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_total z.im (-2) with h | h
  · obtain ⟨h₃, h₄⟩ := arm_bounds_vertex (Nat.succ_lt_succ hi) h₁
    obtain ⟨-, e₁, e₂, e₃, e₄⟩ := parts_of_mem l n (by linarith) h
    push_cast at h₃ h₄
    rw [e₄] at e
    rcases hz' with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
    · rw [e, e₁] at e'
      exact (eq_of_arm_eq (by linarith) (add_left_cancel e')).trans (by norm_num)
    all_goals linarith
  · have h₃ := (gap_mem (-2) z.im).1
    have h₄ : (i : ℝ) < n := Nat.cast_lt.2 hi
    obtain ⟨-, e₁, e₂, e₃, e₄⟩ := parts_of_ge l n h
    rw [e₄] at e
    rcases hz' with ⟨h₅, e'⟩ | ⟨h₅, e'⟩ | ⟨-, e'⟩
    · linarith [gain_cap h₅.2]
    · linarith [gain_cap h₅.2]
    · linarith

/-- The legs of a vertex whose first leg is bent over form a star between strands. -/
theorem isSideStar_turned (l n : ℕ) :
    IsSideStar 6 l (bend n) ⟨l + 1 + n / 2, -3⟩ (fun j : Fin (n + 1) => ⟨l + (j : ℕ), 0⟩)
      fun j => turnedLeg l n j := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast (j : Fin (n + 1)) (hj : ¬(j : ℕ) < n) : (j : ℕ) = n := by omega
  have hc (i : ℝ) : straightLeg l n i (-3) = l + 1 + n / 2 := by
    rw [(parts_of_mem l n (by norm_num) (by norm_num)).2.2.2.2, show (-3 : ℝ) = -4 + 1 by norm_num,
      arm_self]
    push_cast
    ring
  have hq (i : ℝ) : straightLeg l n (i + 1) 0 = l + i := by
    rw [(parts_of_ge l n (by norm_num)).2.2.2.2, gain_of_ge (by norm_num), Nat.cast_zero, add_zero]
  have harc (j : Fin (n + 1)) : IsArc (turnedLeg l n j) ⟨l + 1 + n / 2, -3⟩ ⟨l + (j : ℕ), 0⟩ := by
    rw [turnedLeg]
    split_ifs with hj
    · have c₁ := continuous_arm 0 (n + 1) (-4) ((j : ℕ) + 1)
      have c₂ := continuous_gain 2 0 (-2)
      have := isArc_graph (f := straightLeg l n ((j : ℕ) + 1)) (u := -3) (v := 0)
        (by unfold straightLeg; fun_prop) (by norm_num)
      rwa [hc, hq] at this
    · rw [hlast j hj]
      exact isArc_bentLeg l n
  refine ⟨?_, fun y hy => ?_, ⟨by norm_num, ?_⟩, harc, fun j => .inl rfl, fun j z hz => ?_,
    fun i j hij => ?_⟩
  · have c₁ := continuous_gain 0 2 (-6)
    have c₂ := continuous_gain 0 (n + 1) (-4)
    have c₃ := continuous_gain 2 0 (-2)
    unfold bend
    fun_prop
  · rcases le_total y (-4) with h | h
    · rw [(parts_of_le l n h).1]
      exact gain_nonneg _ _ _ _
    rcases le_total y (-2) with h' | h'
    · rw [(parts_of_mem l n h h').1]
      linarith [gain_nonneg 0 (n + 1) (-4) y]
    · rw [(parts_of_ge l n h').1]
      linarith [gain_nonneg 2 0 (-2) y]
  · have := bentLeg_bounds (isArc_bentLeg l n).left_mem
    exact ⟨by linarith [this.2.1.1], this.2.1.2⟩
  · rw [turnedLeg] at hz
    split_ifs at hz with hj
    · obtain ⟨⟨h₁, h₂⟩, e⟩ := hz
      have h₃ := straightLeg_bounds l hj h₁
      rw [← e] at h₃
      refine ⟨⟨by linarith [h₃.1], h₃.2⟩, h₂.eq_or_lt.imp (fun h => Complex.ext ?_ h) fun h => ?_⟩
      · rw [e, h, hq]
      · exact ⟨by linarith, h⟩
    · obtain ⟨h₁, h₂, h₃⟩ := bentLeg_bounds hz
      refine ⟨⟨by linarith [h₂.1], h₂.2⟩, h₁.2.eq_or_lt.imp (fun h => Complex.ext ?_ h) fun h => ?_⟩
      · rw [h₃ h, hlast j hj]
      · exact ⟨by linarith [h₁.1], h⟩
  · wlog h : i < j generalizing i j
    · rw [inter_comm, this j i hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)]
    refine Subset.antisymm (fun z ⟨hi, hj⟩ => ?_)
      (singleton_subset_iff.2 ⟨(harc i).left_mem, (harc j).left_mem⟩)
    have hi' : (i : ℕ) < n := by omega
    rw [turnedLeg, if_pos hi'] at hi
    have him : z.im = -3 := by
      rw [turnedLeg] at hj
      split_ifs at hj with hj'
      · have := hi.2.symm.trans hj.2
        unfold straightLeg at this
        refine (eq_of_arm_eq (m := 0) (n := n + 1) (s := -4) (i := (i : ℕ) + 1) (j := (j : ℕ) + 1)
          ?_ (by linarith)).trans (by norm_num)
        exact fun e => h.ne (Fin.ext (Nat.cast_injective (add_right_cancel e)))
      · exact im_eq_of_mem_bentLeg hi' hi hj
    exact Complex.ext (by rw [hi.2, him, hc]) him

open PlanarWebSignature (legDirection)

/-- Near the vertex only the first part of the bent leg is seen. -/
theorem eventually_mem_turnedLeg_iff (l n : ℕ) (j : Fin (n + 1)) :
    ∀ᶠ w in 𝓝 (⟨l + 1 + n / 2, -3⟩ : ℂ), w ∈ turnedLeg l n j ↔
      w ∈ segment ℝ (⟨l + 1 + n / 2, -3⟩ : ℂ)
        (⟨l + 1 + n / 2, -3⟩ + legDirection (n + 1) ((j + 1) % (n + 1))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key {f : ℝ → ℝ} {v : ℝ} {i : ℕ} (hv : -3 < v)
      (hf : ∀ y, -4 ≤ y → y ≤ -2 → f y = l + 1 + arm 0 (n + 1) (-4) i y) :=
    eventually_mem_graph_iff (p := ⟨l + 1 + n / 2, -3⟩) hv
      (by push_cast; ring : (l : ℝ) + 1 + n / 2 = l + 1 + ((n + 1 : ℕ) - 1) / 2) (by norm_num)
      fun y h₁ h₂ => hf y (by linarith) (by linarith)
  rw [turnedLeg]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    refine key (by norm_num) fun y h₁ h₂ => ?_
    rw [(parts_of_mem l n h₁ h₂).2.2.2.2, Nat.cast_succ]
  · have hp : (⟨l + 1 + n / 2, -3⟩ : ℂ) ∉
        graph (secondPart l) (-5) (-1) ∪ graph (thirdPart l n) (-5) 0 := by
      obtain ⟨-, -, e₁, e₂, -⟩ := parts_of_mem l n (by norm_num : (-4 : ℝ) ≤ -3) (by norm_num)
      have h₁ := gain_self 0 (n + 1) (-4)
      rw [show (-4 : ℝ) + 1 = -3 by norm_num] at h₁
      push_cast at h₁
      rintro (⟨-, e⟩ | ⟨-, e⟩) <;> dsimp only at e <;> linarith
    have hc := (isClosed_graph (u := -5) (v := -1) (continuous_parts l n).2.1).union
      (isClosed_graph (u := -5) (v := 0) (continuous_parts l n).2.2)
    rw [show ((j : ℕ) + 1) % (n + 1) = 0 by rw [show (j : ℕ) = n by omega, Nat.mod_self]]
    filter_upwards [hc.isOpen_compl.mem_nhds hp, key (f := firstPart l n) (v := -1) (i := 0)
      (by norm_num) fun y h₁ h₂ => by rw [(parts_of_mem l n h₁ h₂).2.1, Nat.cast_zero]] with w h₁ h₂
    rw [bentLeg, mem_union, or_iff_left h₁]
    exact h₂

/-- A vertex whose first leg is bent over to the last place is carried onto a vertex on top of
vertical strands. The first leg becomes the last, and each other leg takes the place before it. -/
theorem exists_homeomorph_turn (l r n : ℕ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-6 : ℝ) 0 → g z = z) ∧
      g '' ((fun z => z - 2 * I) '' ((fun z => z - 2 * I) '' slab l 0 2 r ∪
          slab (l + 1) 0 (n + 1) (1 + r)) ∪ slab l 2 0 (n + 1 + r)) =
        (fun z => z - 2 * I) '' vertical 4 (l + r) ∪ slab l 0 (n + 1) r ∧
      CarriesLegs g (n + 1) 1 ⟨l + 1 + n / 2, -3⟩ ⟨l + n / 2, -1⟩ := by
  have H := isSideStar_vertex (h := 6) (by norm_num) l (n + 1)
  rw [Nat.cast_succ, add_sub_cancel_right] at H
  have h (y : ℝ) (hy : y = 0 ∨ y = -6) : bend n y = gain 0 (n + 1) (-2) y := by
    rcases hy with rfl | rfl
    · rw [(parts_of_ge l n (by norm_num)).1, gain_of_ge (by norm_num), gain_of_ge (by norm_num)]
      push_cast
      ring
    · rw [(parts_of_le l n (by norm_num)).1, gain_of_le le_rfl, gain_of_le (by norm_num)]
  obtain ⟨g, h₁, h₂, h₃, h₄⟩ :=
    (isSideStar_turned l n).exists_homeomorph H (h _ (.inl rfl)) (h _ (.inr rfl)) r
  rw [turned_eq, vertex_eq _ _ n.succ_pos]
  refine ⟨g, h₁, h₂, carriesLegs_of_image h₃ (eventually_mem_turnedLeg_iff l n) (fun j => ?_) h₄⟩
  refine eventually_mem_graph_iff (o := l) (s := -2) (p := ⟨l + n / 2, -1⟩) (by norm_num) ?_
    (by norm_num) fun y _ _ => rfl
  rw [Nat.cast_succ, add_sub_cancel_right]

end Skein.WebDrawing
