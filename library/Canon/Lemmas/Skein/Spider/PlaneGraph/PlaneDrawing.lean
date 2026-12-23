/-
Drawn webs with ends that go on for ever.
-/
import Canon.Lemmas.Skein.Spider.Drawing.ColourStrands
import Canon.Lemmas.Skein.Spider.Drawing.Columns

/-!
# Drawn webs in the whole plane

A web in a strip is drawn layer by layer. Its ends are straight; here they go on for ever below and
above.

## Main definitions

* `Skein.PlanarWebSignature.planeDrawing`: the drawing with these ends.

## Main results

* `Skein.PlanarWebSignature.mem_planeDrawing_concat`: a further layer.
* `Skein.PlanarWebSignature.mem_planeDrawing_of_ge`,
  `Skein.PlanarWebSignature.mem_planeDrawing_of_le`,
  `Skein.PlanarWebSignature.mem_planeDrawing_iff`: the ends and the layers.
-/

open Set Skein.WebDrawing

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {s t : List S.Colour} {d : List S.Layer} {x : S.Layer} {z : ℂ}

/-- The drawing of the layers `d` from the word `s` to the word `t`, with straight ends that go on
for ever. -/
def planeDrawing (s t : List S.Colour) (d : List S.Layer) : Set ℂ :=
  {z | z ∈ drawing d ∨ 0 ≤ z.im ∧ (∃ k < t.length, z.re = k) ∨
    z.im ≤ -(2 * d.length) ∧ ∃ k < s.length, z.re = k}

/-- The upper ends of a slab. -/
theorem mem_slab_of_eq_zero {a m n r : ℕ} (h : z.im = 0) :
    z ∈ slab a m n r ↔ ∃ k < a + n + r, z.re = k := by
  have e₁ (i : ℕ) : (a + m + i + (n - m) * ((0 + 2) / 2) : ℝ) = a + n + i := by ring
  have e₂ (i : ℕ) : (a + (m + n - 1) / 2 + (i - (m + n - 1) / 2) * (0 + 1) : ℝ) = a + i := by ring
  simp only [slab, mem_ofPred_eq, h, exists_lt_add_iff, e₁, e₂]
  norm_num
  rw [or_assoc, or_comm (a := ∃ i < r, _)]

/-- The upper ends of a drawn layer. -/
theorem mem_drawLayer_of_eq_zero (h : z.im = 0) : z ∈ drawLayer x ↔
    ∃ k < (x.1 ++ x.2.1.cod ++ x.2.2).length, z.re = k := by
  rw [drawLayer_eq, mem_slab_of_eq_zero h, List.length_append, List.length_append]

/-- The lower ends of a drawn layer. -/
theorem mem_drawLayer_of_eq_neg (h : z.im = -2) : z ∈ drawLayer x ↔
    ∃ k < (x.1 ++ x.2.1.dom ++ x.2.2).length, z.re = k := by
  rw [drawLayer_eq, mem_slab_comm (w := z) (z := ⟨z.re, 0⟩) rfl (by simp [h]),
    mem_slab_of_eq_zero rfl, List.length_append, List.length_append]

/-- The upper ends of a drawing. -/
theorem exists_of_mem_drawing (hd : S.IsWeb s t d) (hz : z ∈ drawing d) (h : z.im = 0) :
    ∃ k < t.length, z.re = k := by
  induction d using List.reverseRecOn with
  | nil => simp at hz
  | append_singleton d y _ =>
    obtain ⟨-, rfl⟩ := isWeb_concat hd
    rw [drawing_concat] at hz
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · have := im_nonpos_of_mem_drawing hw
      simp at h
      linarith
    · exact (mem_drawLayer_of_eq_zero h).1 hz

/-- A drawing with a further layer. -/
theorem mem_drawing_concat : z ∈ drawing (d ++ [x]) ↔
    (⟨z.re, z.im + 2⟩ : ℂ) ∈ drawing d ∨ z ∈ drawLayer x := by
  rw [drawing_concat, mem_union, mem_shift_iff, show z + 2 * Complex.I = ⟨z.re, z.im + 2⟩ from
    Complex.ext (by simp) (by simp)]

variable (hd : S.IsWeb s (x.1 ++ x.2.1.dom ++ x.2.2) d)

/-- The layers below. -/
theorem mem_planeDrawing_concat_of_le (hz : z.im ≤ -2) :
    z ∈ planeDrawing s (x.1 ++ x.2.1.cod ++ x.2.2) (d ++ [x]) ↔
      (⟨z.re, z.im + 2⟩ : ℂ) ∈ planeDrawing s (x.1 ++ x.2.1.dom ++ x.2.2) d := by
  have h₁ : z ∈ drawLayer x ↔ 0 ≤ z.im + 2 ∧
      ∃ k < (x.1 ++ x.2.1.dom ++ x.2.2).length, z.re = k := by
    constructor
    · intro h
      have h' : z.im = -2 := le_antisymm hz (im_mem_of_mem_drawLayer h).1
      exact ⟨by linarith, (mem_drawLayer_of_eq_neg h').1 h⟩
    · rintro ⟨h, h'⟩
      exact (mem_drawLayer_of_eq_neg (by linarith)).2 h'
  simp only [planeDrawing, mem_ofPred_eq, mem_drawing_concat, h₁, or_assoc]
  refine or_congr_right (or_congr_right ?_)
  rw [or_iff_right fun h => by linarith [h.1]]
  refine and_congr_left fun _ => ?_
  rw [List.length_append, List.length_singleton]
  push_cast
  constructor <;> intro <;> linarith

include hd in
/-- The new layer. -/
theorem mem_planeDrawing_concat (hz : z.im ∈ Icc (-2 : ℝ) 0) :
    z ∈ planeDrawing s (x.1 ++ x.2.1.cod ++ x.2.2) (d ++ [x]) ↔ z ∈ drawLayer x := by
  simp only [planeDrawing, mem_ofPred_eq, mem_drawing_concat]
  refine ⟨?_, fun h => .inl (.inr h)⟩
  rintro ((h | h) | ⟨h, h'⟩ | ⟨h, h'⟩)
  · have h₁ : z.im + 2 = 0 := le_antisymm (im_nonpos_of_mem_drawing h) (by linarith [hz.1])
    exact (mem_drawLayer_of_eq_neg (by linarith)).2
      (exists_of_mem_drawing (z := ⟨z.re, z.im + 2⟩) hd h h₁)
  · exact h
  · exact (mem_drawLayer_of_eq_zero (le_antisymm hz.2 h)).2 h'
  · have h₁ : (d.length : ℝ) ≤ 0 := by
      rw [List.length_append, List.length_singleton] at h
      push_cast at h
      linarith [hz.1]
    obtain rfl : d = [] := List.length_eq_zero_iff.1 (by exact_mod_cast le_antisymm h₁ (by simp))
    have h₂ : s = _ := hd
    rw [h₂] at h'
    simp at h
    exact (mem_drawLayer_of_eq_neg (le_antisymm (by linarith) hz.1)).2 h'

/-- The ends above a drawing. -/
theorem mem_planeDrawing_of_ge (hd : S.IsWeb s t d) (hz : 0 ≤ z.im) :
    z ∈ planeDrawing s t d ↔ ∃ k < t.length, z.re = k := by
  refine ⟨?_, fun h => .inr (.inl ⟨hz, h⟩)⟩
  rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
  · exact exists_of_mem_drawing hd h (le_antisymm (im_nonpos_of_mem_drawing h) hz)
  · exact h'
  · have h₁ : (d.length : ℝ) ≤ 0 := by linarith
    obtain rfl : d = [] := List.length_eq_zero_iff.1 (by exact_mod_cast le_antisymm h₁ (by simp))
    have h₂ : s = t := hd
    rwa [h₂] at h'

/-- The ends below a drawing. -/
theorem mem_planeDrawing_of_le (hd : S.IsWeb s t d) (hz : z.im ≤ -(2 * d.length)) :
    z ∈ planeDrawing s t d ↔ ∃ k < s.length, z.re = k := by
  induction d using List.reverseRecOn generalizing t z with
  | nil =>
    obtain rfl : s = t := hd
    refine ⟨?_, fun h => .inr (.inr ⟨hz, h⟩)⟩
    rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    exacts [h.elim, h, h]
  | append_singleton d x ih =>
    obtain ⟨hd', rfl⟩ := isWeb_concat hd
    have hl : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
    rw [List.length_append, List.length_singleton] at hz
    push_cast at hz
    rw [mem_planeDrawing_concat_of_le (by linarith), ih hd' (by simp only; linarith)]

/-- Between the ends one sees the drawing. -/
theorem mem_planeDrawing_iff (hd : S.IsWeb s t d) (hne : d ≠ [])
    (hz : z.im ∈ Icc (-(2 * d.length : ℝ)) 0) : z ∈ planeDrawing s t d ↔ z ∈ drawing d := by
  refine ⟨fun h => ?_, .inl⟩
  induction d using List.reverseRecOn generalizing t z with
  | nil => exact absurd rfl hne
  | append_singleton d x ih =>
    obtain ⟨hd', rfl⟩ := isWeb_concat hd
    rw [List.length_append, List.length_singleton] at hz
    push_cast at hz
    rw [mem_drawing_concat]
    rcases le_or_gt (-2) z.im with h₁ | h₁
    · exact .inr ((mem_planeDrawing_concat hd' ⟨h₁, hz.2⟩).1 h)
    · refine .inl (ih hd' ?_ ⟨by simp only; linarith [hz.1], by simp only; linarith⟩
        ((mem_planeDrawing_concat_of_le h₁.le).1 h))
      rintro rfl
      have := hz.1
      simp at this
      linarith

/-- A drawing begins at the first strand, or at a vertex without legs. -/
theorem re_of_mem_planeDrawing (h : z ∈ planeDrawing s t d) : -1 / 2 ≤ z.re := by
  have key {a m n r : ℕ} {z : ℂ} (hz : z ∈ slab a m n r) : -1 / 2 ≤ z.re := by
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    rw [mem_slab_iff (s := -2) (z := z) rfl (by simp)] at hz
    obtain ⟨h₁, ⟨i, -, hi⟩ | (⟨i, hi, h₂, h₃⟩ | ⟨i, hi, h₂, h₃⟩ | ⟨-, h₃⟩) | ⟨i, -, hi⟩⟩ := hz
    · rw [hi]
      linarith [i.cast_nonneg (α := ℝ)]
    · linarith [(arm_bounds_down (n := n) hi h₂).1]
    · linarith [(arm_bounds_up (m := m) hi h₂).1]
    · linarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
    · linarith [i.cast_nonneg (α := ℝ), gain_nonneg m n (-2) z.im]
  rcases h with h | ⟨-, k, -, hk⟩ | ⟨-, k, -, hk⟩
  · induction d using List.reverseRecOn generalizing z with
    | nil => exact h.elim
    | append_singleton d x ih =>
      rcases mem_drawing_concat.1 h with h | h
      · exact ih (z := ⟨z.re, z.im + 2⟩) h
      · exact key (drawLayer_eq x ▸ h)
  all_goals
    rw [hk]
    linarith [k.cast_nonneg (α := ℝ)]

end Skein.PlanarWebSignature
