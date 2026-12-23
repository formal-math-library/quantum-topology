/-
Drawings of webs put on top of each other and beside strands.
-/
import Canon.Lemmas.Skein.Spider.Drawing.CarriedLayers

/-!
# Drawings of webs on top of each other and beside strands

Layers that are put on top of others are drawn above them, and strands on the left of all layers are
upright lines. The labels that one sees are those of the parts.

## Main results

* `Skein.PlanarWebSignature.drawing_append`, `Skein.PlanarWebSignature.view_append_of_gt`: layers on
  top of others.
* `Skein.PlanarWebSignature.drawing_whiskLayers`, `Skein.PlanarWebSignature.view_whiskLayers`:
  layers beside strands.
-/

open Set Complex

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {d e : List S.Layer} {x : S.Layer} {l : List S.Colour} {z w : ℂ}

/-- **Layers put on top of others.** -/
theorem drawing_append (d e : List S.Layer) :
    drawing (d ++ e) = {z | z + 2 * e.length * I ∈ drawing d} ∪ drawing e := by
  induction e using List.reverseRecOn with
  | nil => simp
  | append_singleton e x ih =>
    ext z
    rw [← List.append_assoc, drawing_concat, drawing_concat, ih, mem_union, mem_union, mem_union,
      mem_shift_iff, mem_shift_iff, mem_union, or_assoc]
    refine or_congr_left (iff_of_eq ?_)
    simp only [mem_ofPred_eq, List.length_append, List.length_singleton]
    congr 1
    push_cast
    ring

/-- What one sees in the upper layers. -/
theorem view_append_of_gt (w : ℂ) (hz : -(2 * e.length : ℝ) < z.im) :
    view (d ++ e) z w = view e z w := by
  induction e using List.reverseRecOn generalizing z w with
  | nil =>
    have key {d : List S.Layer} : view d z w = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := im_nonpos_of_mem_drawing (mem_drawing_of_mem_view ha).1
      simp at hz
      linarith
    rw [key, key]
  | append_singleton e x ih =>
    rw [← List.append_assoc, view_concat, view_concat, ih]
    simp at hz ⊢
    linarith

/-- A layer beside strands. -/
theorem mem_drawLayer_whisk : z ∈ drawLayer (l ++ x.1, x.2.1, x.2.2 ++ []) ↔
    z - l.length ∈ drawLayer x ∨ z.im ∈ Icc (-2 : ℝ) 0 ∧ ∃ k < l.length, z.re = k := by
  have e (a : ℕ) : (∃ i < l.length + a, z.re = i) ↔
      (∃ i < l.length, z.re = i) ∨ ∃ i < a, z.re = l.length + i := by
    constructor
    · rintro ⟨i, hi, h⟩
      rcases lt_or_ge i l.length with h' | h'
      · exact .inl ⟨i, h', h⟩
      · exact .inr ⟨i - l.length, by omega, by rw [h, Nat.cast_sub h']; ring⟩
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, by omega, h⟩
      · exact ⟨l.length + i, by omega, by rw [h, Nat.cast_add]⟩
  rw [drawLayer_eq, drawLayer_eq]
  simp only [slab, mem_ofPred_eq, List.length_append, List.append_nil, sub_re, sub_im, natCast_re,
    natCast_im, sub_zero, sub_eq_iff_eq_add', e, Nat.cast_add, ← add_assoc, ← and_or_left]
  rw [or_assoc, or_comm]

/-- **Layers beside strands.** -/
theorem drawing_whiskLayers (l : List S.Colour) (hd : d ≠ []) :
    drawing (whiskLayers l [] d) = {z : ℂ | z - l.length ∈ drawing d} ∪
      {z : ℂ | z.im ∈ Icc (-(2 * d.length : ℝ)) 0 ∧ ∃ k < l.length, z.re = k} := by
  ext z
  induction d using List.reverseRecOn generalizing z with
  | nil => exact absurd rfl hd
  | append_singleton d x ih =>
    rw [whiskLayers, List.map_append, List.map_singleton, drawing_concat, ← whiskLayers, mem_union,
      mem_shift_iff, mem_drawLayer_whisk, mem_union, mem_ofPred_eq, mem_ofPred_eq, drawing_concat,
      mem_union, mem_shift_iff]
    rcases eq_or_ne d [] with rfl | hd
    · simp [whiskLayers]
    rw [ih hd, mem_union, mem_ofPred_eq, mem_ofPred_eq, sub_add_eq_add_sub, or_or_or_comm]
    refine or_congr_right ?_
    have e : (z + 2 * I).re = z.re := by simp
    rw [e, ← or_and_right]
    refine and_congr_left' ?_
    have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
    simp only [mem_Icc, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      add_im, mul_im, re_ofNat, im_ofNat, I_re, I_im, mul_zero, add_zero, mul_one]
    constructor
    · rintro (h | h) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact (le_total z.im (-2)).imp (fun h => ⟨by linarith, by linarith⟩) fun h => ⟨h, h₂⟩

/-- The point of a piece beside strands. -/
theorem piecePoint_whisk :
    piecePoint (l ++ x.1, x.2.1, x.2.2 ++ []) = piecePoint x + l.length := by
  simp only [piecePoint, List.length_append, Nat.cast_add]
  ring

/-- The straight strands of a layer beside strands. -/
theorem mem_layerStrands_whisk {T : ℂ × ℂ × S.Colour} :
    T ∈ layerStrands (l ++ x.1, x.2.1, x.2.2 ++ []) ↔
      (∃ (k : ℕ) (c : S.Colour), l[k]? = some c ∧ T = (k - 2 * I, (k : ℂ), c)) ∨
        ∃ T' ∈ layerStrands x, (T'.1 + l.length, T'.2.1 + l.length, T'.2.2) = T := by
  constructor
  · rintro ⟨i, c, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
    · rcases lt_or_ge i l.length with h | h
      · rw [List.getElem?_append_left h] at hi
        exact .inl ⟨i, c, hi, rfl⟩
      · rw [List.getElem?_append_right h] at hi
        refine .inr ⟨_, ⟨_, c, .inl ⟨hi, rfl⟩⟩, ?_⟩
        simp only [Nat.cast_sub h, sub_add_cancel, sub_add_eq_add_sub]
    · refine .inr ⟨_, ⟨i, c, .inr (.inl ⟨by simpa using hi, rfl⟩)⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [List.length_append, Nat.cast_add] <;> ring
    · refine .inr ⟨_, ⟨i, c, .inr (.inr (.inl ⟨hi, rfl⟩))⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext piecePoint_whisk.symm rfl)
      simp only [List.length_append, Nat.cast_add]
      ring
    · refine .inr ⟨_, ⟨i, c, .inr (.inr (.inr ⟨hi, rfl⟩))⟩, ?_⟩
      refine Prod.ext piecePoint_whisk.symm (Prod.ext ?_ rfl)
      simp only [List.length_append, Nat.cast_add]
      ring
  · rintro (⟨k, c, hk, rfl⟩ | ⟨_, ⟨i, c, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩, rfl⟩)
    · refine ⟨k, c, .inl ⟨?_, rfl⟩⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]
    · refine ⟨l.length + i, c, .inl ⟨?_, ?_⟩⟩
      · rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [Nat.cast_add] <;> ring
    · refine ⟨i, c, .inr (.inl ⟨by simpa using hi, ?_⟩)⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [List.length_append, Nat.cast_add] <;> ring
    · refine ⟨i, c, .inr (.inr (.inl ⟨hi, Prod.ext ?_ (Prod.ext piecePoint_whisk.symm rfl)⟩))⟩
      simp only [List.length_append, Nat.cast_add]
      ring
    · refine ⟨i, c, .inr (.inr (.inr ⟨hi, Prod.ext piecePoint_whisk.symm (Prod.ext ?_ rfl)⟩))⟩
      simp only [List.length_append, Nat.cast_add]
      ring

/-- What one sees beside strands. -/
theorem view_whiskLayers (l : List S.Colour) (d : List S.Layer) (w : ℂ) (hz : -1 < z.re) :
    view (whiskLayers l [] d) (z + l.length) (w + l.length) = view d z w := by
  induction d using List.reverseRecOn generalizing z w with
  | nil =>
    have key {z w : ℂ} : view ([] : List S.Layer) z w = ∅ := eq_empty_of_forall_notMem fun a ha =>
      (mem_drawing_of_mem_view ha).1
    exact key.trans key.symm
  | append_singleton d x ih =>
    rw [whiskLayers, List.map_append, List.map_singleton, view_concat, ← whiskLayers, view_concat,
      add_right_comm, add_right_comm w, ih _ (by simpa)]
    congr 1
    ext a
    have h₁ (y : S.Layer) : strands [y] = layerStrands y := by simp [strands]
    have h₂ (y : S.Layer) : labels [y] = {T | y.2.1 = .vertex T.2 ∧ T.1 = piecePoint y} := by
      simp [labels]
    have hs {u p q : ℂ} : u + l.length ∈ segment ℝ (p + l.length) (q + l.length) ↔
        u ∈ segment ℝ p q := by
      simpa only [add_comm] using mem_segment_translate ℝ (l.length : ℂ)
    unfold view
    rw [h₁, h₁, h₂, h₂]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨T, hT, h⟩
      obtain ⟨k, c, hk, rfl⟩ | ⟨T, hT', rfl⟩ := mem_layerStrands_whisk.1 hT
      · have hk : (k : ℝ) + 1 ≤ l.length := by exact_mod_cast (List.getElem?_eq_some_iff.1 hk).1
        have := ((mem_segment_iff (by simp)).1 h.1).2.2
        simp at this
        linarith
      · exact ⟨T, hT', hs.1 h.1, hs.1 h.2.1, by simpa using h.2.2⟩
    · rintro ⟨T, hT, h⟩
      exact ⟨_, mem_layerStrands_whisk.2 (.inr ⟨T, hT, rfl⟩), hs.2 h.1, hs.2 h.2.1,
        by simpa using h.2.2⟩
    · rintro ⟨T, ⟨hT, hT'⟩, hz, i, h⟩
      rw [piecePoint_whisk] at hT'
      refine ⟨(piecePoint x, T.2), ⟨hT, rfl⟩, add_right_cancel (hz.trans hT'), i, ?_⟩
      rwa [add_left_inj, add_right_comm, hs] at h
    · rintro ⟨T, ⟨hT, hT'⟩, hz, i, h⟩
      refine ⟨(piecePoint x + l.length, T.2), ⟨hT, piecePoint_whisk.symm⟩, by rw [hz, hT'], i, ?_⟩
      rwa [add_left_inj, add_right_comm, hs]

end Skein.PlanarWebSignature
