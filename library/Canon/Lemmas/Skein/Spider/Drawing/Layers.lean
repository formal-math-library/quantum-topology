/-
The drawing of a web and the numbers of its strands.
-/
import Canon.Lemmas.Skein.Spider.Drawing
import Canon.Lemmas.Skein.Spider.Drawing.Faces

/-!
# The drawing of a web and the numbers of its strands

The drawing of a web without lower ends depends only on the numbers of strands beside its pieces and
of the ends of the pieces.

## Main definitions

* `Skein.PlanarWebSignature.levelWord`: the word of a web at a level between two layers.
* `Skein.PlanarWebSignature.numbers`: the numbers of strands of a web.

## Main results

* `Skein.PlanarWebSignature.drawing_eq`: the drawing of a web is that of its numbers.
* `Skein.PlanarWebSignature.mem_nodes_iff`: the vertices of the drawing.
-/

open Complex PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The word at a level of a list of layers that starts at the word `s`. -/
def levelWord (s : List S.Colour) (d : List S.Layer) : ℕ → List S.Colour
  | 0 => s
  | j + 1 => d[j]?.elim [] fun x => x.1 ++ x.2.1.cod ++ x.2.2

/-- The layers of a web fit together. -/
theorem levelWord_eq {s t : List S.Colour} {d : List S.Layer} (h : S.IsWeb s t d) {j : ℕ}
    {x : S.Layer} (hx : d[j]? = some x) : levelWord s d j = x.1 ++ x.2.1.dom ++ x.2.2 := by
  induction d generalizing s j with
  | nil => simp at hx
  | cons y d ih =>
    obtain ⟨-, -, rfl, h'⟩ := isDiag_cons_iff.1 h
    obtain - | j := j
    · obtain rfl : y = x := by simpa using hx
      rfl
    · rw [← ih h' hx]
      obtain - | j := j <;> rfl

/-- The word at the top level. -/
theorem levelWord_length {s t : List S.Colour} {d : List S.Layer} (h : S.IsWeb s t d) :
    levelWord s d d.length = t := by
  induction d generalizing s with
  | nil => exact isDiag_nil_iff.1 h
  | cons y d ih =>
    obtain ⟨-, -, -, h'⟩ := isDiag_cons_iff.1 h
    rw [← ih h']
    obtain - | ⟨z, d⟩ := d <;> rfl

/-- The numbers of strands of a web without lower ends. -/
def numbers {t : List S.Colour} (d : S.Web [] t) : WebDrawing.Numbers where
  length := d.1.length
  width L := (levelWord [] d.1 L).length
  left j := d.1[j]?.elim 0 fun x => x.1.length
  right j := d.1[j]?.elim 0 fun x => x.2.2.length
  lower j := d.1[j]?.elim 0 fun x => x.2.1.dom.length
  upper j := d.1[j]?.elim 0 fun x => x.2.1.cod.length
  width_zero := rfl
  width_eq j hj := by
    have hx := List.getElem?_eq_getElem hj
    rw [levelWord_eq d.2 hx]
    simp [hx, Nat.add_assoc]
  width_succ j hj := by
    simp [levelWord, List.getElem?_eq_getElem hj, Nat.add_assoc]

/-- A point of a segment that goes up. -/
theorem mem_segment_iff {p q z : ℂ} (h : p.im < q.im) : z ∈ segment ℝ p q ↔
    p.im ≤ z.im ∧ z.im ≤ q.im ∧
      (q.im - p.im) * z.re = (q.im - z.im) * p.re + (z.im - p.im) * q.re := by
  have h' : 0 < q.im - p.im := sub_pos.2 h
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have e : (AffineMap.lineMap p q t).im = p.im + t * (q.im - p.im) := by
      simp [AffineMap.lineMap_apply_module]
      ring
    have h₁ := mul_nonneg ht.1 h'.le
    have h₂ := mul_le_mul_of_nonneg_right ht.2 h'.le
    rw [e]
    refine ⟨by linarith, by linarith, ?_⟩
    simp [AffineMap.lineMap_apply_module]
    ring
  · rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨t, ht⟩ : ∃ t, t * (q.im - p.im) = z.im - p.im := ⟨_, div_mul_cancel₀ _ h'.ne'⟩
    refine ⟨t, ⟨?_, ?_⟩, Complex.ext (mul_left_cancel₀ h'.ne' ?_) ?_⟩
    · exact nonneg_of_mul_nonneg_left (by linarith) h'
    · exact le_of_mul_le_mul_right (by linarith) h'
    · have e : (AffineMap.lineMap p q t).re = (1 - t) * p.re + t * q.re := by
        simp [AffineMap.lineMap_apply_module]
      rw [e]
      linear_combination (q.re - p.re) * ht - h₂
    · simp [AffineMap.lineMap_apply_module]
      linear_combination ht

/-- The drawing of a layer, in the heights below and above its piece. -/
theorem mem_drawLayer_iff {t : List S.Colour} (d : S.Web [] t) {j : ℕ} {x : S.Layer}
    (hx : d.1[j]? = some x) {z : ℂ} : z ∈ drawLayer x ↔ z = piecePoint x ∨
      (-2 ≤ z.im ∧ z.im ≤ -1 ∧ ∃ i < (numbers d).width j,
        z.re = (1 - (z.im + 2)) * i + (z.im + 2) * (numbers d).low j i) ∨
      -1 ≤ z.im ∧ z.im ≤ 0 ∧ ∃ i < (numbers d).width (j + 1),
        z.re = (1 + z.im) * i - z.im * (numbers d).up j i := by
  have hw : (numbers d).width j = x.1.length + x.2.1.dom.length + x.2.2.length := by
    simp [numbers, levelWord_eq d.2 hx, Nat.add_assoc]
  have hw' : (numbers d).width (j + 1) = x.1.length + x.2.1.cod.length + x.2.2.length := by
    simp [numbers, levelWord, hx, Nat.add_assoc]
  have ha : (numbers d).left j = x.1.length := by simp [numbers, hx]
  have hm : (numbers d).lower j = x.2.1.dom.length := by simp [numbers, hx]
  have hm' : (numbers d).upper j = x.2.1.cod.length := by simp [numbers, hx]
  have hp : (numbers d).place j ((numbers d).left j) = (piecePoint x).re := by
    rw [WebDrawing.Numbers.place_left, ha, hm, hm']
    simp [piecePoint]
  have s₁ (i : ℕ) : z ∈ segment ℝ (i - 2 * I) i ↔ -2 ≤ z.im ∧ z.im ≤ 0 ∧ z.re = i := by
    rw [mem_segment_iff (by simp)]
    simp
    intro _ _
    constructor <;> intro h <;> linarith
  have s₂ (i : ℕ) : z ∈ segment ℝ (x.1.length + x.2.1.dom.length + i - 2 * I)
      (x.1.length + x.2.1.cod.length + i) ↔ -2 ≤ z.im ∧ z.im ≤ 0 ∧
        2 * z.re = -z.im * (x.1.length + x.2.1.dom.length + i) +
          (z.im + 2) * (x.1.length + x.2.1.cod.length + i) := by
    rw [mem_segment_iff (by simp)]
    simp
  have s₃ (i : ℕ) : z ∈ segment ℝ (x.1.length + i - 2 * I) (piecePoint x) ↔
      -2 ≤ z.im ∧ z.im ≤ -1 ∧
        z.re = (-1 - z.im) * (x.1.length + i) + (z.im + 2) * (piecePoint x).re := by
    have e : (piecePoint x).im = -1 := by simp [piecePoint]
    rw [mem_segment_iff (by simp [e]), e]
    simp
    intro _ _
    constructor <;> intro h <;> linarith
  have s₄ (i : ℕ) : z ∈ segment ℝ (piecePoint x) (x.1.length + i) ↔
      -1 ≤ z.im ∧ z.im ≤ 0 ∧
        z.re = -z.im * (piecePoint x).re + (z.im + 1) * (x.1.length + i) := by
    have e : (piecePoint x).im = -1 := by simp [piecePoint]
    rw [mem_segment_iff (by simp [e]), e]
    simp
  rw [hw, hw']
  simp only [drawLayer, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, s₁, s₂,
    s₃, s₄]
  have hl (i m : ℕ) (h : i < x.1.length) :
      (numbers d).place j (WebDrawing.merge ((numbers d).left j) m i) = i :=
    WebDrawing.Numbers.place_merge_of_lt (ha ▸ h)
  have hmid (i m : ℕ) (h : x.1.length ≤ i) (h' : i < x.1.length + m) :
      (numbers d).place j (WebDrawing.merge ((numbers d).left j) m i) = (piecePoint x).re := by
    rw [WebDrawing.Numbers.merge_of_le (ha ▸ h) (ha ▸ h'), hp]
  have hr (i m : ℕ) (h : x.1.length + m ≤ i) :
      (numbers d).place j (WebDrawing.merge ((numbers d).left j) m i) =
        i - m + (x.2.1.dom.length + x.2.1.cod.length) / 2 := by
    rw [WebDrawing.Numbers.place_merge_of_le (ha ▸ h), hm, hm']
  simp only [WebDrawing.Numbers.low, WebDrawing.Numbers.up, hm, hm']
  constructor
  · rintro ((((⟨i, hi, h₁, h₂, h₃⟩ | ⟨i, hi, h₁, h₂, h₃⟩) | ⟨i, hi, h₁, h₂, h₃⟩) |
      ⟨i, hi, h₁, h₂, h₃⟩) | h)
    · rcases le_total z.im (-1) with h | h
      · refine .inr (.inl ⟨h₁, h, i, by omega, ?_⟩)
        rw [hl _ _ hi, h₃]
        ring
      · refine .inr (.inr ⟨h, h₂, i, by omega, ?_⟩)
        rw [hl _ _ hi, h₃]
        ring
    · rcases le_total z.im (-1) with h | h
      · refine .inr (.inl ⟨h₁, h, x.1.length + x.2.1.dom.length + i, by omega, ?_⟩)
        rw [hr _ _ (by omega)]
        push_cast
        linear_combination h₃ / 2
      · refine .inr (.inr ⟨h, h₂, x.1.length + x.2.1.cod.length + i, by omega, ?_⟩)
        rw [hr _ _ (by omega)]
        push_cast
        linear_combination h₃ / 2
    · refine .inr (.inl ⟨h₁, h₂, x.1.length + i, by omega, ?_⟩)
      rw [hmid _ _ (by omega) (by omega)]
      push_cast
      linear_combination h₃
    · refine .inr (.inr ⟨h₁, h₂, x.1.length + i, by omega, ?_⟩)
      rw [hmid _ _ (by omega) (by omega)]
      push_cast
      linear_combination h₃
    · exact .inl h
  · rintro (h | ⟨h₁, h₂, i, hi, h₃⟩ | ⟨h₁, h₂, i, hi, h₃⟩)
    · exact .inr h
    · rcases lt_or_ge i x.1.length with h | h
      · refine .inl (.inl (.inl (.inl ⟨i, h, h₁, by linarith, ?_⟩)))
        rw [h₃, hl _ _ h]
        ring
      rcases lt_or_ge i (x.1.length + x.2.1.dom.length) with h' | h'
      · refine .inl (.inl (.inr ⟨i - x.1.length, by omega, h₁, h₂, ?_⟩))
        rw [h₃, hmid _ _ h h', Nat.cast_sub h]
        ring
      · refine .inl (.inl (.inl (.inr ⟨i - (x.1.length + x.2.1.dom.length), by omega, h₁,
          by linarith, ?_⟩)))
        rw [h₃, hr _ _ h', Nat.cast_sub h']
        push_cast
        ring
    · rcases lt_or_ge i x.1.length with h | h
      · refine .inl (.inl (.inl (.inl ⟨i, h, by linarith, h₂, ?_⟩)))
        rw [h₃, hl _ _ h]
        ring
      rcases lt_or_ge i (x.1.length + x.2.1.cod.length) with h' | h'
      · refine .inl (.inr ⟨i - x.1.length, by omega, h₁, h₂, ?_⟩)
        rw [h₃, hmid _ _ h h', Nat.cast_sub h]
        ring
      · refine .inl (.inl (.inl (.inr ⟨i - (x.1.length + x.2.1.cod.length), by omega,
          by linarith, h₂, ?_⟩)))
        rw [h₃, hr _ _ h', Nat.cast_sub h']
        push_cast
        ring

/-- Sets put on top of each other. -/
theorem mem_foldl_iff (f : S.Layer → Set ℂ) {d : List S.Layer} {z : ℂ} :
    z ∈ d.foldl (fun G x => (fun z => z - 2 * I) '' G ∪ f x) ∅ ↔
      ∃ (j : ℕ) (x : S.Layer), d[j]? = some x ∧ z - (2 * (j + 1) - 2 * d.length) * I ∈ f x := by
  induction d using List.reverseRecOn generalizing z with
  | nil => simp
  | append_singleton d x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · rintro (⟨w, hw, rfl⟩ | h)
      · obtain ⟨j, y, hy, h⟩ := ih.1 hw
        refine ⟨j, y, ?_, ?_⟩
        · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
        · convert h using 1
          simp
          ring
      · exact ⟨d.length, x, by simp, by simpa using h⟩
    · rintro ⟨j, y, hy, h⟩
      rcases lt_or_ge j d.length with hj | hj
      · rw [List.getElem?_append_left hj] at hy
        refine .inl ⟨z + 2 * I, ih.2 ⟨j, y, hy, ?_⟩, by simp⟩
        convert h using 1
        simp
        ring
      · obtain ⟨hj', hy⟩ := List.getElem?_eq_some_iff.1 hy
        obtain rfl : j = d.length := by
          simp at hj'
          omega
        simp at hy h
        exact .inr (hy ▸ h)

/-- The point of a piece. -/
theorem point_eq {t : List S.Colour} (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {z : ℂ} : z = (numbers d).point j ↔
      z - (2 * (j + 1) - 2 * d.1.length) * I = piecePoint x := by
  have e : (numbers d).point j = piecePoint x + (2 * (j + 1) - 2 * d.1.length) * I := by
    refine Complex.ext ?_ ?_
    · simp only [WebDrawing.Numbers.point, WebDrawing.Numbers.place_left]
      simp [numbers, hx, piecePoint]
    · simp [WebDrawing.Numbers.point, WebDrawing.Numbers.height, numbers, piecePoint]
      ring
  rw [e, sub_eq_iff_eq_add]

/-- The drawing of a web is that of the numbers of its strands. -/
theorem drawing_eq {t : List S.Colour} (d : S.Web [] t) : drawing d.1 = (numbers d).drawing := by
  ext z
  have key {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x) :
      z - (2 * (j + 1) - 2 * d.1.length) * I ∈ drawLayer x ↔ z = (numbers d).point j ∨
        ((numbers d).height j ≤ z.im ∧ z.im ≤ (numbers d).height j + 1 ∧
          ∃ i < (numbers d).width j, z.re = (1 - (z.im - (numbers d).height j)) * i +
            (z.im - (numbers d).height j) * (numbers d).low j i) ∨
        (numbers d).height j + 1 ≤ z.im ∧ z.im ≤ (numbers d).height (j + 1) ∧
          ∃ i < (numbers d).width (j + 1), z.re = (1 + (z.im - (numbers d).height (j + 1))) * i -
            (z.im - (numbers d).height (j + 1)) * (numbers d).up j i := by
    have him : (z - (2 * (j + 1) - 2 * d.1.length) * I).im =
        z.im - (numbers d).height (j + 1) := by
      simp [WebDrawing.Numbers.height, numbers]
    have hre : (z - (2 * (j + 1) - 2 * d.1.length) * I).re = z.re := by simp
    rw [mem_drawLayer_iff d hx, point_eq d hx, him, hre, WebDrawing.Numbers.height_succ]
    refine or_congr_right
      (or_congr (and_congr ?_ (and_congr ?_ ?_)) (and_congr ?_ (and_congr ?_ ?_)))
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · simp only [sub_add_cancel, sub_add_eq_sub_sub]
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · exact Iff.rfl
  rw [drawing, mem_foldl_iff]
  constructor
  · rintro ⟨j, x, hx, h⟩
    exact ⟨j, (List.getElem?_eq_some_iff.1 hx).1, (key hx).1 h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, _, List.getElem?_eq_getElem hj, (key (List.getElem?_eq_getElem hj)).2 h⟩

/-- The vertices of a drawing. -/
theorem mem_nodes_iff {t : List S.Colour} (d : S.Web [] t) {z : ℂ} : z ∈ nodes d.1 ↔
    ∃ (j : ℕ) (x : S.Layer) (v : S.Vertex), d.1[j]? = some x ∧ x.2.1 = .vertex v ∧
      z = (numbers d).point j := by
  rw [nodes, mem_foldl_iff]
  constructor
  · rintro ⟨j, x, hx, ⟨v, hv⟩, h⟩
    exact ⟨j, x, v, hx, hv, (point_eq d hx).2 h⟩
  · rintro ⟨j, x, v, hx, hv, h⟩
    exact ⟨j, x, hx, ⟨v, hv⟩, (point_eq d hx).1 h⟩

end Skein.PlanarWebSignature
