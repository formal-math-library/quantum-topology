/-
The labels of a drawn web near a point.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Edges
import Canon.Lemmas.Skein.Spider.Drawing.Labels
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# The labels of a drawn web near a point

A point of a drawn web that is not on a piece lies on a strand with one colour. Nearby one sees this
colour above and its dual below. From a piece one sees the colours of its legs, read away from it,
and from a vertex also the vertex, read from the leg along which one looks.

## Main results

* `Skein.PlanarWebSignature.exists_strandSet_of_mem_strands`: the colours of the straight strands
  are those of the words between the layers.
* `Skein.PlanarWebSignature.eventually_inl_mem_view_iff`: the colours that one sees from a point.
* `Skein.PlanarWebSignature.eventually_view_eq`: the labels that one sees from a point that is not
  on a piece.
* `Skein.PlanarWebSignature.eventually_view_cup`, `Skein.PlanarWebSignature.eventually_view_cap`,
  `Skein.PlanarWebSignature.eventually_view_vertex`: the labels that one sees from a piece.
-/

open Complex Set Topology Filter

namespace Skein

namespace WebDrawing.Numbers

variable {W : Numbers}

/-- A point that is not on a piece has one place at each level. -/
theorem eq_or_eq_succ_of_mem_strandSet {L L' i i' : ℕ} {z : ℂ} (hLL : L ≤ L') (hL' : L' ≤ W.length)
    (hi : i < W.width L) (hi' : i' < W.width L') (hz : ∀ j < W.length, z ≠ W.point j)
    (h : z ∈ W.strandSet L i) (h' : z ∈ W.strandSet L' i') :
    L' = L ∧ i' = i ∨ L' = L + 1 ∧ (i' = i ∧ i < W.left L ∨
      ∃ r, W.left L ≤ r ∧ i = r + W.lower L ∧ i' = r + W.upper L) := by
  obtain ⟨h₀, h₁, h₂⟩ := re_eq_of_mem_strandSet hi h
  obtain ⟨h₀', h₁', h₂'⟩ := re_eq_of_mem_strandSet hi' h'
  rcases hLL.eq_or_lt with rfl | hlt
  · refine .inl ⟨rfl, ?_⟩
    have key : ∀ {i i'}, i < i' → i < W.width L → z.re = W.strand L i (z.im - W.height L) →
        z.re ≠ W.strand L i' (z.im - W.height L) := by
      intro i i' hii hi h₂ h₂'
      obtain ⟨e, e'⟩ | ⟨e, e'⟩ := strand_eq_strand hii h₀ h₁ (h₂.symm.trans h₂')
      · have hL : L < W.length := by
          rw [← height_lt_height (W := W), height_length]
          have := h.1
          rw [mem_ofPred_eq] at this
          linarith
        obtain ⟨h₃, h₄⟩ := merge_eq_merge hii ((place_strictMono L).injective e')
        refine hz L hL (Complex.ext ?_ ?_)
        · rw [h₂, strand, e, strand_of_nonneg zero_le_one, low, merge_of_le h₃ (by omega)]
          simp [point]
        · simp only [point]
          linarith
      · obtain - | L := L
        · simp [W.width_zero] at hi
        rw [Nat.add_sub_cancel] at e'
        obtain ⟨h₃, h₄⟩ := merge_eq_merge hii ((place_strictMono L).injective e')
        refine hz L hL' (Complex.ext ?_ ?_)
        · rw [h₂, strand, e, strand_of_nonpos (by norm_num), Nat.add_sub_cancel, up,
            merge_of_le h₃ (by omega)]
          simp [point]
        · simp only [point]
          rw [height_succ] at e
          linarith
    rcases lt_trichotomy i i' with hii | rfl | hii
    · exact absurd h₂' (key hii hi h₂)
    · rfl
    · exact absurd h₂ (key hii hi' h₂')
  · obtain rfl : L' = L + 1 := by
      have : W.height L' ≤ W.height (L + 1) := by rw [height_succ]; linarith
      rw [height_le_height] at this
      omega
    refine .inr ⟨rfl, ?_⟩
    have e : z.im - W.height L = 1 := by rw [height_succ] at h₀'; linarith
    have e' : z.im - W.height (L + 1) = -1 := by rw [height_succ]; linarith
    rw [e, strand, strand_of_nonneg zero_le_one, sub_self, zero_mul, zero_add, one_mul] at h₂
    rw [e', strand, strand_of_nonpos (by norm_num), add_neg_cancel, zero_mul, zero_sub,
      neg_one_mul, neg_neg, Nat.add_sub_cancel] at h₂'
    have hm := (place_strictMono L).injective (h₂.symm.trans h₂')
    have hne : merge (W.left L) (W.lower L) i ≠ W.left L := fun h₃ => by
      refine hz L hL' (Complex.ext ?_ ?_)
      · rw [h₂, low, h₃]
        rfl
      · simp only [point]
        linarith
    have hw := W.width_eq L hL'
    have hw' := W.width_succ L hL'
    rcases lt_or_ge i (W.left L) with hlt | hge
    · exact .inl ⟨by unfold merge at hm; omega, hlt⟩
    · exact .inr ⟨i - W.lower L, by unfold merge at hm hne; omega⟩

end WebDrawing.Numbers

namespace PlanarWebSignature

variable {S : PlanarWebSignature} {t : List S.Colour}

/-- Labelled parts put on top of each other. -/
theorem mem_foldl_image_iff {α : Type*} (τ : α → α) (f : S.Layer → Set α) {d : List S.Layer}
    {T : α} : T ∈ d.foldl (fun E x => τ '' E ∪ f x) ∅ ↔
      ∃ (j : ℕ) (x : S.Layer), d[j]? = some x ∧ ∃ T₀ ∈ f x, τ^[d.length - (j + 1)] T₀ = T := by
  induction d using List.reverseRecOn generalizing T with
  | nil => simp
  | append_singleton d x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · rintro (⟨T, hT, rfl⟩ | h)
      · obtain ⟨j, y, hy, T₀, hT₀, rfl⟩ := ih.1 hT
        have hj := (List.getElem?_eq_some_iff.1 hy).1
        refine ⟨j, y, by rw [List.getElem?_append_left hj, hy], T₀, hT₀, ?_⟩
        rw [← Function.iterate_succ_apply' τ]
        congr 1
        simp
        omega
      · exact ⟨d.length, x, by simp, T, h, by simp⟩
    · rintro ⟨j, y, hy, T₀, hT₀, rfl⟩
      rcases lt_or_ge j d.length with hj | hj
      · rw [List.getElem?_append_left hj] at hy
        refine .inl ⟨_, ih.2 ⟨j, y, hy, T₀, hT₀, rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' τ]
        congr 1
        simp
        omega
      · obtain ⟨hj', hy⟩ := List.getElem?_eq_some_iff.1 hy
        obtain rfl : j = d.length := by
          simp at hj'
          omega
        simp at hy
        exact .inr (by simpa [hy] using hT₀)

/-- The straight strands of a drawn web. -/
theorem mem_strands_iff {d : List S.Layer} {T : ℂ × ℂ × S.Colour} : T ∈ strands d ↔
    ∃ (j : ℕ) (x : S.Layer), d[j]? = some x ∧
      (T.1 - (2 * (j + 1) - 2 * d.length) * I, T.2.1 - (2 * (j + 1) - 2 * d.length) * I, T.2.2) ∈
        layerStrands x := by
  have key (n : ℕ) (T : ℂ × ℂ × S.Colour) :
      (fun T : ℂ × ℂ × S.Colour => (T.1 - 2 * I, T.2.1 - 2 * I, T.2.2))^[n] T =
        (T.1 - n * (2 * I), T.2.1 - n * (2 * I), T.2.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> push_cast <;> ring
  rw [strands, mem_foldl_image_iff]
  refine exists_congr fun j => exists_congr fun x => and_congr_right fun hx => ?_
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have e : ((d.length - (j + 1) : ℕ) : ℂ) * (2 * I) = -((2 * (j + 1) - 2 * d.length) * I) := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  simp only [key, e, sub_neg_eq_add]
  constructor
  · rintro ⟨T, hT, rfl⟩
    simpa using hT
  · exact fun h => ⟨_, h, by simp⟩

/-- The labelled vertices of a drawn web. -/
theorem mem_labels_iff (d : S.Web [] t) {T : ℂ × S.Vertex} : T ∈ labels d.1 ↔
    ∃ (j : ℕ) (x : S.Layer), d.1[j]? = some x ∧ x.2.1 = .vertex T.2 ∧
      T.1 = (numbers d).point j := by
  have key (n : ℕ) (T : ℂ × S.Vertex) :
      (fun T : ℂ × S.Vertex => (T.1 - 2 * I, T.2))^[n] T = (T.1 - n * (2 * I), T.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext ?_ rfl
      push_cast
      ring
  rw [labels, mem_foldl_image_iff]
  refine exists_congr fun j => exists_congr fun x => and_congr_right fun hx => ?_
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have e : ((d.1.length - (j + 1) : ℕ) : ℂ) * (2 * I) = -((2 * (j + 1) - 2 * d.1.length) * I) := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  simp only [key, e, sub_neg_eq_add, point_eq d hx]
  constructor
  · rintro ⟨T, hT, rfl⟩
    simpa using hT
  · exact fun h => ⟨(T.1 - (2 * (j + 1) - 2 * d.1.length) * I, T.2), h, by simp⟩

/-- A through strand keeps its colour. -/
theorem levelWord_succ_getElem? (d : S.Web [] t) {L i i' : ℕ} (hL : L < d.1.length)
    (h : i' = i ∧ i < (numbers d).left L ∨ ∃ r, (numbers d).left L ≤ r ∧
      i = r + (numbers d).lower L ∧ i' = r + (numbers d).upper L) :
    (levelWord [] d.1 (L + 1))[i']? = (levelWord [] d.1 L)[i]? := by
  have hx := List.getElem?_eq_getElem hL
  rw [levelWord_eq d.2 hx, levelWord, hx, Option.elim_some]
  simp only [numbers, hx, Option.elim_some] at h
  rcases h with ⟨rfl, h⟩ | ⟨r, h, rfl, rfl⟩
  · rw [List.append_assoc, List.getElem?_append_left h, List.append_assoc,
      List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1
    simp
    omega

/-- A point that is not on a piece has one colour. -/
theorem eq_of_mem_strandSet (d : S.Web [] t) {L L' i i' : ℕ} {z : ℂ} (hL : L ≤ d.1.length)
    (hL' : L' ≤ d.1.length) {c c' : S.Colour} (hc : (levelWord [] d.1 L)[i]? = some c)
    (hc' : (levelWord [] d.1 L')[i']? = some c')
    (hz : ∀ j < d.1.length, z ≠ (numbers d).point j) (h : z ∈ (numbers d).strandSet L i)
    (h' : z ∈ (numbers d).strandSet L' i') : c = c' := by
  wlog hLL : L ≤ L' generalizing L L' i i' c c'
  · exact (this hL' hL hc' hc h' h (le_of_not_ge hLL)).symm
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  have hi' := (List.getElem?_eq_some_iff.1 hc').1
  rcases WebDrawing.Numbers.eq_or_eq_succ_of_mem_strandSet hLL hL' hi hi' hz h h' with
    ⟨rfl, rfl⟩ | ⟨rfl, h₁⟩
  · exact Option.some_injective _ (hc.symm.trans hc')
  · rw [levelWord_succ_getElem? d hL' h₁] at hc'
    exact Option.some_injective _ (hc.symm.trans hc')

/-- **The colours of the straight strands** are those of the words between the layers. -/
theorem exists_strandSet_of_mem_strands (d : S.Web [] t) {T : ℂ × ℂ × S.Colour}
    (hT : T ∈ strands d.1) {z : ℂ} (hz : z ∈ segment ℝ T.1 T.2.1) :
    T.1.im < T.2.1.im ∧ ∃ L ≤ d.1.length, ∃ i, (levelWord [] d.1 L)[i]? = some T.2.2 ∧
      z ∈ (numbers d).strandSet L i := by
  obtain ⟨j, x, hx, h⟩ := mem_strands_iff.1 hT
  set H : ℂ := (2 * (j + 1) - 2 * d.1.length) * I with hH
  set w : ℂ := z - H with hw
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have hh : (numbers d).height (j + 1) = H.im := by
    simp [WebDrawing.Numbers.height, numbers, hH]
  have hh' : H.re = 0 := by simp [hH]
  have hh0 : H.im ≤ 0 := by
    rw [← hh, ← WebDrawing.Numbers.height_length (W := numbers d)]
    exact WebDrawing.Numbers.height_le_height.2 hj
  have hwz : w ∈ segment ℝ (T.1 - H) (T.2.1 - H) := by
    rw [← mem_segment_translate ℝ H]
    simpa [hw] using hz
  have hre : w.re = z.re := by simp [hw, hh']
  have him : w.im = z.im - H.im := by simp [hw]
  -- the two halves of the layer
  have low : ∀ i c, (levelWord [] d.1 j)[i]? = some c → -2 ≤ w.im → w.im ≤ -1 →
      w.re = (1 - (w.im + 2)) * i + (w.im + 2) * (numbers d).low j i →
      ∃ L ≤ d.1.length, ∃ i, (levelWord [] d.1 L)[i]? = some c ∧ z ∈ (numbers d).strandSet L i := by
    intro i c hc h₁ h₂ h₃
    have e : z.im - (numbers d).height j = w.im + 2 := by
      rw [him, ← hh, WebDrawing.Numbers.height_succ]
      ring
    refine ⟨j, hj.le, i, hc, (WebDrawing.Numbers.mem_strandSet_iff
      (List.getElem?_eq_some_iff.1 hc).1).2 ⟨by linarith, by linarith, by linarith, ?_⟩⟩
    rw [e, WebDrawing.Numbers.strand, WebDrawing.strand_of_nonneg (by linarith), ← hre, h₃]
  have up : ∀ i c, (levelWord [] d.1 (j + 1))[i]? = some c → -1 ≤ w.im → w.im ≤ 0 →
      w.re = (1 + w.im) * i - w.im * (numbers d).up j i →
      ∃ L ≤ d.1.length, ∃ i, (levelWord [] d.1 L)[i]? = some c ∧ z ∈ (numbers d).strandSet L i := by
    intro i c hc h₁ h₂ h₃
    have e : z.im - (numbers d).height (j + 1) = w.im := by rw [him, hh]
    refine ⟨j + 1, hj, i, hc, (WebDrawing.Numbers.mem_strandSet_iff
      (List.getElem?_eq_some_iff.1 hc).1).2 ⟨by linarith, by linarith, by linarith, ?_⟩⟩
    rw [e, WebDrawing.Numbers.strand, WebDrawing.strand_of_nonpos (by linarith), ← hre, h₃,
      Nat.add_sub_cancel]
  have ha : (numbers d).left j = x.1.length := by simp [numbers, hx]
  have hm : (numbers d).lower j = x.2.1.dom.length := by simp [numbers, hx]
  have hm' : (numbers d).upper j = x.2.1.cod.length := by simp [numbers, hx]
  have hp : (numbers d).place j ((numbers d).left j) = (piecePoint x).re := by
    rw [WebDrawing.Numbers.place_left, ha, hm, hm']
    simp [piecePoint]
  have hwl := levelWord_eq d.2 hx
  have hwu : levelWord [] d.1 (j + 1) = x.1 ++ x.2.1.cod ++ x.2.2 := by simp [levelWord, hx]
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
  have hpi : (piecePoint x).im = -1 := by simp [piecePoint]
  have him' : T.1.im < T.2.1.im ↔ (T.1 - H).im < (T.2.1 - H).im := by simp
  rw [him']
  simp only [WebDrawing.Numbers.low, WebDrawing.Numbers.up, hm, hm'] at low up
  have hword (u v w : List S.Colour) {i : ℕ} {c : S.Colour} :
      (u[i]? = some c → (u ++ v ++ w)[i]? = some c) ∧
      (w[i]? = some c → (u ++ v ++ w)[u.length + v.length + i]? = some c) ∧
      (v[i]? = some c → (u ++ v ++ w)[u.length + i]? = some c) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have hi := (List.getElem?_eq_some_iff.1 h).1
    · rwa [List.append_assoc, List.getElem?_append_left hi]
    · rwa [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]
    · rwa [List.append_assoc, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi]
  obtain ⟨i, c, ⟨hc, hT⟩ | ⟨hc, hT⟩ | ⟨hc, hT⟩ | ⟨hc, hT⟩⟩ := h <;>
    simp only [Prod.mk.injEq] at hT <;> obtain ⟨e₁, e₂, rfl⟩ := hT <;>
    have hi := (List.getElem?_eq_some_iff.1 hc).1 <;> rw [e₁, e₂] at hwz ⊢
  · refine ⟨by simp, ?_⟩
    rw [mem_segment_iff (by simp)] at hwz
    simp at hwz
    obtain ⟨h₁, h₂, h₃⟩ := hwz
    rcases le_total w.im (-1) with h | h
    · refine low i _ (hwl ▸ (hword _ _ _).1 hc) h₁ h ?_
      rw [hl _ _ hi]
      linear_combination h₃ / 2
    · refine up i _ (hwu ▸ (hword _ _ _).1 hc) h h₂ ?_
      rw [hl _ _ hi]
      linear_combination h₃ / 2
  · refine ⟨by simp, ?_⟩
    rw [mem_segment_iff (by simp)] at hwz
    simp at hwz
    obtain ⟨h₁, h₂, h₃⟩ := hwz
    rcases le_total w.im (-1) with h | h
    · refine low _ _ (hwl ▸ (hword _ _ _).2.1 hc) h₁ h ?_
      rw [hr _ _ (by omega)]
      push_cast
      linear_combination h₃ / 2
    · refine up _ _ (hwu ▸ (hword _ _ _).2.1 hc) h h₂ ?_
      rw [hr _ _ (by omega)]
      push_cast
      linear_combination h₃ / 2
  · refine ⟨by simp [hpi], ?_⟩
    rw [mem_segment_iff (by simp [hpi]), hpi] at hwz
    simp at hwz
    obtain ⟨h₁, h₂, h₃⟩ := hwz
    refine low _ _ (hwl ▸ (hword _ _ _).2.2 hc) h₁ h₂ ?_
    rw [hmid _ _ (by omega) (by omega)]
    push_cast
    linear_combination h₃
  · refine ⟨by simp [hpi], ?_⟩
    rw [mem_segment_iff (by simp [hpi]), hpi] at hwz
    simp at hwz
    obtain ⟨h₁, h₂, h₃⟩ := hwz
    refine up _ _ (hwu ▸ (hword _ _ _).2.2 hc) h₁ h₂ ?_
    rw [hmid _ _ (by omega) (by omega)]
    push_cast
    linear_combination h₃

/-- There are finitely many straight strands. -/
theorem finite_strands (d : List S.Layer) : (strands d).Finite := by
  have key {α : Type} (l : List S.Colour) (f : ℕ → S.Colour → α) :
      {T | ∃ (i : ℕ) (c : S.Colour), l[i]? = some c ∧ T = f i c}.Finite := by
    refine (finite_range fun i : Fin l.length => f i l[i]).subset ?_
    rintro _ ⟨i, c, hc, rfl⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact ⟨⟨i, hi⟩, rfl⟩
  induction d using List.reverseRecOn with
  | nil => simp [strands]
  | append_singleton d x ih =>
    rw [strands, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine (ih.image _).union (((((key x.1 fun i c => (i - 2 * I, (i : ℂ), c)).union
      (key x.2.2 fun i c => (x.1.length + x.2.1.dom.length + i - 2 * I,
        (x.1.length + x.2.1.cod.length + i : ℂ), c))).union
      (key x.2.1.dom fun i c => (x.1.length + i - 2 * I, piecePoint x, c))).union
      (key x.2.1.cod fun i c => (piecePoint x, (x.1.length + i : ℂ), c))).subset ?_)
    rintro T ⟨i, c, h | h | h | h⟩
    exacts [.inl (.inl (.inl ⟨i, c, h⟩)), .inl (.inl (.inr ⟨i, c, h⟩)), .inl (.inr ⟨i, c, h⟩),
      .inr ⟨i, c, h⟩]

/-- The drawing consists of the straight strands and of the points of the pieces. -/
theorem exists_mem_strands (d : S.Web [] t) {z : ℂ} (hz : z ∈ drawing d.1) :
    (∃ j < d.1.length, z = (numbers d).point j) ∨ ∃ T ∈ strands d.1, z ∈ segment ℝ T.1 T.2.1 := by
  obtain ⟨j, x, hx, h⟩ := (mem_foldl_iff drawLayer).1 hz
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  set H : ℂ := (2 * (j + 1) - 2 * d.1.length) * I with hH
  have key {p q : ℂ} {c : S.Colour} (hT : (p, q, c) ∈ layerStrands x) (hz : z - H ∈ segment ℝ p q) :
      ∃ T ∈ strands d.1, z ∈ segment ℝ T.1 T.2.1 := by
    refine ⟨(H + p, H + q, c), mem_strands_iff.2 ⟨j, x, hx, by simpa [← hH] using hT⟩, ?_⟩
    rwa [← mem_segment_translate ℝ H, add_sub_cancel] at hz
  simp only [drawLayer, mem_union, mem_iUnion, exists_prop, mem_singleton_iff] at h
  rcases h with (((⟨i, hi, h⟩ | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h
  · exact .inr (key ⟨i, _, .inl ⟨List.getElem?_eq_getElem hi, rfl⟩⟩ h)
  · exact .inr (key ⟨i, _, .inr (.inl ⟨List.getElem?_eq_getElem hi, rfl⟩)⟩ h)
  · exact .inr (key ⟨i, _, .inr (.inr (.inl ⟨List.getElem?_eq_getElem hi, rfl⟩))⟩ h)
  · exact .inr (key ⟨i, _, .inr (.inr (.inr ⟨List.getElem?_eq_getElem hi, rfl⟩))⟩ h)
  · exact .inl ⟨j, hj, (point_eq d hx).2 h⟩

/-- Two near points of the drawing lie on one straight strand. -/
theorem eventually_exists_mem_strands (d : S.Web [] t) (z : ℂ) :
    ∀ᶠ w in 𝓝[drawing d.1] z, w = z ∨ (∀ j < d.1.length, w ≠ (numbers d).point j) ∧
      ∃ T ∈ strands d.1, z ∈ segment ℝ T.1 T.2.1 ∧ w ∈ segment ℝ T.1 T.2.1 := by
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ j ∈ Finset.range d.1.length, w = (numbers d).point j → w = z := by
    rw [Finset.eventually_all]
    intro j _
    by_cases h : z = (numbers d).point j
    · exact .of_forall fun w hw => hw.trans h.symm
    · filter_upwards [isOpen_ne.mem_nhds h] with w hw hw' using absurd hw' hw
  have h₂ : ∀ᶠ w in 𝓝 z, ∀ T ∈ strands d.1, w ∈ segment ℝ T.1 T.2.1 → z ∈ segment ℝ T.1 T.2.1 := by
    rw [(finite_strands d.1).eventually_all]
    intro T _
    by_cases h : z ∈ segment ℝ T.1 T.2.1
    · exact .of_forall fun w _ => h
    · have hc : IsClosed (segment ℝ T.1 T.2.1) := by
        rw [segment_eq_image']
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds h] with w hw hw' using absurd hw' hw
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h₁, mem_nhdsWithin_of_mem_nhds h₂]
    with w hw h₁ h₂
  by_cases hwz : w = z
  · exact .inl hwz
  have hwp : ∀ j < d.1.length, w ≠ (numbers d).point j := fun j hj e =>
    hwz (h₁ j (Finset.mem_range.2 hj) e)
  refine .inr ⟨hwp, ?_⟩
  obtain ⟨j, hj, e⟩ | ⟨T, hT, hw⟩ := exists_mem_strands d hw
  · exact absurd e (hwp j hj)
  · exact ⟨T, hT, h₂ T hT hw, hw⟩

/-- **The colours that one sees from a point** nearby are those of the strands above it, and the
duals of those of the strands below it. -/
theorem eventually_inl_mem_view_iff (d : S.Web [] t) (z : ℂ) :
    ∀ᶠ w in 𝓝[drawing d.1] z, ∀ L ≤ d.1.length, ∀ i c, (levelWord [] d.1 L)[i]? = some c →
      w ∈ (numbers d).strandSet L i → ∀ a,
        .inl a ∈ view d.1 z w ↔ z.im < w.im ∧ a = c ∨ w.im < z.im ∧ a = S.dual c := by
  filter_upwards [eventually_exists_mem_strands d z] with w hw L hL i c hc hwL a
  rcases hw with rfl | ⟨hwp, T, hT, hz, hw⟩
  · simp [view]
  have key {T} (hT : T ∈ strands d.1) (h : w ∈ segment ℝ T.1 T.2.1) : T.2.2 = c := by
    obtain ⟨-, L', hL', i', hc', h'⟩ := exists_strandSet_of_mem_strands d hT h
    exact eq_of_mem_strandSet d hL' hL hc' hc hwp h' hwL
  constructor
  · rintro (⟨T, hT, -, hw, ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨_, -, -, _, e, -⟩)
    · exact .inl ⟨h, by simpa [key hT hw] using e⟩
    · exact .inr ⟨h, by simpa [key hT hw] using e⟩
    · simp at e
  · intro h
    refine .inl ⟨T, hT, hz, hw, ?_⟩
    simpa [key hT hw] using h

/-- **The labels that one sees from a point that is not on a piece**: the colour of its strand
above it, and the dual colour below it. -/
theorem eventually_view_eq (d : S.Web [] t) {z : ℂ} (hz : ∀ j < d.1.length, z ≠ (numbers d).point j)
    {L i : ℕ} {c : S.Colour} (hL : L ≤ d.1.length) (hc : (levelWord [] d.1 L)[i]? = some c)
    (h : z ∈ (numbers d).strandSet L i) : ∀ᶠ w in 𝓝[drawing d.1] z, view d.1 z w =
      {a | z.im < w.im ∧ a = .inl c ∨ w.im < z.im ∧ a = .inl (S.dual c)} := by
  filter_upwards [eventually_exists_mem_strands d z] with w hw
  ext a
  have key {T} (hT : T ∈ strands d.1) (h' : z ∈ segment ℝ T.1 T.2.1) : T.2.2 = c := by
    obtain ⟨-, L', hL', i', hc', h'⟩ := exists_strandSet_of_mem_strands d hT h'
    exact eq_of_mem_strandSet d hL' hL hc' hc hz h' h
  constructor
  · rintro (⟨T, hT, hz, hw, h⟩ | ⟨T, hT, e, -⟩)
    · rwa [key hT hz] at h
    · obtain ⟨j, x, hx, -, e'⟩ := (mem_labels_iff d).1 hT
      exact absurd (e.trans e') (hz j (List.getElem?_eq_some_iff.1 hx).1)
  · intro h
    rcases hw with rfl | ⟨-, T, hT, hz, hw⟩
    · simp at h
    · exact .inl ⟨T, hT, hz, hw, by rwa [key hT hz]⟩

/-- The strands that meet a piece are its legs. -/
theorem eq_of_point_mem_segment (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {T : ℂ × ℂ × S.Colour} (hT : T ∈ strands d.1)
    (h : (numbers d).point j ∈ segment ℝ T.1 T.2.1) : ∃ i : ℕ,
      x.2.1.cod[i]? = some T.2.2 ∧ T.1 = (numbers d).point j ∧ T.2.1 = (numbers d).point j +
        legDirection (x.2.1.dom.length + x.2.1.cod.length) i ∨
      x.2.1.dom[i]? = some T.2.2 ∧ T.2.1 = (numbers d).point j ∧ T.1 = (numbers d).point j +
        legDirection (x.2.1.dom.length + x.2.1.cod.length) i - 2 * I := by
  obtain ⟨hlt, -⟩ := exists_strandSet_of_mem_strands d hT h
  obtain ⟨h₁, h₂, h₃⟩ := (mem_segment_iff hlt).1 h
  obtain ⟨j', x', hx', h'⟩ := mem_strands_iff.1 hT
  have hpi (x : S.Layer) : (piecePoint x).im = -1 := by simp [piecePoint]
  have hh (j : ℕ) : (numbers d).height j = 2 * j - 2 * d.1.length := by
    simp [WebDrawing.Numbers.height, numbers]
  have hp : ((numbers d).point j).im = (numbers d).height j + 1 := rfl
  -- the strand belongs to the layer of the piece
  obtain rfl : j' = j := by
    have key : (numbers d).height j' ≤ T.1.im ∧ T.2.1.im ≤ (numbers d).height j' + 2 := by
      obtain ⟨i, c, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := h' <;> simp only [Prod.mk.injEq] at e <;>
        obtain ⟨e₁, e₂, -⟩ := e <;> have e₁ := congrArg Complex.im e₁ <;>
        have e₂ := congrArg Complex.im e₂ <;> simp [hpi] at e₁ e₂ <;> rw [hh] <;>
        constructor <;> linarith
    rw [hp] at h₁ h₂
    have h₄ : (numbers d).height j' < (numbers d).height (j + 1) := by
      rw [WebDrawing.Numbers.height_succ]
      linarith
    have h₅ : (numbers d).height j < (numbers d).height (j' + 1) := by
      rw [WebDrawing.Numbers.height_succ]
      linarith
    rw [WebDrawing.Numbers.height_lt_height] at h₄ h₅
    omega
  obtain rfl : x' = x := by simpa [hx] using hx'.symm
  have hz : (numbers d).point j' - (2 * (j' + 1) - 2 * d.1.length) * I = piecePoint x' :=
    (point_eq d hx).1 rfl
  have hz' : ((numbers d).point j').re =
      x'.1.length + (x'.2.1.dom.length + x'.2.1.cod.length - 1) / 2 := by
    have := congrArg Complex.re hz
    simpa [piecePoint] using this
  have hz'' : ((numbers d).point j').im = 2 * (j' + 1) - 2 * d.1.length - 1 := by
    rw [hp, hh]
    ring
  have hpp : piecePoint x' =
      x'.1.length + (x'.2.1.dom.length + x'.2.1.cod.length - 1) / 2 - I := rfl
  obtain ⟨i, c, ⟨hc, e⟩ | ⟨hc, e⟩ | ⟨hc, e⟩ | ⟨hc, e⟩⟩ := h' <;> simp only [Prod.mk.injEq] at e <;>
    obtain ⟨e₁, e₂, rfl⟩ := e
  · have hi : (i : ℝ) + 1 ≤ x'.1.length := by exact_mod_cast (List.getElem?_eq_some_iff.1 hc).1
    have e₃ := congrArg Complex.re e₁
    have e₄ := congrArg Complex.re e₂
    have e₅ := congrArg Complex.im e₁
    have e₆ := congrArg Complex.im e₂
    simp at e₃ e₄ e₅ e₆
    rw [e₃, e₄] at h₃
    have hD : T.2.1.im - T.1.im = 2 := by linarith
    have : ((numbers d).point j').re = i := by
      linear_combination h₃ / 2 - (((numbers d).point j').re - i) / 2 * hD
    have h₀ : (0 : ℝ) ≤ x'.2.1.dom.length := by positivity
    have h₀' : (0 : ℝ) ≤ x'.2.1.cod.length := by positivity
    linarith
  · have e₃ := congrArg Complex.re e₁
    have e₄ := congrArg Complex.re e₂
    have e₅ := congrArg Complex.im e₁
    have e₆ := congrArg Complex.im e₂
    simp at e₃ e₄ e₅ e₆
    rw [e₃, e₄] at h₃
    have hu : T.2.1.im - ((numbers d).point j').im = 1 := by linarith
    have hv : ((numbers d).point j').im - T.1.im = 1 := by linarith
    have h₀ : (0 : ℝ) ≤ i := by positivity
    have : 2 * ((numbers d).point j').re = (x'.1.length + x'.2.1.dom.length + i) +
        (x'.1.length + x'.2.1.cod.length + i) := by
      linear_combination h₃ - ((numbers d).point j').re * (hu + hv) +
        (x'.1.length + x'.2.1.dom.length + i : ℝ) * hu +
        (x'.1.length + x'.2.1.cod.length + i : ℝ) * hv
    linarith
  · refine ⟨i, .inr ⟨hc, ?_, ?_⟩⟩
    · linear_combination e₂ - hz
    · rw [legDirection]
      push_cast
      linear_combination e₁ - hz - hpp
  · refine ⟨i, .inl ⟨hc, ?_, ?_⟩⟩
    · linear_combination e₁ - hz
    · rw [legDirection]
      push_cast
      linear_combination e₂ - hz - hpp

/-- A point of the leg of a piece. -/
theorem mem_segment_legDirection_iff {z w : ℂ} {n i : ℕ} :
    w ∈ segment ℝ z (z + legDirection n i) ↔
      z.im ≤ w.im ∧ w.im ≤ z.im + 1 ∧ w.re = z.re + (w.im - z.im) * (i - (n - 1) / 2) := by
  rw [mem_segment_iff (by simp [legDirection])]
  simp [legDirection]
  intro _ _
  constructor <;> intro h <;> linear_combination h

/-- **The colours that one sees from a piece** are those of its legs, read away from it. -/
theorem eventually_exists_leg (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x) :
    ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j, w = (numbers d).point j ∨ ∃ (i : ℕ) (c : S.Colour),
      (x.2.1.cod[i]? = some c ∧ ((numbers d).point j).im < w.im ∧
        w ∈ segment ℝ ((numbers d).point j) ((numbers d).point j +
          legDirection (x.2.1.dom.length + x.2.1.cod.length) i) ∧
        ∀ a, .inl a ∈ view d.1 ((numbers d).point j) w ↔ a = c) ∨
      (x.2.1.dom[i]? = some c ∧ w.im < ((numbers d).point j).im ∧
        w.re = ((numbers d).point j).re + (((numbers d).point j).im - w.im) *
          (i - (x.2.1.dom.length + x.2.1.cod.length - 1) / 2) ∧
        ∀ a, .inl a ∈ view d.1 ((numbers d).point j) w ↔ a = S.dual c) := by
  set z := (numbers d).point j with hz
  filter_upwards [eventually_exists_mem_strands d z, eventually_inl_mem_view_iff d z] with w hw hw'
  rcases hw with rfl | ⟨hwp, T, hT, hzT, hwT⟩
  · exact .inl rfl
  obtain ⟨-, L, hL, i', hc, hs⟩ := exists_strandSet_of_mem_strands d hT hwT
  have key := hw' L hL i' _ hc hs
  have hne : w ≠ z := hwp j (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨i, ⟨hi, e₁, e₂⟩ | ⟨hi, e₂, e₁⟩⟩ := eq_of_point_mem_segment d hx hT hzT <;>
    rw [← hz] at e₁ e₂ <;> rw [e₁, e₂] at hwT <;> refine .inr ⟨i, T.2.2, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := mem_segment_legDirection_iff.1 hwT
    have h : z.im < w.im := h₁.lt_of_ne fun e => hne (Complex.ext (by simp [h₃, e]) e.symm)
    exact .inl ⟨hi, h, hwT, fun a => by simp [key, h, h.not_gt]⟩
  · rw [mem_segment_iff (by simp [legDirection]; linarith)] at hwT
    obtain ⟨-, h₂, h₃⟩ := hwT
    simp [legDirection] at h₃
    have h₄ : w.re = z.re + (z.im - w.im) *
        (i - (x.2.1.dom.length + x.2.1.cod.length - 1) / 2) := by linear_combination h₃
    have h : w.im < z.im := h₂.lt_of_ne fun e => hne (Complex.ext (by simp [h₄, e]) e)
    exact .inr ⟨hi, h, h₄, fun a => by simp [key, h, h.not_gt]⟩

/-- The labels of vertices that one sees from a piece. -/
theorem inr_mem_view_point_iff (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {w : ℂ} {a : S.Vertex} : .inr a ∈ view d.1 ((numbers d).point j) w ↔
      ∃ v, x.2.1 = .vertex v ∧ ∃ i, a = S.turn^[i] v ∧ (w = (numbers d).point j ∨
        i < (S.legs v).length ∧ w ∈ segment ℝ ((numbers d).point j) ((numbers d).point j +
          legDirection (S.legs v).length i)) := by
  constructor
  · rintro (⟨T, -, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨T, hT, e, i, ha, h⟩)
    · simp at e
    · simp at e
    obtain ⟨j', x', hx', hv, e'⟩ := (mem_labels_iff d).1 hT
    obtain rfl : j = j' := by
      have h₁ := congrArg Complex.im (e.trans e')
      have h₂ : (numbers d).height j = (numbers d).height j' := add_right_cancel h₁
      exact le_antisymm (WebDrawing.Numbers.height_le_height.1 h₂.le)
        (WebDrawing.Numbers.height_le_height.1 h₂.ge)
    obtain rfl : x' = x := by simpa [hx] using hx'.symm
    exact ⟨T.2, hv, i, Sum.inr_injective ha, h⟩
  · rintro ⟨v, hv, i, rfl, h⟩
    exact .inr ⟨(_, v), (mem_labels_iff d).2 ⟨j, x, hx, hv, rfl⟩, rfl, i, rfl, h⟩

/-- **The labels that one sees from a cup.** -/
theorem eventually_view_cup (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {c : S.Colour} (hc : x.2.1 = .cup c) :
    ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j, w = (numbers d).point j ∨
      ((numbers d).point j).im < w.im ∧
        (w.re < ((numbers d).point j).re ∧ view d.1 ((numbers d).point j) w = {.inl c} ∨
          ((numbers d).point j).re < w.re ∧
            view d.1 ((numbers d).point j) w = {.inl (S.dual c)}) := by
  filter_upwards [eventually_exists_leg d hx] with w hw
  refine hw.imp_right ?_
  have h₁ (a) : .inr a ∉ view d.1 ((numbers d).point j) w := by
    simp [inr_mem_view_point_iff d hx, hc]
  rintro ⟨i, c', ⟨hi, h₂, h₃, h₄⟩ | ⟨hi, -⟩⟩
  · obtain ⟨-, -, h₃⟩ := mem_segment_legDirection_iff.1 h₃
    have h₅ : view d.1 ((numbers d).point j) w = {.inl c'} := by
      ext (a | a)
      · simp [h₄]
      · simp [h₁]
    rw [hc] at hi h₃
    simp only [Piece.dom, Piece.cod, List.length_nil, List.length_cons] at h₃
    refine ⟨h₂, ?_⟩
    obtain - | - | i := i
    · obtain rfl : c = c' := by simpa [Piece.cod] using hi
      refine .inl ⟨?_, h₅⟩
      rw [h₃]
      norm_num
      linarith
    · obtain rfl : S.dual c = c' := by simpa [Piece.cod] using hi
      refine .inr ⟨?_, h₅⟩
      rw [h₃]
      norm_num
      linarith
    · simp [Piece.cod] at hi
  · simp [hc, Piece.dom] at hi

/-- **The labels that one sees from a cap.** -/
theorem eventually_view_cap (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {c : S.Colour} (hc : x.2.1 = .cap c) :
    ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j, w = (numbers d).point j ∨
      w.im < ((numbers d).point j).im ∧
        (w.re < ((numbers d).point j).re ∧ view d.1 ((numbers d).point j) w = {.inl (S.dual c)} ∨
          ((numbers d).point j).re < w.re ∧ view d.1 ((numbers d).point j) w = {.inl c}) := by
  filter_upwards [eventually_exists_leg d hx] with w hw
  refine hw.imp_right ?_
  have h₁ (a) : .inr a ∉ view d.1 ((numbers d).point j) w := by
    simp [inr_mem_view_point_iff d hx, hc]
  rintro ⟨i, c', ⟨hi, -⟩ | ⟨hi, h₂, h₃, h₄⟩⟩
  · simp [hc, Piece.cod] at hi
  · have h₅ : view d.1 ((numbers d).point j) w = {.inl (S.dual c')} := by
      ext (a | a)
      · simp [h₄]
      · simp [h₁]
    rw [hc] at hi h₃
    simp only [Piece.dom, Piece.cod, List.length_nil, List.length_cons] at h₃
    refine ⟨h₂, ?_⟩
    obtain - | - | i := i
    · obtain rfl : c = c' := by simpa [Piece.dom] using hi
      refine .inl ⟨?_, h₅⟩
      rw [h₃]
      norm_num
      linarith
    · obtain rfl : S.dual c = c' := by simpa [Piece.dom] using hi
      refine .inr ⟨?_, by rw [h₅, S.dual_dual]⟩
      rw [h₃]
      norm_num
      linarith
    · simp [Piece.dom] at hi

/-- **The labels that one sees from a vertex**: along a leg its colour, and the vertex read from
this leg. -/
theorem eventually_view_vertex (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {v : S.Vertex} (hv : x.2.1 = .vertex v) :
    ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j, w = (numbers d).point j ∨
      ∃ (i : ℕ) (c : S.Colour), (S.legs v)[i]? = some c ∧ w ∈ segment ℝ ((numbers d).point j)
        ((numbers d).point j + legDirection (S.legs v).length i) ∧
          view d.1 ((numbers d).point j) w = {.inl c, .inr (S.turn^[i] v)} := by
  filter_upwards [eventually_exists_leg d hx] with w hw
  refine hw.imp_right ?_
  rintro ⟨i, c, ⟨hi, h₂, h₃, h₄⟩ | ⟨hi, -⟩⟩
  · rw [hv] at hi h₃
    have h₃' : w ∈ segment ℝ ((numbers d).point j) ((numbers d).point j +
        legDirection (S.legs v).length i) := by simpa [Piece.dom, Piece.cod] using h₃
    refine ⟨i, c, hi, h₃', ?_⟩
    ext (a | a)
    · simp [h₄]
    · rw [inr_mem_view_point_iff d hx, hv]
      constructor
      · rintro ⟨v', e, i', rfl, rfl | ⟨-, h⟩⟩
        · exact absurd h₂ (lt_irrefl _)
        obtain rfl : v = v' := by simpa using e
        have h₅ := (mem_segment_legDirection_iff.1 h).2.2
        rw [(mem_segment_legDirection_iff.1 h₃').2.2, add_right_inj,
          mul_right_inj' (sub_pos.2 h₂).ne', sub_left_inj, Nat.cast_inj] at h₅
        simp [h₅]
      · intro h
        refine ⟨v, rfl, i, by simpa using h, .inr ⟨?_, h₃'⟩⟩
        exact (List.getElem?_eq_some_iff.1 hi).1
  · simp [hv, Piece.dom] at hi

end PlanarWebSignature

end Skein
