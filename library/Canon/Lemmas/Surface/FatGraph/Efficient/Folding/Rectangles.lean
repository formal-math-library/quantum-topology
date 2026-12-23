/-
The rectangles of gluing data and the images of points of their long sides.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.Along
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.CrossMap

/-!
# Rectangles of gluing data

The two contours make gluing data into rectangles with foldings.  A point of a long side has its
images in the shrunk strands of its dart, and all of them are one point of the glued surface,
where one strand meets the next and where one side meets the next one.  The strands over a piece
of a boundary cycle give images of the points at all distances along the piece.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.rectangles`: the rectangles.
* `Surface.FatGraph.FatMap.GluingData.related_of_isAt`: one point has one image.
* `Surface.FatGraph.FatMap.GluingData.exists_isImage_of_split`: images along a piece of a cycle.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

/-- A point within the sum of a list of nonnegative numbers is in one of its terms. -/
theorem exists_split_of_mem_sum {α : Type*} (f : α → ℝ) :
    ∀ {l : List α} (_ : l ≠ []) {S : ℝ} (_ : 0 ≤ S) (_ : S ≤ (l.map f).sum),
      ∃ A x B, l = A ++ x :: B ∧ (A.map f).sum ≤ S ∧ S ≤ (A.map f).sum + f x
  | [], h, _, _, _ => absurd rfl h
  | [x], _, S, h₀, h₁ => ⟨[], x, [], rfl, by simpa using h₀, by simpa using h₁⟩
  | x :: y :: l, _, S, h₀, h₁ => by
    rcases le_total S (f x) with h | h
    · exact ⟨[], x, y :: l, rfl, by simpa using h₀, by simpa using h⟩
    · obtain ⟨A, z, B, hl, hA, hB⟩ := exists_split_of_mem_sum f (l := y :: l) (by simp)
        (S := S - f x) (by linarith) (by simp only [List.map_cons, List.sum_cons] at h₁ ⊢; linarith)
      exact ⟨x :: A, z, B, by rw [hl, List.cons_append],
        by simp only [List.map_cons, List.sum_cons]; linarith,
        by simp only [List.map_cons, List.sum_cons]; linarith⟩

namespace FatGraph

variable {G : FatGraph}

/-- The start of a piece of a boundary cycle is a shorter piece. -/
theorem boundarySegment_split {c e : G.Dart} {n : ℕ} {A B : List G.Dart}
    (h : G.boundarySegment c n = A ++ e :: B) :
    A.length < n ∧ e = G.next^[A.length + 1] c ∧ A = G.boundarySegment c A.length := by
  have hlen : A.length < n := by
    have := congrArg List.length h
    simp [boundarySegment] at this
    omega
  refine ⟨hlen, ?_, ?_⟩
  · have h' := congrArg (fun l : List G.Dart => l[A.length]?) h
    simp only [boundarySegment, List.getElem?_map, List.getElem?_range hlen, Option.map_some,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at h'
    exact h'.symm
  · have h' := congrArg (List.take A.length) h
    rw [List.take_left, boundarySegment, ← List.map_take, List.take_range, Nat.min_eq_left hlen.le]
      at h'
    exact h'.symm

namespace FatMap.GluingData

variable {g : FatMap G G} (D : g.GluingData)

/-- The rectangles with the two foldings. -/
def rectangles : g.Rectangles where
  r := g.growth
  one_lt := D.one_lt_growth
  len := D.w
  wid := D.v
  isLength_len := D.isLength_w
  isLength_wid := D.isLength_v
  stretch_len := D.stretch_w
  sum_over := D.sum_over
  cross := D.cross
  along := D.along

variable {D} {d : G.Dart} {t : ℝ}

/-- The strands before one of its dart give the length before it. -/
theorem before_eq_take (d : G.Dart) (i : Fin (g.word d).length) :
    g.before D.w ⟨d, i⟩ = (((g.strandList d).take i).map fun s => D.w s.over).sum := by
  show (((g.word d).take i).map D.w).sum = _
  rw [← congrArg (List.take i) (map_over_strandList (g := g) d), ← List.map_take, List.map_map]
  rfl

/-- A strand list split at a strand. -/
theorem strandList_split {s : g.Strands} {A B : List g.Strands}
    (h : g.strandList d = A ++ s :: B) :
    s.1 = d ∧ (A.map fun u => D.w u.over).sum = g.before D.w s := by
  have hlen : A.length < (g.word d).length := by
    have := congrArg List.length h
    simp [strandList] at this
    omega
  have hs : s = ⟨d, ⟨A.length, hlen⟩⟩ := by
    have h' := congrArg (fun l : List g.Strands => l[A.length]?) h
    simp [strandList, List.getElem?_eq_getElem (l := List.finRange (g.word d).length)
      (i := A.length) (by simpa using hlen)] at h'
    exact h'.symm
  subst hs
  refine ⟨rfl, ?_⟩
  rw [before_eq_take]
  have h' := congrArg (List.take A.length) h
  rw [List.take_left] at h'
  rw [h']

/-- The image of a piece of a boundary cycle is stretched by the factor. -/
theorem sum_flatMap_strandList (ds : List G.Dart) :
    ((ds.flatMap g.strandList).map fun s => D.w s.over).sum = g.growth * (ds.map D.w).sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      mul_add, ← D.stretch_w a, stretch, ← map_over_strandList, List.map_map]
    rfl

/-- A strand over a list of darts belongs to one of them, after the images of those before. -/
theorem flatMap_strandList_split :
    ∀ {ds : List G.Dart} {A B : List g.Strands} {s : g.Strands},
      ds.flatMap g.strandList = A ++ s :: B →
      ∃ A₁ A₂, ds = A₁ ++ s.1 :: A₂ ∧
        (A.map fun u => D.w u.over).sum = g.growth * (A₁.map D.w).sum + g.before D.w s := by
  intro ds
  induction ds with
  | nil => intro A B s h; simp at h
  | cons a ds ih =>
    intro A B s h
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨A', rfl, h'⟩ | ⟨C, hC, h'⟩
    · obtain ⟨A₁, A₂, rfl, hsum⟩ := ih h'
      refine ⟨a :: A₁, A₂, rfl, ?_⟩
      have ha := D.stretch_w a
      rw [stretch, ← map_over_strandList, List.map_map] at ha
      rw [List.map_append, List.sum_append, hsum, List.map_cons, List.sum_cons,
        show ((g.strandList a).map fun u => D.w u.over).sum = g.growth * D.w a from ha]
      ring
    · cases C with
      | nil =>
        simp only [List.nil_append] at h'
        rw [List.append_nil] at hC
        obtain ⟨A₁, A₂, rfl, hsum⟩ := ih (A := []) (B := B) h'.symm
        refine ⟨a :: A₁, A₂, rfl, ?_⟩
        have ha := D.stretch_w a
        rw [stretch, ← map_over_strandList, List.map_map] at ha
        rw [← hC, List.map_cons, List.sum_cons,
          show ((g.strandList a).map fun u => D.w u.over).sum = g.growth * D.w a from ha]
        simp only [List.map_nil, List.sum_nil] at hsum
        linarith
      | cons x C =>
        rw [List.cons_append, List.cons.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        obtain ⟨hs, hsum⟩ := strandList_split (D := D) hC
        refine ⟨[], ds, by rw [hs]; rfl, ?_⟩
        simpa using hsum

/-- A strand ends within the image of its dart. -/
theorem before_mem (s : g.Strands) :
    0 ≤ g.before D.w s ∧ g.before D.w s + D.w s.over ≤ g.growth * D.w s.1 := by
  obtain ⟨d, i⟩ := s
  refine ⟨List.sum_nonneg fun x hx => ?_, ?_⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact (D.isLength_w.1 e).le
  · rw [← D.stretch_w d, stretch, before]
    have h := List.sum_take_succ ((g.word d).map D.w) i (by simp)
    rw [← List.map_take, List.getElem_map, ← List.map_take] at h
    have h₂ := List.sum_take_add_sum_drop ((g.word d).map D.w) (i + 1)
    rw [← List.map_take] at h₂
    have h₃ : 0 ≤ (((g.word d).map D.w).drop (i + 1)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hx)
      exact (D.isLength_w.1 e).le
    show _ + D.w (g.word d)[i] ≤ _
    simp only [Fin.getElem_fin] at h ⊢
    linarith

/-- An image of a point in a given strand. -/
theorem isImage_of_strand {s : g.Strands} {x : ℝ} (hx : x ∈ Set.Icc 0 (D.w s.over)) :
    (g.before D.w s + x) / g.growth ∈ Set.Icc 0 (D.w s.1) ∧
      D.rectangles.IsImage (s.1, (g.before D.w s + x) / g.growth, 0)
        (s.over, x, g.strandPos D.v g.growth s) := by
  obtain ⟨h₁, h₂⟩ := before_mem (D := D) s
  refine ⟨⟨div_nonneg (by linarith [hx.1]) D.growth_pos.le, ?_⟩, s, rfl, ?_, ?_⟩
  · rw [div_le_iff₀ D.growth_pos, mul_comm]
    linarith [hx.2]
  · show g.growth * ((g.before D.w s + x) / g.growth) - g.before D.w s ∈ Set.Icc 0 (D.w s.over)
    rwa [mul_div_cancel₀ _ D.growth_pos.ne', add_sub_cancel_left]
  · show _ = (s.over, g.growth * ((g.before D.w s + x) / g.growth) - g.before D.w s,
      g.strandPos D.v g.growth s + 0 / g.growth)
    rw [mul_div_cancel₀ _ D.growth_pos.ne', add_sub_cancel_left, zero_div, add_zero]

/-- Every point of a long side has an image. -/
theorem exists_isImage (ht : t ∈ Set.Icc 0 (D.w d)) :
    ∃ q, D.rectangles.IsImage (d, t, 0) q := by
  have hne : g.strandList d ≠ [] := fun h => g.word_ne_nil d (by
    rw [← map_over_strandList, h, List.map_nil])
  have hsum := sum_flatMap_strandList (D := D) [d]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at hsum
  obtain ⟨A, s, B, hl, hA, hB⟩ := exists_split_of_mem_sum (fun u : g.Strands => D.w u.over) hne
    (S := g.growth * t) (mul_nonneg D.growth_pos.le ht.1)
    (by rw [hsum]; exact mul_le_mul_of_nonneg_left ht.2 D.growth_pos.le)
  obtain ⟨hs, hAs⟩ := strandList_split (D := D) hl
  obtain ⟨-, h⟩ := isImage_of_strand (D := D) (s := s)
    (x := g.growth * t - g.before D.w s) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel, mul_div_cancel_left₀ _ D.growth_pos.ne', hs] at h
  exact ⟨_, h⟩

/-- An image lies in its rectangle. -/
theorem inRect_of_isImage {q : RectPoint G} (h : D.rectangles.IsImage (d, t, 0) q) :
    D.rectangles.InRect q := by
  obtain ⟨s, hs, hmem, rfl⟩ := h
  refine ⟨hmem, ?_⟩
  show g.strandPos D.v g.growth s + 0 / g.growth ∈ Set.Icc 0 (D.v s.over)
  rw [zero_div, add_zero]
  exact ⟨D.strandPos_nonneg s, by
    linarith [D.strandPos_add_le s, div_nonneg (D.isLength_v.1 s.1).le D.growth_pos.le]⟩

/-- Turning a point round. -/
theorem related_turn {e : G.Dart} {x y : ℝ} (hx : x ∈ Set.Icc 0 (D.w e))
    (hy : y ∈ Set.Icc 0 (D.v e)) :
    D.rectangles.Related (e, x, y) (G.τ e, D.w e - x, D.v e - y) :=
  .rel _ _ (.turn e x y ⟨hx, hy⟩)

/-- Points glued along the short sides. -/
theorem related_short {e e' : G.Dart} {y y' : ℝ} (hy : y ∈ Set.Icc 0 (D.v e))
    (hy' : y' ∈ Set.Icc 0 (D.v e')) (h : D.cross.Rel (e, y) (e', y')) :
    D.rectangles.Related (e, 0, y) (e', 0, y') :=
  .rel _ _ (.short e e' y y' hy hy' h)

/-- A strand ends where a later one starts, or before it. -/
theorem before_add_le_of_lt {s u : g.Strands} (h₁ : u.1 = s.1) (h₂ : (s.2 : ℕ) < u.2) :
    g.before D.w s + D.w s.over ≤ g.before D.w u ∧
      ((s.2 : ℕ) + 1 < u.2 → g.before D.w s + D.w s.over < g.before D.w u) := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := u
  simp only at h₁ h₂ ⊢
  subst h₁
  simp only [before]
  set l := (g.word d').map D.w with hl
  have hpos : ∀ x ∈ l, 0 < x := fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact D.isLength_w.1 e
  have hstep : ∀ k (hk : k < l.length), (l.take (k + 1)).sum = (l.take k).sum + l[k] :=
    fun k hk => List.sum_take_succ l k hk
  have hmono : ∀ k m, k ≤ m → m ≤ l.length → (l.take k).sum ≤ (l.take m).sum ∧
      (k < m → (l.take k).sum < (l.take m).sum) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ => ⟨le_rfl, fun h => absurd h (_root_.lt_irrefl _)⟩
    | succ m hkm ih =>
      intro hm
      obtain ⟨h, -⟩ := ih (by omega)
      have hp := hpos _ (List.getElem_mem (h := show m < l.length by omega))
      rw [hstep m (by omega)]
      exact ⟨by linarith, fun _ => by linarith⟩
  have hi : (i : ℕ) < l.length := by simp [hl]
  have hj : (j : ℕ) ≤ l.length := by simp [hl]
  have e : (((g.word d').take i).map D.w).sum + D.w (Strand.over (⟨d', i⟩ : g.Strands)) =
      (l.take ((i : ℕ) + 1)).sum := by
    rw [hstep _ hi]
    simp only [hl, List.getElem_map, ← List.map_take]
    rfl
  rw [e, List.map_take, ← hl]
  exact ⟨(hmono _ _ h₂ hj).1, fun h => (hmono _ _ h₂ hj).2 h⟩

/-- The two images of a point where two strands of its dart meet. -/
theorem related_images {p q : RectPoint G} (hp : D.rectangles.IsImage (d, t, 0) p)
    (hq : D.rectangles.IsImage (d, t, 0) q) : D.rectangles.Related p q := by
  obtain ⟨s, hs, hsm, rfl⟩ := hp
  obtain ⟨u, hu, hum, rfl⟩ := hq
  wlog hle : (s.2 : ℕ) ≤ u.2 generalizing s u
  · exact .symm _ _ (this u hu hum s hs hsm (Nat.le_of_lt (not_le.1 hle)))
  have hus : u.1 = s.1 := hu.trans hs.symm
  rcases hle.eq_or_lt with heq | hlt
  · obtain rfl : s = u := FatMap.strand_ext hus.symm heq
    exact .refl _
  obtain ⟨h₁, h₂⟩ := before_add_le_of_lt (D := D) hus hlt
  change g.growth * t - g.before D.w s ∈ Set.Icc 0 (D.w s.over) at hsm
  change g.growth * t - g.before D.w u ∈ Set.Icc 0 (D.w u.over) at hum
  have hsucc : (u.2 : ℕ) = s.2 + 1 := by
    by_contra hne
    linarith [h₂ (by omega), hsm.2, hum.1]
  have e₁ : g.growth * t - g.before D.w s = D.w s.over := by linarith [hsm.2, hum.1]
  have e₂ : g.growth * t - g.before D.w u = 0 := by linarith [hsm.2, hum.1]
  have hjn := cross_junction D hus hsucc (y := 0) ⟨le_rfl, (D.isLength_v.1 _).le⟩
  rw [zero_div, add_zero, add_zero] at hjn
  show D.rectangles.Related (s.over, g.growth * t - g.before D.w s,
      g.strandPos D.v g.growth s + 0 / g.growth)
    (u.over, g.growth * t - g.before D.w u, g.strandPos D.v g.growth u + 0 / g.growth)
  rw [e₁, e₂, zero_div, add_zero, add_zero]
  have hv := div_nonneg (D.isLength_v.1 s.1).le D.growth_pos.le
  have hy : g.strandPos D.v g.growth s ∈ Set.Icc 0 (D.v s.over) :=
    ⟨D.strandPos_nonneg s, by linarith [D.strandPos_add_le s]⟩
  have h₃ := related_turn (D := D) (⟨(D.isLength_w.1 _).le, le_rfl⟩ : D.w s.over ∈ Set.Icc 0 _) hy
  rw [sub_self] at h₃
  refine .trans _ _ _ h₃ (related_short ?_ ?_ hjn)
  · rw [D.isLength_v.2]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · exact ⟨D.strandPos_nonneg u,
      by linarith [D.strandPos_add_le u, div_nonneg (D.isLength_v.1 u.1).le D.growth_pos.le]⟩

/-- The images of the two places of a corner of the long sides. -/
theorem related_corner {p q : RectPoint G} (hp : D.rectangles.IsImage (d, D.w d, 0) p)
    (hq : D.rectangles.IsImage (G.next d, 0, 0) q) : D.rectangles.Related p q := by
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil d)
  set s : g.Strands := ⟨d, ⟨(g.word d).length - 1, by omega⟩⟩ with hs
  have hlast : g.before D.w s + D.w s.over = g.growth * D.w d := by
    rw [← D.stretch_w d, stretch, before]
    have h := List.sum_take_succ ((g.word d).map D.w) ((g.word d).length - 1) (by simp; omega)
    rw [← List.map_take, List.getElem_map, ← List.map_take,
      List.take_of_length_le (by omega)] at h
    simp only [hs, Strand.over, Fin.getElem_fin]
    linarith
  have hv := div_nonneg (D.isLength_v.1 s.1).le D.growth_pos.le
  have hy : g.strandPos D.v g.growth s ∈ Set.Icc 0 (D.v s.over) :=
    ⟨D.strandPos_nonneg s, by linarith [D.strandPos_add_le s]⟩
  obtain ⟨-, h₁⟩ := isImage_of_strand (D := D) (s := s) (x := D.w s.over)
    ⟨(D.isLength_w.1 _).le, le_rfl⟩
  rw [hlast, mul_div_cancel_left₀ _ D.growth_pos.ne'] at h₁
  obtain ⟨-, h₂⟩ := isImage_of_strand (D := D) (s := g.first (G.next d)) (x := 0)
    ⟨le_rfl, (D.isLength_w.1 _).le⟩
  have hb : g.before D.w (g.first (G.next d)) = 0 := by
    show (((g.word _).take 0).map D.w).sum = 0
    simp
  rw [hb, add_zero, zero_div] at h₂
  refine .trans _ _ _ (related_images hp h₁) (.trans _ _ _ ?_ (related_images h₂ hq))
  have hrev : Strand.IsRev s (g.first (G.τ d)) := ⟨rfl, by
    show (g.word d).length - 1 + 0 + 1 = (g.word d).length
    omega⟩
  have hdv : D.v d ∈ Set.Icc 0 (D.v (G.τ d)) := by
    rw [D.isLength_v.2]
    exact ⟨(D.isLength_v.1 d).le, le_rfl⟩
  have hz : (0 : ℝ) ∈ Set.Icc 0 (D.v (G.next d)) := ⟨le_rfl, (D.isLength_v.1 _).le⟩
  have hcor := cross_rel_corner (D := D) (G.τ d)
  rw [D.isLength_v.2] at hcor
  have hrel := cross_rel_tailPoint (D := D) (p := (G.τ d, D.v d)) (q := (G.next d, 0)) hdv hz hcor
  have e₁ : D.tailPoint (G.τ d, D.v d) =
      (G.τ s.over, D.v s.over - g.strandPos D.v g.growth s) := by
    refine Prod.ext (g.toWalkMap.over_of_isRev hrev) ?_
    show g.strandPos D.v g.growth (g.first (G.τ d)) + D.v d / g.growth = _
    rw [D.strandPos_of_isRev hrev]
    ring
  rw [e₁, show D.tailPoint (G.next d, 0) = ((g.first (G.next d)).over,
      g.strandPos D.v g.growth (g.first (G.next d))) from
    Prod.ext rfl (by simp [tailPoint])] at hrel
  have h₃ := related_turn (D := D) (⟨(D.isLength_w.1 _).le, le_rfl⟩ : D.w s.over ∈ Set.Icc 0 _) hy
  rw [sub_self] at h₃
  refine .trans _ _ _ h₃ (related_short ?_ ?_ hrel)
  · rw [D.isLength_v.2]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · exact ⟨D.strandPos_nonneg _, by
      linarith [D.strandPos_add_le (g.first (G.next d)),
        div_nonneg (D.isLength_v.1 (g.first (G.next d)).1).le D.growth_pos.le]⟩

/-- All images of one point of the long sides are one point of the glued surface. -/
theorem related_of_isAt {b : G.Dart} {u : ℝ} {p q : G.Dart × ℝ} {P Q : RectPoint G}
    (hp : IsAt G.nextPerm D.w b u p) (hq : IsAt G.nextPerm D.w b u q)
    (hP : D.rectangles.IsImage (p.1, p.2, 0) P) (hQ : D.rectangles.IsImage (q.1, q.2, 0) Q) :
    D.rectangles.Related P Q := by
  rcases Contour.eq_or_corner_of_isAt D.isLength_w.1 hp hq with rfl | ⟨rfl, hp2⟩ | ⟨rfl, hq2⟩
  · exact related_images hP hQ
  · rw [hp2] at hP
    exact related_corner hP hQ
  · rw [hq2] at hQ
    exact .symm _ _ (related_corner hQ hP)

/-- A place along a piece of a boundary cycle. -/
theorem isAt_segment (c : G.Dart) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (D.w (G.next^[k + 1] c))) :
    IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c))
      (D.cuspPos c + ((G.boundarySegment c k).map D.w).sum + x) (G.next^[k + 1] c, x) := by
  obtain ⟨z, hz⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next c) k
  rw [nextPerm_pow_apply, ← Function.iterate_succ_apply] at hz
  refine ⟨?_, hx, z, ?_⟩
  · rw [Function.iterate_succ_apply, ← nextPerm_pow_apply, cycleBase_pow]
  · rw [sum_boundarySegment, cuspPos]
    show coord G.nextPerm D.w (G.next^[k.succ] c) + x = _
    linarith

/-- The image of a point along a piece of a boundary cycle lies in the strand at the stretched
distance. -/
theorem exists_isImage_of_split {c : G.Dart} {n : ℕ} {A B : List g.Strands} {s : g.Strands}
    (h : (G.boundarySegment c n).flatMap g.strandList = A ++ s :: B) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (D.w s.over)) :
    ∃ p : G.Dart × ℝ, IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c))
        (D.cuspPos c + ((A.map fun u => D.w u.over).sum + x) / g.growth) p ∧
      D.rectangles.IsImage (p.1, p.2, 0) (s.over, x, g.strandPos D.v g.growth s) := by
  obtain ⟨A₁, A₂, hds, hsum⟩ := flatMap_strandList_split (D := D) h
  obtain ⟨-, he, hA₁⟩ := boundarySegment_split hds
  obtain ⟨hmem, himg⟩ := isImage_of_strand (D := D) hx
  refine ⟨(s.1, (g.before D.w s + x) / g.growth), ?_, himg⟩
  have hat := isAt_segment (D := D) c A₁.length (x := (g.before D.w s + x) / g.growth)
    (he ▸ hmem)
  rw [← hA₁, ← he] at hat
  rwa [hsum, add_assoc (g.growth * _), add_div, mul_div_cancel_left₀ _ D.growth_pos.ne',
    ← add_assoc]

end FatMap.GluingData

end FatGraph

end Surface

end
