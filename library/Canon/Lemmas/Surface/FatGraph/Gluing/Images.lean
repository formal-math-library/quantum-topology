/-
Images of the points of the rectangles under the stretched map.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Classes
import Canon.Lemmas.Surface.FatGraph.Gluing.IterImage

/-!
# Images of rectangle points

Every point of a rectangle has an image, every one is an image, and the images of glued points
are glued.

These are auxiliary results for the proof of the classification of mapping classes.

* `Surface.FatGraph.FatMap.Rectangles.exists_isImage`, `exists_preimage`: both kinds of points.
* `Surface.FatGraph.FatMap.Folding.related_image`: the images of glued points are glued.
-/

noncomputable section

open Set Finset

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

namespace Rectangles

variable (R : g.Rectangles)

/-- The next strand starts where a strand ends. -/
theorem before_succ {s t : g.Strands} (h : t.1 = s.1) (h' : (t.2 : ℕ) = s.2 + 1) :
    g.before R.len t = g.before R.len s + R.len s.over := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at h h'
  subst h
  simp only [before, h']
  rw [List.take_succ_eq_append_getElem i.isLt, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  rfl

/-- Every point of a rectangle has an image. -/
theorem exists_isImage {p : RectPoint G} (hp : R.InRect p) : ∃ q, R.IsImage p q := by
  classical
  obtain ⟨⟨h0, h1⟩, -⟩ := hp
  have hr := R.r_pos
  set A := univ.filter fun i : Fin (g.word p.1).length =>
    g.before R.len ⟨p.1, i⟩ ≤ R.r * p.2.1
  have hA : A.Nonempty := ⟨(g.first p.1).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    change g.before R.len (g.first p.1) ≤ _
    rw [R.before_first]
    positivity⟩⟩
  set i := A.max' hA
  have hi : g.before R.len ⟨p.1, i⟩ ≤ R.r * p.2.1 :=
    (Finset.mem_filter.1 (A.max'_mem hA)).2
  refine ⟨_, ⟨p.1, i⟩, rfl, ⟨by linarith, ?_⟩, rfl⟩
  by_cases hnext : (i : ℕ) + 1 < (g.word p.1).length
  · by_contra hlt
    set j : Fin (g.word p.1).length := ⟨i + 1, hnext⟩
    have hj : j ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [R.before_succ (s := ⟨p.1, i⟩) (t := ⟨p.1, j⟩) rfl rfl]
      linarith [not_le.1 hlt]⟩
    have := A.le_max' j hj
    change (i : ℕ) + 1 ≤ i at this
    omega
  · have e : g.before R.len ⟨p.1, i⟩ + R.len (Strand.over (⟨p.1, i⟩ : g.Strands)) =
        R.r * R.len p.1 := by
      obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev (⟨p.1, i⟩ : g.Strands)
      have h2 : (t.2 : ℕ) = 0 := by
        have := ht.2
        simp only at this
        have := i.isLt
        omega
      have h3 : t = g.first t.1 := Sigma.ext rfl (heq_of_eq (Fin.ext h2))
      linarith [R.before_rev ht, (h3 ▸ R.before_first t.1 : g.before R.len t = 0)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]

/-- Images lie in the rectangles. -/
theorem inRect_of_isImage {p q : RectPoint G} (hp : R.InRect p) (h : R.IsImage p q) :
    R.InRect q := by
  obtain ⟨s, hs, hx, rfl⟩ := h
  obtain ⟨-, h0, h1⟩ := hp
  rw [← hs] at h1
  exact ⟨hx, add_nonneg (R.widthBefore_nonneg s) (div_nonneg h0 R.r_pos.le),
    le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right h1 R.r_pos.le))
      (R.widthBefore_add_le s)⟩

/-- The image of the turned point is the turned image. -/
theorem isImage_turnPt {p q : RectPoint G} (h : R.IsImage p q) :
    R.IsImage (R.turnPt p) (R.turnPt q) := by
  obtain ⟨s, hs, hx, rfl⟩ := h
  obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev s
  have ho : t.over = G.τ s.over := g.toWalkMap.over_of_isRev ht
  have hb := R.before_rev ht
  have hw := R.widthBefore_rev ht
  rw [hs] at hb hw
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [ht.1, hs]
    rfl
  · simp only [turnPt, ho, R.isLength_len.2, Set.mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  · have := R.r_pos
    simp only [turnPt, ho, Prod.mk.injEq, true_and]
    refine ⟨by linarith, ?_⟩
    field_simp at hw ⊢
    linarith

/-- The image of a point of a short side. -/
theorem isImage_shortPt (a : G.Dart × ℝ) :
    R.IsImage (shortPt a) (shortPt (R.tailImage a)) := by
  refine ⟨g.first a.1, rfl, ?_, ?_⟩
  · simp [shortPt, R.before_first, (R.isLength_len.1 _).le]
  · simp [shortPt, tailImage, R.before_first]

/-- The place of a lower strand is before that of a higher one. -/
theorem widthBefore_add_le_of_lt {s u : g.Strands} (h : g.lt s u) :
    g.widthBefore R.wid R.r s + R.wid s.1 / R.r ≤ g.widthBefore R.wid R.r u := by
  classical
  rw [widthBefore, widthBefore, ← add_div]
  refine div_le_div_of_nonneg_right ?_ R.r_pos.le
  rw [add_comm, ← sum_insert (f := fun t : g.Strands => R.wid t.1) (s :=
      univ.filter fun t => g.lt t s)
    (by simp [g.lt_irrefl s] : s ∉ univ.filter fun t => g.lt t s)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => (R.isLength_wid.1 _).le
  intro t ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, g.lt_trans _ _ _ (Finset.mem_filter.1 ht).2 h⟩

/-- The shrunk strands fill their rectangle. -/
theorem exists_strand_at (e : G.Dart) {y : ℝ} (hy : y ∈ Set.Icc 0 (R.wid e)) :
    ∃ s : g.Strands, s.over = e ∧ g.widthBefore R.wid R.r s ≤ y ∧
      y ≤ g.widthBefore R.wid R.r s + R.wid s.1 / R.r := by
  classical
  set F := univ.filter fun s : g.Strands => s.over = e
  have hF : F.Nonempty := by
    by_contra h
    have := R.sum_over e
    rw [show (univ.filter fun s : g.Strands => s.over = e) = ∅ from
      Finset.not_nonempty_iff_eq_empty.1 h, sum_empty] at this
    exact (mul_pos R.r_pos (R.isLength_wid.1 e)).ne this
  have hmin : ∀ (U : Finset g.Strands), U.Nonempty → (∀ u ∈ U, u.over = e) →
      ∃ s ∈ U, ∀ t ∈ U, ¬ g.lt t s := by
    intro U hU hUe
    obtain ⟨s, hs, hmin⟩ := exists_min_image U (g.widthBefore R.wid R.r) hU
    refine ⟨s, hs, fun t ht hlt => ?_⟩
    linarith [hmin t ht, R.widthBefore_add_le_of_lt hlt,
      div_pos (R.isLength_wid.1 t.1) R.r_pos]
  set A := F.filter fun s => g.widthBefore R.wid R.r s ≤ y
  have hA : A.Nonempty := by
    obtain ⟨s, hs, hm⟩ := hmin F hF fun u hu => (Finset.mem_filter.1 hu).2
    refine ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩⟩
    rw [widthBefore, sum_eq_zero, zero_div]
    · exact hy.1
    · intro t ht
      have hlt := (Finset.mem_filter.1 ht).2
      exact absurd hlt (hm t (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (g.lt_over _ _ hlt).trans (Finset.mem_filter.1 hs).2⟩))
  obtain ⟨s, hs, hmax⟩ := exists_max_image A (g.widthBefore R.wid R.r) hA
  obtain ⟨hsF, hsy⟩ := Finset.mem_filter.1 hs
  have hse := (Finset.mem_filter.1 hsF).2
  refine ⟨s, hse, hsy, not_lt.1 fun hlt => ?_⟩
  set U := univ.filter fun u => g.lt s u
  by_cases hU : U.Nonempty
  · obtain ⟨u, hu, hm⟩ := hmin U hU fun u hu =>
      (g.lt_over _ _ (Finset.mem_filter.1 hu).2).symm.trans hse
    have hsu := (Finset.mem_filter.1 hu).2
    have e1 : g.widthBefore R.wid R.r u =
        g.widthBefore R.wid R.r s + R.wid s.1 / R.r := by
      rw [widthBefore, widthBefore, ← add_div, add_comm _ (R.wid s.1),
        ← sum_insert (f := fun t : g.Strands => R.wid t.1)
          (s := univ.filter fun t => g.lt t s) (by simp [g.lt_irrefl s] : s ∉ univ.filter
              fun t => g.lt t s)]
      congr 1
      refine sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun htu => ?_, ?_⟩
      · rcases eq_or_ne t s with ht | ht
        · exact Or.inl ht
        · refine (g.lt_total t s ((g.lt_over _ _ htu).trans (g.lt_over _ _ hsu).symm) ht).elim
            Or.inr fun h => absurd htu (hm t (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      · rintro (rfl | h)
        exacts [hsu, g.lt_trans _ _ _ h hsu]
    have := hmax u (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (g.lt_over _ _ hsu).symm.trans hse⟩, by linarith⟩)
    linarith [div_pos (R.isLength_wid.1 s.1) R.r_pos]
  · obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev s
    have ht0 : g.widthBefore R.wid R.r t = 0 := by
      rw [widthBefore, sum_eq_zero, zero_div]
      intro v hv
      obtain ⟨v', hv'⟩ := g.toWalkMap.exists_isRev v
      refine absurd ⟨v', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩ hU
      exact g.lt_rev _ _ _ _ hv' (g.toWalkMap.isRev_symm ht) (Finset.mem_filter.1 hv).2
    have hw := R.widthBefore_rev ht
    rw [hse] at hw
    linarith [hy.2]

/-- Two shrunk strands over one dart overlap in their sides at most. -/
theorem strand_eq_of_mem {s u : g.Strands} (ho : s.over = u.over) {y : ℝ}
    (hs : y ∈ Set.Ioo (g.widthBefore R.wid R.r s)
      (g.widthBefore R.wid R.r s + R.wid s.1 / R.r))
    (hu : g.widthBefore R.wid R.r u ≤ y ∧ y ≤ g.widthBefore R.wid R.r u + R.wid u.1 / R.r) :
    u = s := by
  by_contra hne
  rcases g.lt_total s u ho (Ne.symm hne) with h | h <;>
    have := R.widthBefore_add_le_of_lt h <;> linarith [hs.1, hs.2, hu.1, hu.2]

/-- Every point of a rectangle is an image. -/
theorem exists_preimage {q : RectPoint G} (hq : R.InRect q) :
    ∃ p, R.InRect p ∧ R.IsImage p q := by
  obtain ⟨⟨h0, h1⟩, hy⟩ := hq
  obtain ⟨s, hs, hy0, hy1⟩ := R.exists_strand_at q.1 hy
  have hr := R.r_pos
  rw [← hs] at h1
  refine ⟨(s.1, (g.before R.len s + q.2.1) / R.r,
    (q.2.2 - g.widthBefore R.wid R.r s) * R.r), ⟨⟨div_nonneg ?_ hr.le, ?_⟩, ?_, ?_⟩,
    s, rfl, ?_, ?_⟩
  · linarith [R.before_nonneg s]
  · simp only
    rw [div_le_iff₀ hr]
    nlinarith [R.before_add_len_le_mul s]
  · exact mul_nonneg (by linarith) hr.le
  · simp only
    rw [← le_div_iff₀ hr]
    linarith
  · simp only
    rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel_left]
    exact ⟨h0, h1⟩
  · simp only
    rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel_left, mul_div_cancel_right₀ _ hr.ne',
      add_sub_cancel, hs]

/-- A point is the image of finitely many. -/
theorem finite_preimage (q : RectPoint G) : {p | R.IsImage p q}.Finite := by
  refine (Set.finite_range fun s : g.Strands => ((s.1, (g.before R.len s + q.2.1) / R.r,
    (q.2.2 - g.widthBefore R.wid R.r s) * R.r) : RectPoint G)).subset ?_
  rintro ⟨d, x, y⟩ ⟨s, hs, -, rfl⟩
  simp only at hs
  refine ⟨s, ?_⟩
  have := R.r_pos.ne'
  simp only [hs, add_sub_cancel, add_sub_cancel_left]
  field_simp

end Rectangles

namespace Folding

open Rectangles

variable (R : g.Folding)

/-- The images of one point are glued. -/
theorem related_of_isImage {p q q' : RectPoint G} (hp : R.InRect p) (h : R.IsImage p q)
    (h' : R.IsImage p q') : R.Related q q' := by
  obtain ⟨s, hs, hx, rfl⟩ := h
  obtain ⟨t, ht, hx', rfl⟩ := h'
  wlog hle : (s.2 : ℕ) ≤ t.2 generalizing s t
  · exact .symm _ _ (this t ht hx' s hs hx (le_of_not_ge hle))
  rcases hle.eq_or_lt with e | e
  · obtain rfl : s = t := by
      obtain ⟨d, i⟩ := s
      obtain ⟨d', j⟩ := t
      simp only at hs ht e
      subst hs
      subst ht
      rw [Fin.ext e]
    exact .refl _
  have hts : t.1 = s.1 := ht.trans hs.symm
  have h1 := R.before_add_len_le hts.symm e
  have hsucc : (t.2 : ℕ) = s.2 + 1 := by
    by_contra hne
    have hj : (s.2 : ℕ) + 1 < t.2 := by omega
    have hlen : (t.2 : ℕ) < (g.word s.1).length := hts ▸ t.2.isLt
    set u : g.Strands := ⟨s.1, ⟨s.2 + 1, by omega⟩⟩
    have := R.before_add_len_le (s := u) (t := t) hts.symm hj
    have := R.before_succ (s := s) (t := u) rfl rfl
    have := R.isLength_len.1 u.over
    linarith [hx.2, hx'.1]
  obtain ⟨-, h0, hy⟩ := hp
  rw [← hs] at hy
  have hX : R.r * p.2.1 - g.before R.len s = R.len s.over := by
    linarith [hx.2, hx'.1, R.before_succ hts hsucc]
  have hX' : R.r * p.2.1 - g.before R.len t = 0 := by
    linarith [hx.2, hx'.1, R.before_succ hts hsucc]
  have hj := R.junction s t hts hsucc p.2.2 ⟨h0, hy⟩
  have hq : R.InRect (s.over, R.len s.over, g.widthBefore R.wid R.r s + p.2.2 / R.r) :=
    ⟨⟨(R.isLength_len.1 _).le, le_rfl⟩,
      add_nonneg (R.widthBefore_nonneg s) (div_nonneg h0 R.r_pos.le),
      le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right hy R.r_pos.le))
        (R.widthBefore_add_le s)⟩
  rw [hX, hX']
  refine .trans _ _ _ (.rel _ _ (Glued.turn _ _ _ hq)) ?_
  rw [sub_self]
  refine .rel _ _ (Glued.short _ _ _ _ ?_ ?_ hj)
  · simp only [R.isLength_wid.2, Set.mem_Icc]
    constructor <;> linarith [hq.2.1, hq.2.2]
  · have hy' : p.2.2 / R.r ≤ R.wid t.1 / R.r := by
      rw [hts]
      exact div_le_div_of_nonneg_right hy R.r_pos.le
    exact ⟨add_nonneg (R.widthBefore_nonneg t) (div_nonneg h0 R.r_pos.le),
      by linarith [R.widthBefore_add_le t]⟩

/-- **The images of glued points are glued.** -/
theorem related_image {p p' q q' : RectPoint G} (hp : R.InRect p) (h : R.Related p p')
    (hq : R.IsImage p q) (hq' : R.IsImage p' q') : R.Related q q' := by
  have key : (R.InRect p ↔ R.InRect p') ∧ ∀ q q', R.InRect p → R.IsImage p q →
      R.IsImage p' q' → R.Related q q' := by
    clear hp hq hq'
    induction h with
    | rel a b hab =>
      cases hab with
      | turn d x y hin =>
        refine ⟨⟨fun _ => R.inRect_turnPt hin, fun _ => hin⟩, fun q q' ha hq hq' => ?_⟩
        refine .trans _ _ _ (.rel _ _ (Glued.turn _ _ _ (R.inRect_of_isImage ha hq))) ?_
        exact R.related_of_isImage (R.inRect_turnPt ha) (R.isImage_turnPt hq) hq'
      | short d d' t t' ht ht' hr =>
        have h1 : R.InRect (shortPt (d, t)) := inRect_shortPt (p := (d, t)) ht
        have h2 : R.InRect (shortPt (d', t')) := inRect_shortPt (p := (d', t')) ht'
        refine ⟨⟨fun _ => h2, fun _ => h1⟩, fun q q' _ hq hq' => ?_⟩
        refine .trans _ _ _ (R.related_of_isImage h1 hq (R.isImage_shortPt (d, t)))
          (.trans _ _ _ ?_ (R.related_of_isImage h2 (R.isImage_shortPt (d', t')) hq'))
        exact .rel _ _ (Glued.short _ _ _ _ (R.tailImage_mem (p := (d, t)) ht)
          (R.tailImage_mem (p := (d', t')) ht') (R.cross_invariant d d' t ht t' ht' hr))
      | long d d' t t' ht ht' hr =>
        refine ⟨⟨fun _ => inRect_longPt (p := (d', t')) ht',
          fun _ => inRect_longPt (p := (d, t)) ht⟩, fun q q' _ hq hq' => ?_⟩
        exact R.along_invariant d d' t ht t' ht' hr q q' hq hq'
    | refl a => exact ⟨Iff.rfl, fun q q' ha hq hq' => R.related_of_isImage ha hq hq'⟩
    | symm a b _ ih =>
      exact ⟨ih.1.symm, fun q q' hb hq hq' => .symm _ _ (ih.2 q' q (ih.1.2 hb) hq' hq)⟩
    | trans a b c _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun q q' ha hq hq' => ?_⟩
      obtain ⟨m, hm⟩ := R.exists_isImage (ih.1.1 ha)
      exact .trans _ _ _ (ih.2 q m ha hq hm) (ih'.2 m q' (ih.1.1 ha) hm hq')
  exact key.2 q q' hp hq hq'

end Folding

end FatMap

end FatGraph

end Surface

end
