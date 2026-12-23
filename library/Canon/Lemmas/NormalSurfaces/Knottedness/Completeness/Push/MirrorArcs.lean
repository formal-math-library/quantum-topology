/-
Arcs of a pattern of an unglued complex mirrored across the unglued regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupCounts
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Arcs of mirrors

After some regions are unglued a surface may meet them in arcs that return to the edge they start
from, where across the gluing the edge lies beside a lake and is missed by the surface.  Such arcs
are mirrored into the glued region and copied on the lake beyond the edge.  The mirrored arcs are
disjoint from each other and from the old ones.

## Main definitions

* `PatternedComplex.Pattern.IsMirrorable`: the patterns that may be mirrored.
* `PatternedComplex.Pattern.IsMirrorable.arcMirror`: the arcs after mirroring.

## Main results

* `PatternedComplex.Pattern.IsMirrorable.between_arcMirror`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

section Order

variable {count : Fin C.size → ℕ} {p p' q q' : Point count}

/-- On one dart the cyclic order is that of the numbers. -/
theorem between_iff_of_dart_eq (hp : p'.1 = p.1) (hq : q.1 = p.1) :
    Between p.place p'.place q.place ↔
      p.2.1 < q.2.1 ∧ q.2.1 < p'.2.1 ∨ p'.2.1 < p.2.1 ∧ (p.2.1 < q.2.1 ∨ q.2.1 < p'.2.1) := by
  have hr : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
  rw [between_place_iff hr (hp ▸ hr) (hq ▸ hr)]
  simp only [rimPos, hp, hq]
  omega

/-- Two points of one dart are on one side of a chord that has no end there. -/
theorem between_iff_of_avoids_dart (hp : C.SameRegion p.1 p'.1) (hq : C.SameRegion p.1 q.1)
    (hqq : q'.1 = q.1) (h₁ : p.1 ≠ q.1) (h₂ : p'.1 ≠ q.1) :
    Between p.place p'.place q.place ↔ Between p.place p'.place q'.place := by
  have hr : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
  rw [between_place_iff hr hp hq, between_place_iff hr hp (hqq ▸ hq)]
  obtain ⟨hq₁, hq₂⟩ := dartDist_spec hq
  obtain ⟨hp₁, hp₂⟩ := dartDist_spec hp
  have hdp : dartDist p.1 p.1 ≠ dartDist p.1 q.1 := fun e => by
    rw [dartDist_self] at e
    rw [← e, iterate_zero_apply] at hq₂
    exact h₁ hq₂
  have hdp' : dartDist p.1 p'.1 ≠ dartDist p.1 q.1 := fun e => h₂ (by rw [← hp₂, e, hq₂])
  have key : ∀ {x y : Point count}, C.SameRegion p.1 x.1 → C.SameRegion p.1 y.1 →
      dartDist p.1 x.1 ≠ dartDist p.1 y.1 →
      (rimPos p.1 x < rimPos p.1 y ↔ dartDist p.1 x.1 < dartDist p.1 y.1) := by
    intro x y hx hy hne
    refine ⟨fun hlt => ?_, rimPos_lt_rimPos_of_dartDist_lt hx⟩
    by_contra hle
    have := rimPos_lt_rimPos_of_dartDist_lt hy (p := y) (q := x) (by omega)
    omega
  have hd : dartDist p.1 q'.1 = dartDist p.1 q.1 := congrArg _ hqq
  rw [key hr hq hdp, key hq hp (Ne.symm hdp'), 
    key hr (hqq ▸ hq) (hd ▸ hdp), key (hqq ▸ hq) hp (hd ▸ Ne.symm hdp'), hd]

/-- Points off a dart are on one side of a chord of that dart. -/
theorem between_iff_of_chord_dart (hp : p'.1 = p.1) (hq : C.SameRegion p.1 q.1)
    (hq' : C.SameRegion p.1 q'.1) (h₁ : q.1 ≠ p.1) (h₂ : q'.1 ≠ p.1) :
    Between p.place p'.place q.place ↔ Between p.place p'.place q'.place := by
  have hr : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
  rw [between_place_iff hr (hp ▸ hr) hq, between_place_iff hr (hp ▸ hr) hq']
  have key : ∀ {x : Point count}, C.SameRegion p.1 x.1 → x.1 ≠ p.1 →
      rimPos p.1 p < rimPos p.1 x ∧ rimPos p.1 p' < rimPos p.1 x := by
    intro x hx hne
    have hlt : dartDist p.1 p.1 < dartDist p.1 x.1 := by
      rw [dartDist_self, Nat.pos_iff_ne_zero]
      intro e
      have := (dartDist_spec hx).2
      rw [e, iterate_zero_apply] at this
      exact hne this.symm
    exact ⟨rimPos_lt_rimPos_of_dartDist_lt hr hlt,
      rimPos_lt_rimPos_of_dartDist_lt (hp ▸ hr) (hp ▸ hlt)⟩
  have := key hq h₁
  have := key hq' h₂
  omega

end Order

namespace Pattern

variable {W : Finset (Fin C.size)} {hW : C.IsUngluable W} (T : (C.unglue hW).Pattern)

/-- A pattern of the unglued complex meets the unglued regions only in arcs returning to their
edges, and the edges across the gluing are missed and lie beside lakes. -/
structure IsMirrorable : Prop where
  /-- The edge across the gluing is missed and beside a lake. -/
  outer : ∀ d : Fin C.size, d ∈ W → T.count d ≠ 0 →
    T.count (C.glue d) = 0 ∧ C.kind (C.flip (C.glue d)) = .lake
  /-- An arc in an unglued region returns to its edge. -/
  arc_self : ∀ p : Point T.count, p.1 ∈ W → (T.arc p).1 = p.1

/-- The numbers of points after mirroring. -/
def mirrorCount (d : Fin C.size) : ℕ :=
  T.count d + (if d ∈ W then T.count (C.glue d) else 0) +
    (if C.flip d ∈ W then T.count (C.glue (C.flip d)) else 0)

/-- A point among those after mirroring. -/
def mirrorPoint (p : Point T.count) : Point T.mirrorCount :=
  ⟨p.1, ⟨p.2.1, lt_of_lt_of_le p.2.2 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩⟩

/-- A place among those after mirroring. -/
def mirrorPlace (x : Place T.count) : Place T.mirrorCount :=
  ⟨x.1, ⟨x.2.1, lt_of_lt_of_le x.2.2
    (Nat.succ_le_succ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))⟩⟩

/-- Different old points stay different. -/
theorem mirrorPoint_injective : Injective T.mirrorPoint := fun _ _ e =>
  Point.ext_val (congrArg (fun q : Point T.mirrorCount => q.1) e)
    (congrArg (fun q : Point T.mirrorCount => q.2.1) e)

/-- The arc of an old point, carried over; new points are kept. -/
def oldArc (q : Point T.mirrorCount) : Point T.mirrorCount :=
  if h : q.2.1 < T.count q.1 then T.mirrorPoint (T.arc ⟨q.1, ⟨q.2.1, h⟩⟩) else q

/-- The arc of an old point. -/
theorem oldArc_point (p : Point T.count) :
    T.oldArc (T.mirrorPoint p) = T.mirrorPoint (T.arc p) :=
  dif_pos p.2.2

/-- The seen number of an edge from its other end. -/
theorem mirrorCount_flip (d : Fin C.size) : T.mirrorCount (C.flip d) = T.mirrorCount d := by
  have h₁ : T.count (C.flip d) = T.count d := T.count_flip d
  simp only [mirrorCount, C.flip_flip, h₁]
  omega

/-- A point seen from the other side. -/
def flipMirror : Perm (Point T.mirrorCount) :=
  reversePoint C.flip C.flip_flip T.mirrorCount_flip

namespace IsMirrorable

variable {T} (h : T.IsMirrorable)
include h

/-- An edge receiving copies on a lake is missed before. -/
theorem lake_of_copy {d : Fin C.size} (hd : C.flip d ∈ W)
    (hn : T.count (C.glue (C.flip d)) ≠ 0) :
    d ∉ W ∧ C.kind d = .lake ∧ T.count d = 0 := by
  obtain ⟨h₁, h₂⟩ := h.outer _ (hW.glue_mem _ hd) hn
  rw [C.glue_glue] at h₁ h₂
  rw [C.flip_flip] at h₂
  refine ⟨fun e => ?_, h₂, (T.count_flip d).symm.trans h₁⟩
  have := hW.kind d e
  rw [h₂] at this
  cases this

/-- An edge with points keeps its number. -/
theorem mirrorCount_of_count {d : Fin C.size} (hn : T.count d ≠ 0) :
    T.mirrorCount d = T.count d := by
  rw [mirrorCount]
  have h₁ : (if d ∈ W then T.count (C.glue d) else 0) = 0 := by
    split_ifs with hd
    · exact (h.outer d hd hn).1
    · rfl
  have h₂ : (if C.flip d ∈ W then T.count (C.glue (C.flip d)) else 0) = 0 := by
    split_ifs with hd
    · by_contra e
      exact hn (h.lake_of_copy hd e).2.2
    · rfl
  omega

/-- The number on an unglued region. -/
theorem mirrorCount_of_mem {d : Fin C.size} (hd : d ∈ W) :
    T.mirrorCount d = T.count d + T.count (C.glue d) := by
  rw [mirrorCount, if_pos hd]
  split_ifs with hf
  · by_contra e
    exact (h.lake_of_copy hf (by omega)).1 hd
  · rfl

/-- Glued regions that stay glued keep their numbers. -/
theorem mirrorCount_of_glued {d : Fin C.size} (hd : d ∉ W) (hk : C.kind d = .glued) :
    T.mirrorCount d = T.count d := by
  rw [mirrorCount, if_neg hd]
  split_ifs with hf
  · by_contra e
    have := (h.lake_of_copy hf (by omega)).2.1
    rw [hk] at this
    cases this
  · omega

/-- The seen number of an edge from the glued region. -/
theorem mirrorCount_glue (d : Fin C.size) : T.mirrorCount (C.glue d) = T.mirrorCount d := by
  by_cases hk : C.kind d = .glued
  · by_cases hd : d ∈ W
    · rw [h.mirrorCount_of_mem hd, h.mirrorCount_of_mem (hW.glue_mem d hd), C.glue_glue]
      omega
    · have hd' : C.glue d ∉ W := fun e => hd ((hW.glue_mem_iff d).1 e)
      have := T.count_glue d
      rw [glue_unglue, if_neg hd] at this
      rw [h.mirrorCount_of_glued hd hk, h.mirrorCount_of_glued hd' ((C.kind_glue d).trans hk)]
      exact this
  · rw [C.glue_eq_self hk]

/-- A point seen from the glued region. -/
def glueMirror : Perm (Point T.mirrorCount) :=
  reversePoint C.glue C.glue_glue h.mirrorCount_glue

/-- The points seen from the other side keep their edge. -/
theorem flipMirror_point (p : Point T.count) :
    T.flipMirror (T.mirrorPoint p) = T.mirrorPoint (T.flipPoint p) := by
  refine Point.ext_val (by rw [flipMirror, fst_reversePoint]; exact (T.fst_flipPoint p).symm) ?_
  rw [flipMirror, val_reversePoint _ _ (C.flip_ne _)]
  show T.mirrorCount p.1 - 1 - p.2.1 = (T.flipPoint p).2.1
  have := p.2.2
  have hc := h.mirrorCount_of_count (d := p.1) (Nat.ne_zero_of_lt p.2.2)
  rw [T.val_flipPoint]
  exact congrArg (fun n => n - 1 - p.2.1) hc

/-- Where the regions stay glued the points seen from them are the old ones. -/
theorem glueMirror_point {p : Point T.count} (hp : p.1 ∉ W) :
    h.glueMirror (T.mirrorPoint p) = T.mirrorPoint (T.gluePoint p) := by
  have hg : (C.unglue hW).glue p.1 = C.glue p.1 := if_neg hp
  by_cases hk : C.kind p.1 = .glued
  · refine Point.ext_val (by rw [glueMirror, fst_reversePoint]; exact
      ((T.fst_gluePoint p).trans hg).symm) ?_
    rw [glueMirror, val_reversePoint _ _ (p := T.mirrorPoint p) ((C.glue_ne_iff _).2 hk)]
    show T.mirrorCount p.1 - 1 - p.2.1 = (T.gluePoint p).2.1
    rw [T.val_gluePoint ((kind_unglue_of_not_mem hW hp).trans hk)]
    exact congrArg (fun n => n - 1 - p.2.1)
      (h.mirrorCount_of_count (d := p.1) (Nat.ne_zero_of_lt p.2.2))
  · rw [glueMirror, reversePoint_apply_of_eq (p := T.mirrorPoint p) (C.glue_eq_self hk),
      T.gluePoint_eq_self (by rwa [kind_unglue_of_not_mem hW hp])]

/-- Mirroring twice does nothing. -/
theorem glueMirror_glueMirror (q : Point T.mirrorCount) :
    h.glueMirror (h.glueMirror q) = q := by
  by_cases hk : C.glue q.1 = q.1
  · have e : h.glueMirror q = q := reversePoint_apply_of_eq hk
    rw [e, e]
  refine Point.ext_val (by simp only [glueMirror, fst_reversePoint, C.glue_glue]) ?_
  have h₁ : (h.glueMirror q).1 = C.glue q.1 := fst_reversePoint _ _ _ q
  have h₂ : (h.glueMirror q).2.1 = T.mirrorCount q.1 - 1 - q.2.1 := val_reversePoint _ _ hk
  have h₃ : T.mirrorCount (h.glueMirror q).1 = T.mirrorCount q.1 := by
    rw [h₁, h.mirrorCount_glue]
  refine (val_reversePoint (p := h.glueMirror q) C.glue_glue h.mirrorCount_glue
    (by rw [h₁, C.glue_glue]; exact Ne.symm hk)).trans ?_
  rw [h₂, h₃]
  have := q.2.2
  omega

omit h in
/-- Seen twice from the other side, a point is itself. -/
theorem flipMirror_flipMirror (q : Point T.mirrorCount) :
    T.flipMirror (T.flipMirror q) = q := by
  refine Point.ext_val (by simp only [flipMirror, fst_reversePoint, C.flip_flip]) ?_
  simp only [flipMirror, val_reversePoint _ _ (C.flip_ne _), fst_reversePoint, T.mirrorCount_flip]
  have := q.2.2
  omega

open Classical in
/-- The other ends of the arcs after mirroring. -/
noncomputable def arcMirror (q : Point T.mirrorCount) : Point T.mirrorCount :=
  if q.2.1 < T.count q.1 then T.oldArc q
  else if q.1 ∈ W then h.glueMirror (T.oldArc (h.glueMirror q))
  else T.flipMirror (h.glueMirror (T.oldArc (h.glueMirror (T.flipMirror q))))

/-- A mirrored point. -/
def mirrored (p : Point T.count) : Point T.mirrorCount := h.glueMirror (T.mirrorPoint p)

/-- The copy of a mirrored point on the lake. -/
def copied (p : Point T.count) : Point T.mirrorCount := T.flipMirror (h.mirrored p)

/-- The mirrored points of a point on an unglued region. -/
theorem mirrored_spec {p : Point T.count} (hp : p.1 ∈ W) :
    (h.mirrored p).1 = C.glue p.1 ∧ (h.mirrored p).2.1 = T.count p.1 - 1 - p.2.1 ∧
      T.count (h.mirrored p).1 = 0 ∧
      (h.copied p).1 = C.flip (C.glue p.1) ∧ (h.copied p).2.1 = p.2.1 ∧
      T.count (h.copied p).1 = 0 ∧ (h.copied p).1 ∉ W := by
  have hn : T.count p.1 ≠ 0 := by have := p.2.2; omega
  obtain ⟨h₁, h₂⟩ := h.outer p.1 hp hn
  have e₁ : (h.mirrored p).1 = C.glue p.1 := fst_reversePoint _ _ _ _
  have e₂ : (h.mirrored p).2.1 = T.count p.1 - 1 - p.2.1 := by
    refine (val_reversePoint (p := T.mirrorPoint p) C.glue_glue h.mirrorCount_glue
      ((C.glue_ne_iff p.1).2 (hW.kind _ hp))).trans ?_
    exact congrArg (fun n => n - 1 - p.2.1) (h.mirrorCount_of_count hn)
  have e₃ : (h.copied p).1 = C.flip (C.glue p.1) := by
    rw [copied, flipMirror, fst_reversePoint, e₁]
  have e₄ : (h.copied p).2.1 = p.2.1 := by
    rw [copied, flipMirror, val_reversePoint _ _ (C.flip_ne _)]
    have hc : T.mirrorCount (h.mirrored p).1 = T.count p.1 :=
      (congrArg T.mirrorCount e₁).trans ((h.mirrorCount_glue _).trans (h.mirrorCount_of_count hn))
    have := p.2.2
    omega
  refine ⟨e₁, e₂, by rw [e₁, h₁], e₃, e₄, ?_, fun e => ?_⟩
  · rw [e₃]
    exact (T.count_flip _).trans h₁
  · rw [e₃] at e
    have := hW.kind _ e
    rw [h₂] at this
    cases this

/-- Every new point is a mirrored one or a copy. -/
theorem eq_cases (q : Point T.mirrorCount) :
    (∃ p, q = T.mirrorPoint p) ∨ (∃ p, p.1 ∈ W ∧ q = h.mirrored p) ∨
      ∃ p, p.1 ∈ W ∧ q = h.copied p := by
  by_cases hq : q.2.1 < T.count q.1
  · exact .inl ⟨⟨q.1, ⟨q.2.1, hq⟩⟩, Point.ext_val rfl rfl⟩
  have hq' : q.2.1 < T.mirrorCount q.1 := q.2.2
  have hn : T.count q.1 = 0 := by
    by_contra e
    have := h.mirrorCount_of_count e
    omega
  have pull : ∀ q : Point T.mirrorCount, q.1 ∈ W → T.count q.1 = 0 →
      ∃ p : Point T.count, p.1 ∈ W ∧ q = h.mirrored p := by
    intro q hd hn
    have h₁ : (h.glueMirror q).1 = C.glue q.1 := fst_reversePoint _ _ _ q
    have hlt := (h.glueMirror q).2.2
    replace hlt : (h.glueMirror q).2.1 < T.count (C.glue q.1) := lt_of_lt_of_eq hlt <| by
      refine ((congrArg T.mirrorCount h₁).trans (h.mirrorCount_of_mem (hW.glue_mem _ hd))).trans ?_
      simp only [C.glue_glue, hn, Nat.add_zero]
    refine ⟨⟨C.glue q.1, ⟨(h.glueMirror q).2.1, hlt⟩⟩, hW.glue_mem _ hd, ?_⟩
    rw [mirrored, show T.mirrorPoint ⟨C.glue q.1, ⟨(h.glueMirror q).2.1, hlt⟩⟩ = h.glueMirror q from
      Point.ext_val h₁.symm rfl, h.glueMirror_glueMirror]
  by_cases hd : q.1 ∈ W
  · exact .inr (.inl (pull q hd hn))
  refine .inr (.inr ?_)
  have h₁ : (T.flipMirror q).1 = C.flip q.1 := fst_reversePoint _ _ _ q
  have hf : C.flip q.1 ∈ W := by
    by_contra e
    have hz : T.mirrorCount q.1 = 0 := by
      unfold Pattern.mirrorCount
      simp only [if_neg hd, if_neg e, hn]
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq hq' hz)
  obtain ⟨p, hp, e⟩ := pull (T.flipMirror q) (h₁ ▸ hf) (by
    rw [h₁]; exact (T.count_flip _).trans hn)
  exact ⟨p, hp, by rw [copied, ← e, flipMirror_flipMirror]⟩

/-- The arcs after mirroring at old, mirrored and copied points. -/
theorem arcMirror_point (p : Point T.count) :
    h.arcMirror (T.mirrorPoint p) = T.mirrorPoint (T.arc p) := by
  exact (if_pos p.2.2).trans (T.oldArc_point p)

/-- The arcs at mirrored points. -/
theorem arcMirror_mirrored {p : Point T.count} (hp : p.1 ∈ W) :
    h.arcMirror (h.mirrored p) = h.mirrored (T.arc p) := by
  obtain ⟨e₁, -, e₃, -⟩ := h.mirrored_spec hp
  rw [arcMirror, if_neg (by rw [e₃]; exact Nat.not_lt_zero _),
    if_pos (e₁ ▸ hW.glue_mem _ hp), mirrored, h.glueMirror_glueMirror, T.oldArc_point]
  rfl

/-- The arcs at copies. -/
theorem arcMirror_copied {p : Point T.count} (hp : p.1 ∈ W) :
    h.arcMirror (h.copied p) = h.copied (T.arc p) := by
  obtain ⟨-, -, -, -, -, e₃, e₄⟩ := h.mirrored_spec hp
  rw [arcMirror, if_neg (by rw [e₃]; exact Nat.not_lt_zero _), if_neg e₄, copied,
    flipMirror_flipMirror, mirrored, h.glueMirror_glueMirror, T.oldArc_point]
  rfl

/-- An arc at an unglued region stays there. -/
theorem arc_mem {p : Point T.count} (hp : p.1 ∈ W) : (T.arc p).1 ∈ W := by
  rw [h.arc_self p hp]
  exact hp

/-- The arcs after mirroring go both ways. -/
theorem involutive_arcMirror : Involutive h.arcMirror := fun q => by
  rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [h.arcMirror_point, h.arcMirror_point, T.arc_arc]
  · rw [h.arcMirror_mirrored hp, h.arcMirror_mirrored (h.arc_mem hp), T.arc_arc]
  · rw [h.arcMirror_copied hp, h.arcMirror_copied (h.arc_mem hp), T.arc_arc]

/-- An arc at a new point returns to its edge. -/
theorem fst_arcMirror {q : Point T.mirrorCount} (hq : T.count q.1 = 0) :
    (h.arcMirror q).1 = q.1 := by
  rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact absurd (lt_of_lt_of_eq p.2.2 hq) (Nat.not_lt_zero _)
  · rw [h.arcMirror_mirrored hp, (h.mirrored_spec (h.arc_mem hp)).1, (h.mirrored_spec hp).1,
      h.arc_self p hp]
  · rw [h.arcMirror_copied hp, (h.mirrored_spec (h.arc_mem hp)).2.2.2.1,
      (h.mirrored_spec hp).2.2.2.1, h.arc_self p hp]

/-- On an edge with points all points are old. -/
theorem exists_point {q : Point T.mirrorCount} (hq : T.count q.1 ≠ 0) :
    ∃ p, T.mirrorPoint p = q :=
  ⟨⟨q.1, ⟨q.2.1, h.mirrorCount_of_count hq ▸ q.2.2⟩⟩, Point.ext_val rfl rfl⟩

omit h in
/-- Old points keep their cyclic order. -/
theorem between_point {p p' q : Point T.count} (hp : C.SameRegion p.1 p'.1)
    (hq : C.SameRegion p.1 q.1) :
    Between (T.mirrorPoint p).place (T.mirrorPoint p').place (T.mirrorPoint q).place ↔
      Between p.place p'.place q.place := by
  have hr : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
  have key : ∀ {x y : Point T.count}, C.SameRegion p.1 x.1 → C.SameRegion p.1 y.1 →
      (rimPos p.1 (T.mirrorPoint x) < rimPos p.1 (T.mirrorPoint y) ↔
        rimPos (C := C.unglue hW) p.1 x < rimPos (C := C.unglue hW) p.1 y) := by
    intro x y hx hy
    obtain ⟨-, ex⟩ := dartDist_spec hx
    obtain ⟨-, ey⟩ := dartDist_spec hy
    have hxi := x.2.2
    have hyi := y.2.2
    have hxl : x.2.1 + 1 ≤ T.mirrorCount x.1 := (T.mirrorPoint x).2.2
    have hyl : y.2.1 + 1 ≤ T.mirrorCount y.1 := (T.mirrorPoint y).2.2
    show rimOffset T.mirrorCount p.1 (dartDist p.1 x.1) + (x.2.1 + 1) <
        rimOffset T.mirrorCount p.1 (dartDist p.1 y.1) + (y.2.1 + 1) ↔
      rimOffset (C := C.unglue hW) T.count p.1 (dartDist (C := C.unglue hW) p.1 x.1) + (x.2.1 + 1) <
        rimOffset (C := C.unglue hW) T.count p.1 (dartDist (C := C.unglue hW) p.1 y.1) + (y.2.1 + 1)
    exact (rimOffset_add_lt_iff (count := T.mirrorCount)
      (hxl.trans_eq (congrArg T.mirrorCount ex.symm))
      (hyl.trans_eq (congrArg T.mirrorCount ey.symm))).trans
      (rimOffset_add_lt_iff (C := C.unglue hW)
        (le_of_le_of_eq (Nat.succ_le_of_lt hxi) (congrArg T.count ex.symm))
        (le_of_le_of_eq (Nat.succ_le_of_lt hyi) (congrArg T.count ey.symm))).symm
  refine (between_place_iff (d := p.1) (p := T.mirrorPoint p) (q := T.mirrorPoint p')
      (r := T.mirrorPoint q) hr hp hq).trans (Iff.trans ?_
    (between_place_iff (C := C.unglue hW) (d := p.1) (p := p) (q := p') (r := q) hr hp hq).symm)
  rw [key hr hq, key hq hp, key hp hr]

/-- The arcs after mirroring are disjoint. -/
theorem between_arcMirror (p q : Point T.mirrorCount)
    (hb : Between p.place (h.arcMirror p).place q.place) :
    Between p.place (h.arcMirror p).place (h.arcMirror q).place := by
  have hreg : C.SameRegion p.1 q.1 := hb.sameRegion
  by_cases hp : T.count p.1 = 0
  · have hp' := h.fst_arcMirror hp
    by_cases hq : q.1 = p.1
    · have hq' : (h.arcMirror q).1 = p.1 := (h.fst_arcMirror (hq ▸ hp)).trans hq
      rw [between_iff_of_dart_eq hp' hq] at hb
      rw [between_iff_of_dart_eq hp' hq']
      rcases h.eq_cases p with ⟨u, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact absurd (lt_of_lt_of_eq u.2.2 hp) (Nat.not_lt_zero _)
      · obtain ⟨e₁, e₂, -⟩ := h.mirrored_spec hu
        rcases h.eq_cases q with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact absurd (lt_of_lt_of_eq v.2.2 ((congrArg T.count hq).trans hp))
            (Nat.not_lt_zero _)
        · have hvu : v.1 = u.1 := C.glue.injective
            (((h.mirrored_spec hv).1.symm.trans hq).trans e₁)
          rw [h.arcMirror_mirrored hu, (h.mirrored_spec (h.arc_mem hu)).2.1, e₂,
            (h.mirrored_spec hv).2.1] at hb
          rw [h.arcMirror_mirrored hu, h.arcMirror_mirrored hv,
            (h.mirrored_spec (h.arc_mem hu)).2.1, (h.mirrored_spec (h.arc_mem hv)).2.1, e₂]
          have hau : (T.arc u).1 = u.1 := h.arc_self u hu
          have hav : (T.arc v).1 = u.1 := (h.arc_self v hv).trans hvu
          have h₀ := T.between_arc u (T.arc v)
          rw [between_iff_of_dart_eq hau hav, between_iff_of_dart_eq hau (by
            rw [T.arc_arc]; exact hvu), T.arc_arc] at h₀
          have := (T.arc u).2.2
          have := (T.arc v).2.2
          have := u.2.2
          have := v.2.2
          have := congrArg T.count hau
          have := congrArg T.count hav
          have := congrArg T.count hvu
          have : (T.arc v).2.1 ≠ (T.arc u).2.1 := fun e => by
            have := congrArg (fun z : Point T.count => z.2.1)
              (T.arc.injective (Point.ext_val (hav.trans hau.symm) e))
            omega
          have : (T.arc v).2.1 ≠ u.2.1 := fun e => by
            have e' : T.arc v = u := Point.ext_val hav e
            have : v.2.1 = (T.arc u).2.1 := by rw [← e', T.arc_arc]
            omega
          omega
        · exfalso
          have e := (((h.mirrored_spec hv).2.2.2.1.symm.trans hq).trans e₁)
          exact (h.mirrored_spec hv).2.2.2.2.2.2 (by rw [hq, e₁]; exact hW.glue_mem _ hu)
      · obtain ⟨-, -, -, e₁, e₂, -, e₅⟩ := h.mirrored_spec hu
        rcases h.eq_cases q with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact absurd (lt_of_lt_of_eq v.2.2 ((congrArg T.count hq).trans hp))
            (Nat.not_lt_zero _)
        · exact absurd (hW.glue_mem _ hv) (by
            rw [← (h.mirrored_spec hv).1, hq]
            exact e₅)
        · have hvu : v.1 = u.1 := C.glue.injective (C.flip.injective
            (((h.mirrored_spec hv).2.2.2.1.symm.trans hq).trans e₁))
          rw [h.arcMirror_copied hu, (h.mirrored_spec (h.arc_mem hu)).2.2.2.2.1, e₂,
            (h.mirrored_spec hv).2.2.2.2.1] at hb
          rw [h.arcMirror_copied hu, h.arcMirror_copied hv,
            (h.mirrored_spec (h.arc_mem hu)).2.2.2.2.1, (h.mirrored_spec (h.arc_mem hv)).2.2.2.2.1,
            e₂]
          have hau : (T.arc u).1 = u.1 := h.arc_self u hu
          have h₀ := T.between_arc u v
          rw [between_iff_of_dart_eq hau hvu,
            between_iff_of_dart_eq hau ((h.arc_self v hv).trans hvu)] at h₀
          exact h₀ hb
    · have hq' : (h.arcMirror q).1 ≠ p.1 := fun e => by
        have hz : T.count (h.arcMirror q).1 = 0 := (congrArg T.count e).trans hp
        have := h.fst_arcMirror hz
        rw [h.involutive_arcMirror q] at this
        exact hq (this.trans e)
      refine (between_iff_of_chord_dart hp' hreg ?_ hq hq').1 hb
      by_cases hqn : T.count q.1 = 0
      · rw [h.fst_arcMirror hqn]
        exact hreg
      · obtain ⟨v, rfl⟩ := h.exists_point hqn
        rw [h.arcMirror_point]
        exact hreg.trans (T.sameRegion_arc v)
  · obtain ⟨u, rfl⟩ := h.exists_point hp
    have hu : C.SameRegion u.1 (T.arc u).1 := T.sameRegion_arc u
    rw [h.arcMirror_point] at hb ⊢
    by_cases hqn : T.count q.1 = 0
    · have hne : ∀ w : Point T.count, (T.mirrorPoint w).1 ≠ q.1 := fun w e => by
        have : T.count w.1 = 0 := (congrArg T.count e).trans hqn
        have := w.2.2
        omega
      exact (between_iff_of_avoids_dart (p := T.mirrorPoint u) (p' := T.mirrorPoint (T.arc u))
        hu hreg (h.fst_arcMirror hqn) (hne u) (hne (T.arc u))).1 hb
    · obtain ⟨v, rfl⟩ := h.exists_point hqn
      rw [h.arcMirror_point]
      rw [between_point hu hreg] at hb
      rw [between_point hu (hreg.trans (T.sameRegion_arc v))]
      exact T.between_arc u v hb

end IsMirrorable

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
