/-
The two sides of a surface at the vertices of its cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# The sides of a surface at the vertices of the cut

Every vertex of a complex cut along a cooriented surface is an old one or lies at a point on one
side of the surface.  So the side is a label of the darts of the cut by their tails, equal on each
vertex.

## Main definitions

* `Pattern.sideLabel`: the side at the tail of a dart of the cut.

## Main results

* `Pattern.sideLabel_eq_of_vertexSetoid`: it belongs to the vertices.
* `Pattern.sideLabel_rim`: an even edge of a receiving region.
* `Pattern.exists_sideLabel_of_productDarts`: a side of a coherent parallel cell.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {t : Point P.count → Bool}

/-- The side of the surface at the tail of a dart of the cut, none at an old vertex. -/
def sideLabel (t : Point P.count → Bool) : P.CutDart → Option Bool
  | .seg x => if h : x.2.1 = 0 then none else some (!t ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩)
  | .along r => some (t r)
  | .beside r => some (t r)

/-- The side at the tail of the segment after a point. -/
theorem sideLabel_seg_place (r : Point P.count) : sideLabel t (.seg r.place) = some (!t r) := by
  have h : ¬ r.place.2.1 = 0 := by simp [Point.place]
  simp only [sideLabel, dif_neg h]
  exact congrArg (fun p => some (!t p)) (Point.ext_val rfl (by simp [Point.place]))

/-- An old vertex has no side. -/
theorem sideLabel_seg_of_zero {x : Place P.count} (h : x.2.1 = 0) :
    sideLabel t (.seg x) = none := by
  simp [sideLabel, h]

/-- A segment at the start of an edge is followed by one when it runs the whole edge. -/
theorem sideLabel_cutNext_of_last {x : Place P.count} (h : x.2.1 = P.count x.1) :
    sideLabel t (P.cutNext (.seg x)) = none := by
  rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) h rfl rfl]
  exact sideLabel_seg_of_zero rfl

/-- The side is kept round the tail of a dart. -/
theorem sideLabel_cutFlip_next (ht : P.IsCoorientation t) (u : P.CutDart) :
    sideLabel t (P.cutNext (P.cutFlip u)) = sideLabel t u := by
  rcases u with x | r | r
  · rcases eq_zero_or_exists_place x with hx | ⟨r, rfl⟩
    · rw [cutFlip, sideLabel_cutNext_of_last (by simp [hx, P.count_flip])]
      exact (sideLabel_seg_of_zero hx).symm
    · rw [cutFlip, P.cutNext_seg_eq_along (q := P.flipPoint r) (by simp [Point.place]) (by
        have := r.2.2
        simp only [Point.place, Fin.val_succ, val_flipPoint]
        omega), sideLabel_seg_place]
      simp only [sideLabel, ht.flip]
  · simp only [cutFlip, cutNext, sideLabel, ht.arc, ht.flip, Bool.not_not]
  · simp only [cutFlip, cutNext]
    rw [sideLabel_seg_place]
    simp only [sideLabel, ht.arc, Bool.not_not]

/-- The side is kept across a glued region. -/
theorem sideLabel_cutGlue_next (ht : P.IsCoorientation t) {u : P.CutDart}
    (hu : P.cutKind u = .glued) : sideLabel t (P.cutNext (P.cutGlue u)) = sideLabel t u := by
  rcases u with x | r | r
  · replace hu : C.kind x.1 = .glued := hu
    rw [cutGlue, if_pos hu]
    rcases eq_zero_or_exists_place x with hx | ⟨r, rfl⟩
    · rw [sideLabel_cutNext_of_last (by simp [hx, P.count_glue])]
      exact (sideLabel_seg_of_zero hx).symm
    · rw [P.cutNext_seg_eq_along (q := P.gluePoint r) (by simp [Point.place]) (by
        have := r.2.2
        simp only [Point.place, Fin.val_succ, P.val_gluePoint (p := r) hu]
        omega), sideLabel_seg_place]
      simp only [sideLabel, ht.glue r hu]
  · replace hu : C.kind r.1 = .glued := hu
    simp only [cutGlue, if_pos hu, cutNext]
    rw [sideLabel_seg_place, P.arc_gluePoint, P.arc_arc]
    simp only [sideLabel, ht.glue r hu, Bool.not_not]
  · cases hu

/-- **The side belongs to the vertices of the cut.** -/
theorem sideLabel_eq_of_vertexSetoid (ht : P.IsCoorientation t) {c d : Fin (C.cut P).size}
    (h : (C.cut P).vertexSetoid c d) :
    sideLabel t ((cutEquiv P).symm c) = sideLabel t ((cutEquiv P).symm d) := by
  induction h with
  | rel c d h =>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective c
    rcases h with rfl | ⟨hk, rfl⟩
    · rw [cut_rot, symm_apply_apply, symm_apply_apply, sideLabel_cutFlip_next ht]
    · rw [cut_kind] at hk
      rw [cut_glue, cut_next, symm_apply_apply, symm_apply_apply, sideLabel_cutGlue_next ht hk]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A segment follows an arc, never an arc. -/
theorem next_along_ne_along (q r : Point P.count) :
    (C.cut P).next (cutEquiv P (.along q)) ≠ cutEquiv P (.along r) := by
  rw [cut_next]
  exact (cutEquiv P).injective.ne (by simp [cutNext])

/-- **An even edge of a four-sided region with an arc at an even edge**: it is an arc or lies at
old vertices, with one side at both ends, and the edge after it is no arc. -/
theorem sideLabel_rim (ht : P.IsCoorientation t) {c : Fin (C.cut P).size}
    (hrim : (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next c))) = c)
    (h : ∃ q, cutEquiv P (.along q) = c ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next c)) :
    sideLabel t ((cutEquiv P).symm ((C.cut P).next c)) = sideLabel t ((cutEquiv P).symm c) ∧
      (∀ b, sideLabel t ((cutEquiv P).symm c) = some b →
        ∃ r, cutEquiv P (.along r) = c ∧ t r = b) ∧
      ∀ r, cutEquiv P (.along r) ≠ (C.cut P).next c := by
  by_cases hc : ∃ q, cutEquiv P (.along q) = c
  · obtain ⟨q, rfl⟩ := hc
    refine ⟨?_, fun b hb => ⟨q, rfl, ?_⟩, fun r e => next_along_ne_along q r e.symm⟩
    · rw [cut_next, symm_apply_apply, symm_apply_apply,
        show P.cutNext (.along q) = .seg (P.arc q).place from rfl, sideLabel_seg_place]
      simp only [sideLabel, ht.arc, Bool.not_not]
    · rw [symm_apply_apply] at hb
      exact Option.some.inj hb
  · obtain ⟨q, hq | hq⟩ := h
    · exact absurd ⟨q, hq⟩ hc
    rw [← hq, cut_next, cut_next, show P.cutNext (.along q) = .seg (P.arc q).place from rfl]
      at hrim
    obtain ⟨g, hg⟩ : ∃ g, cutEquiv P (.seg ⟨g, 0⟩) = c := by
      simp only [cutNext] at hrim
      split_ifs at hrim with hlt
      · exact absurd ⟨_, hrim⟩ hc
      · exact ⟨_, hrim⟩
    subst hg
    obtain ⟨g', hg'⟩ : ∃ g', (C.cut P).next (cutEquiv P (.seg ⟨g, 0⟩)) =
        cutEquiv P (.seg ⟨g', 0⟩) := by
      by_cases hlt : (0 : ℕ) < P.count g
      · exfalso
        rw [cut_next, P.cutNext_seg_eq_along (x := ⟨g, 0⟩) (q := ⟨g, ⟨0, hlt⟩⟩) rfl rfl] at hq
        exact next_along_ne_along _ _ hq.symm
      · refine ⟨C.next g, ?_⟩
        rw [cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next g, 0⟩) (by simp; omega) rfl rfl]
    rw [hg']
    refine ⟨?_, fun b hb => ?_, fun r e => by simp at e⟩
    · rw [symm_apply_apply, symm_apply_apply, sideLabel_seg_of_zero rfl, sideLabel_seg_of_zero rfl]
    · rw [symm_apply_apply, sideLabel_seg_of_zero rfl] at hb
      cases hb

/-- A parallel gap lies between a point and the next, whose arc is the next edge along the rim. -/
theorem IsParallelGap.exists_points {y : Place P.count} (hy : P.IsParallelGap y) :
    ∃ p q : Point P.count, p.place = y ∧ P.gapBefore q = y ∧
      (C.cut P).next (cutEquiv P (.seg y)) = cutEquiv P (.along q) := by
  obtain ⟨p, q, hp, hq, -⟩ := hy.isStrip
  obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
  exact ⟨p, q, hp, hq, by rw [cut_next, P.cutNext_seg_eq_along hq₁ hq₂]⟩

/-- A gap that is inward for neither coorientation has both points at one side. -/
theorem eq_of_not_isInwardGap {y : Place P.count}
    (h : ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y) {p q : Point P.count}
    (hp : p.place = y) (hq : P.gapBefore q = y) : t p = t q := by
  by_contra hne
  cases htp : t p
  · exact h.2 ⟨p, q, hp, hq, by simp [htp], by simp_all⟩
  · exact h.1 ⟨p, q, hp, hq, htp, by simp_all⟩

/-- **A side of a parallel cell with coherent gap**: its two arcs are on the two sides. -/
theorem exists_sideLabel_of_productDarts (ht : P.IsCoorientation t)
    {K : Finset (Fin (C.cut P).size)}
    (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ K →
      ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y)
    {q : Point P.count}
    (hm : cutEquiv P (.along q) ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hk : (C.cut P).next (cutEquiv P (.along q)) ∈ K) :
    sideLabel t ((cutEquiv P).symm (cutEquiv P (.along q))) = some (t q) ∧
      sideLabel t ((cutEquiv P).symm ((C.cut P).next ((C.cut P).next (cutEquiv P (.along q))))) =
        some (!t q) := by
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps, symm_apply_apply] at hm
  replace hm : P.IsParallelGap (P.arc q).place := hm
  have hn : (C.cut P).next (cutEquiv P (.along q)) = cutEquiv P (.seg (P.arc q).place) :=
    cut_next P _
  obtain ⟨p, q', hp, hq', hnext⟩ := hm.exists_points
  rw [hn] at hk ⊢
  rw [hnext, symm_apply_apply, symm_apply_apply]
  refine ⟨rfl, congrArg some ?_⟩
  rw [← eq_of_not_isInwardGap (hcoh _ hm hk) rfl hq', ht.arc]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
