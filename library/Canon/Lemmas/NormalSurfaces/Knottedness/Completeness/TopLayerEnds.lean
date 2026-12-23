/-
A group that collapses into the product part holds every end lake.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPrism
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# End lakes beside a top layer

A connected surface of non-zero class has both its sides in one component of the cut complex:
else the indicator of one side would be a height for its class. So a group of darts that is glued
only into the product part and takes in everything glued to it from there holds all darts outside
the product part of that component, and with them the first segments at every end lake.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.componentSetoid_along`.
* `PatternedComplex.Pattern.IsCoorientation.seg_mem_of_closed`.
* `PatternedComplex.Pattern.IsEndLake.seg_mem_of_receivers`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- A function that passes arcs as flips and glued points as arcs sees a point and its glued
point with their sides exchanged. -/
theorem eq_gluePoint_of_glueArc {β : Type*} {a : Point P.count → β}
    (harc' : ∀ r, a (P.arc r) = a (P.flipPoint r))
    (hglueArc : ∀ r, C.kind r.1 = .glued → a (P.gluePoint (P.arc r)) = a r) {r : Point P.count}
    (hr : C.kind r.1 = .glued) :
    a (P.gluePoint r) = a (P.flipPoint r) ∧ a (P.flipPoint (P.gluePoint r)) = a r := by
  have h₁ : a (P.gluePoint r) = a (P.flipPoint r) := by
    have := hglueArc (P.arc r) ((P.kind_arc r).trans hr)
    rw [P.arc_arc] at this
    exact this.trans (harc' r)
  have h₂ : a (P.flipPoint (P.gluePoint r)) = a r := by
    have hk : C.kind (P.gluePoint r).1 = .glued := by
      rw [fst_gluePoint, C.kind_glue, hr]
    have := hglueArc (P.arc (P.gluePoint r)) ((P.kind_arc _).trans hk)
    rw [P.arc_arc, P.gluePoint_gluePoint] at this
    exact (harc' _).symm.trans this.symm
  exact ⟨h₁, h₂⟩

/-- **Both sides of a connected surface of non-zero class are in one component of the cut.** -/
theorem IsCoorientation.componentSetoid_along (hs : P.IsCoorientation s) (hP : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s)) (p q : Point P.count) :
    (C.cut P).componentSetoid (cutEquiv P (.along p)) (cutEquiv P (.along q)) := by
  classical
  let S := (C.cut P).componentSetoid
  let B : P.CutDart → Quotient S := fun u => Quotient.mk S (cutEquiv P u)
  have hflip : ∀ u, B (P.cutFlip u) = B u := fun u =>
    (Quotient.sound (s := S) (by
      rw [← cut_flip]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))).symm
  have hnext : ∀ u, B (P.cutNext u) = B u := fun u =>
    (Quotient.sound (s := S) (by
      rw [← cut_next]
      exact componentSetoid_of_sameRegion ⟨1, by simp⟩)).symm
  have hglue : ∀ u, B (P.cutGlue u) = B u := fun u =>
    (Quotient.sound (s := S) (by
      rw [← cut_glue]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))).symm
  let a : Point P.count → Quotient S := fun r => B (.along r)
  have hbefore : ∀ r, B (.seg (P.gapBefore r)) = a r := fun r => by
    rw [← hnext (.seg (P.gapBefore r)), P.cutNext_seg_eq_along rfl rfl]
  have hafter : ∀ r, B (.seg r.place) = a (P.arc r) := fun r => by
    have h : B (.seg (P.arc (P.arc r)).place) = a (P.arc r) := hnext (.along (P.arc r))
    rwa [P.arc_arc] at h
  have harc : ∀ r, a (P.arc (P.flipPoint r)) = a r := fun r => by
    have h : B (.beside (P.arc (P.flipPoint r))) = B (.beside r) := hnext (.beside r)
    exact (hflip (.beside (P.arc (P.flipPoint r)))).trans
      (h.trans (hflip (.along r)))
  have harc' : ∀ r, a (P.arc r) = a (P.flipPoint r) := fun r => by
    simpa [P.flipPoint_flipPoint] using harc (P.flipPoint r)
  have hflipArc : ∀ r, a (P.flipPoint (P.arc r)) = a r := fun r => by
    have h := harc (P.flipPoint (P.arc r))
    rwa [P.flipPoint_flipPoint, P.arc_arc, eq_comm] at h
  have hglueArc : ∀ r, C.kind r.1 = .glued → a (P.gluePoint (P.arc r)) = a r := fun r hr => by
    have h := hglue (.along r)
    rwa [cutGlue, if_pos hr] at h
  let K : Point P.count → Quotient S × Quotient S := fun r =>
    if s r then (a r, a (P.flipPoint r)) else (a (P.flipPoint r), a r)
  have step : ∀ {r r'}, (r' = P.arc r ∨ r' = P.flipPoint r ∨ r' = P.gluePoint r) →
      K r' = K r := by
    rintro r _ (rfl | rfl | rfl)
    · simp only [K, hs.arc, harc', hflipArc]
      cases s r <;> rfl
    · simp only [K, hs.flip, P.flipPoint_flipPoint]
      cases s r <;> rfl
    · by_cases hr : C.kind r.1 = .glued
      · obtain ⟨h₁, h₂⟩ := eq_gluePoint_of_glueArc (a := a) harc' hglueArc hr
        simp only [K, hs.glue r hr, h₁, h₂]
        cases s r <;> rfl
      · rw [P.gluePoint_eq_self hr]
  have hK : ∀ r, K r = K p := fun r => by
    refine (fun h => ?_) (hP p r)
    induction h with
    | rel x y hxy => exact step hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
  set low := (K p).1 with hlow
  set high := (K p).2 with hhigh
  by_cases he : low = high
  · have key : ∀ r, a r = low := fun r => by
      have h₁ := congrArg Prod.fst (hK r)
      have h₂ := congrArg Prod.snd (hK r)
      simp only [K, ← hlow, ← hhigh] at h₁ h₂
      cases hr : s r <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at h₁ h₂
      exacts [h₂.trans he.symm, h₁]
    exact Quotient.exact ((key p).trans (key q).symm)
  refine absurd ?_ hn
  let f : Place P.count → ℤ := fun x => if B (.seg x) = high then 1 else 0
  have hchange : ∀ r, sideSign (s r) = f r.place - f (P.gapBefore r) := fun r => by
    have h₁ := congrArg Prod.fst (hK r)
    have h₂ := congrArg Prod.snd (hK r)
    simp only [f, hafter, hbefore, harc']
    simp only [K, ← hlow, ← hhigh] at h₁ h₂
    cases hr : s r <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      simp [h₁, h₂, he, sideSign]
  refine ⟨fun d => f ⟨d, 0⟩, fun d e hde => eq_of_vertexSetoid (g := fun d => f ⟨d, 0⟩)
    (fun x => ?_) (fun x hx => ?_) hde, fun d => ?_⟩
  · simp only [f]
    rw [show B (.seg ⟨C.rot x, 0⟩) = B (.seg ⟨x, 0⟩) from (Quotient.sound (s := S) (by
      rw [← rot_seg_zero]
      exact Relation.EqvGen.rel _ _ (Or.inl rfl))).symm]
  · have h₁ := hglue (.seg ⟨x, 0⟩)
    rw [cutGlue, if_pos hx] at h₁
    have h₂ := hnext (.seg ⟨C.glue x, ⟨P.count x - ((0 : Fin (P.count x + 1)) : ℕ), by
      rw [P.count_glue]; omega⟩⟩)
    rw [P.cutNext_seg_eq_seg (y := ⟨C.next (C.glue x), 0⟩) (by simp [P.count_glue]) rfl rfl,
      h₁] at h₂
    simp only [f, h₂]
  · have hlast : f ⟨C.next d, 0⟩ = f ⟨d, Fin.last _⟩ := by
      have h := hnext (.seg ⟨d, Fin.last _⟩)
      rw [P.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl] at h
      simp only [f, h]
    have hsum : P.signedCount s d = f ⟨d, Fin.last _⟩ - f ⟨d, 0⟩ := by
      rw [signedCount, Finset.sum_congr rfl fun i _ => hchange ⟨d, i⟩, Finset.sum_sub_distrib]
      have h₁ := Fin.sum_univ_succ fun i => f ⟨d, i⟩
      have h₂ := Fin.sum_univ_castSucc fun i => f ⟨d, i⟩
      simp only [Point.place, gapBefore]
      omega
    show f ⟨C.next d, 0⟩ = f ⟨d, 0⟩ + _
    rw [hlast, hsum]
    ring

/-- A segment of a crossed edge is joined to the side of a point. -/
theorem exists_componentSetoid_seg_along {x : Place P.count} (hx : 0 < P.count x.1) :
    ∃ p, (C.cut P).componentSetoid (cutEquiv P (.seg x)) (cutEquiv P (.along p)) := by
  have hnext : ∀ u, (C.cut P).componentSetoid (cutEquiv P u) (cutEquiv P (P.cutNext u)) :=
    fun u => by
      rw [← cut_next]
      exact componentSetoid_of_sameRegion ⟨1, by simp⟩
  by_cases hlt : x.2.1 < P.count x.1
  · refine ⟨⟨x.1, ⟨x.2.1, hlt⟩⟩, ?_⟩
    have h := hnext (.seg x)
    rwa [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hlt⟩⟩) rfl rfl] at h
  · refine ⟨P.arc ⟨x.1, ⟨P.count x.1 - 1, by omega⟩⟩, Setoid.symm' _ ?_⟩
    have h := hnext (.along (P.arc ⟨x.1, ⟨P.count x.1 - 1, by omega⟩⟩))
    have he : (P.arc (P.arc ⟨x.1, ⟨P.count x.1 - 1, by omega⟩⟩)).place = x := by
      rw [P.arc_arc]
      refine Place.ext_val rfl ?_
      have := x.2.2
      simp only [Point.place, Fin.val_succ]
      omega
    simp only [cutNext] at h
    rwa [he] at h

/-- **The segments of crossed edges are all in a closed set or none is**, in the cut along a
connected surface of non-zero class. -/
theorem IsCoorientation.seg_mem_of_closed (hs : P.IsCoorientation s) (hP : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s)) {U : Fin (C.cut P).size → Prop}
    (hU : ∀ d, U d → U ((C.cut P).rot d) ∧ U ((C.cut P).flip d) ∧ U ((C.cut P).glue d))
    {x y : Place P.count} (hx : 0 < P.count x.1) (hy : 0 < P.count y.1)
    (hxU : U (cutEquiv P (.seg x))) : U (cutEquiv P (.seg y)) := by
  have hcomp : ∀ d d', (C.cut P).componentSetoid d d' → (U d ↔ U d') := by
    intro d d' h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl | rfl
      · exact ⟨fun h => (hU u h).1, fun h => (C.cut P).rot_rot_rot u ▸ (hU _ (hU _ h).1).1⟩
      · exact ⟨fun h => (hU u h).2.1, fun h => (C.cut P).flip_flip u ▸ (hU _ h).2.1⟩
      · exact ⟨fun h => (hU u h).2.2, fun h => (C.cut P).glue_glue u ▸ (hU _ h).2.2⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨p, hp⟩ := exists_componentSetoid_seg_along hx
  obtain ⟨q, hq⟩ := exists_componentSetoid_seg_along hy
  exact (hcomp _ _ (Setoid.trans' _ hp (Setoid.trans' _ (hs.componentSetoid_along hP hn p q)
    (Setoid.symm' _ hq)))).1 hxU

/-- The first gap of an edge is not parallel. -/
theorem not_isParallelGap_zero (d : Fin C.size) : ¬ P.IsParallelGap ⟨d, 0⟩ := fun h => by
  obtain ⟨p, -, hp, -⟩ := h ⟨d, 0⟩ (Setoid.refl' _ _)
  have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
  simp [Point.place] at this

/-- **The first segment at every end lake is in a group glued only into the product part** of the
cut along a connected surface of non-zero class, when the group takes in everything glued to it
from there and meets a crossed edge. -/
theorem IsEndLake.seg_mem_of_receivers {e : Fin C.size} (he : P.IsEndLake e)
    (hs : P.IsCoorientation s) (hP : P.IsConnected) (hn : ¬ C.IsNull (P.signedCount s))
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))
    {N : Finset (Fin (C.cut P).size)} {out : List (Fin (C.cut P).size)}
    (hrot : ∀ d ∈ N, (C.cut P).rot d ∈ N) (hflip : ∀ d ∈ N, (C.cut P).flip d ∈ N)
    (hglue : ∀ d ∈ N, d ∉ out → (C.cut P).glue d ∈ N)
    (hout : ∀ o ∈ out,
      (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hprod : ∀ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps),
      (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
        (C.cut P).glue d ∈ N)
    {x : Place P.count} (hx : 0 < P.count x.1) (hxN : cutEquiv P (.seg x) ∈ N) :
    cutEquiv P (.seg ⟨e, 0⟩) ∈ N := by
  classical
  let U := fun d => d ∈ N ∨ d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
  have hU : ∀ d, U d → U ((C.cut P).rot d) ∧ U ((C.cut P).flip d) ∧ U ((C.cut P).glue d) := by
    rintro d (hd | hd)
    · refine ⟨Or.inl (hrot d hd), Or.inl (hflip d hd), ?_⟩
      by_cases ho : d ∈ out
      exacts [Or.inr (hout d ho), Or.inl (hglue d hd ho)]
    · exact ⟨Or.inr ((IsProductSet.rot_mem_productDarts_iff d).2 hd),
        Or.inr ((hV.flip_mem_productDarts_iff d).2 hd), (em _).symm.imp (hprod d hd) id⟩
  have hnot : ∀ e', cutEquiv P (.seg ⟨e', 0⟩) ∉
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun e' => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps]
    exact not_isParallelGap_zero e'
  have h := (hs.seg_mem_of_closed hP hn hU hx (y := ⟨C.rot e, 0⟩)
    (he.count_pos e (Perm.SameCycle.refl _ _)) (Or.inl hxN)).resolve_right (hnot _)
  rw [← rot_seg_zero] at h
  exact (C.cut P).rot_rot_rot (cutEquiv P (.seg ⟨e, 0⟩)) ▸ hrot _ (hrot _ h)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
