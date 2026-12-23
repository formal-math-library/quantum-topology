/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.BoundaryJoins
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened

/-!
# Truncation keeps the boundary connected

The lake in place of a truncated bridge that ends at lakes is joined to them, and the edges of the
boundary that ran over truncated bridges now run over the new lakes.

## Main results

* `PatternedComplex.IsTruncatable.hasConnectedBoundary`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {E : Fin C.size → Bool} (hE : C.IsTruncatable E)

namespace IsTruncatable

include hE

/-- The two darts of an edge after truncation are of one component. -/
theorem componentSetoid_truncFlip (u : C.TruncDart E) :
    (C.truncateSeamed hE).componentSetoid (truncEquiv E u) (truncEquiv E (truncFlip u)) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl (truncateSeamed_flip hE u).symm))

/-- The darts of a rim after truncation are of one component. -/
theorem componentSetoid_truncNext (u : C.TruncDart E) :
    (C.truncateSeamed hE).componentSetoid (truncEquiv E u) (truncEquiv E (truncNext hE u)) := by
  rw [← truncateSeamed_next hE u]
  exact componentSetoid_of_sameRegion ⟨1, by simp⟩

/-- The darts of the rim of a lake after truncation are joined along the boundary. -/
theorem boundarySetoid_truncNext {u : C.TruncDart E} (hu : truncKind u = .lake) :
    (C.truncateSeamed hE).boundarySetoid (truncEquiv E u) (truncEquiv E (truncNext hE u)) := by
  refine Relation.EqvGen.rel _ _
    ⟨by rw [truncateSeamed_kind, hu], ?_, Or.inl (truncateSeamed_next hE u).symm⟩
  rw [truncateSeamed_kind, truncKind_truncNext, hu]

/-- An old step along the flip is one of a component after truncation. -/
theorem componentSetoid_old_flip (d : Fin C.size) :
    (C.truncateSeamed hE).componentSetoid (truncEquiv E (.old d))
      (truncEquiv E (.old (C.flip d))) := by
  by_cases h : E d = true
  · have h' : E (C.flip d) = true := (hE.flip d).trans h
    have h₁ := hE.componentSetoid_truncFlip (.old d)
    simp only [truncFlip, dif_pos h] at h₁
    exact Setoid.trans' _ h₁ (Setoid.trans' _ (hE.componentSetoid_truncNext (.side ⟨d, h⟩))
      (Setoid.trans' _ (hE.componentSetoid_truncNext (.across ⟨d, h⟩))
        (hE.componentSetoid_truncFlip (.side ⟨C.flip d, h'⟩))))
  · have h₁ := hE.componentSetoid_truncFlip (.old d)
    simpa only [truncFlip, dif_neg h] using h₁

/-- An old step along a rim is one of a component after truncation. -/
theorem componentSetoid_old_next (d : Fin C.size) :
    (C.truncateSeamed hE).componentSetoid (truncEquiv E (.old d))
      (truncEquiv E (.old (C.next d))) := by
  have h₁ := hE.componentSetoid_truncNext (.old d)
  by_cases h : E (C.rot (C.next d)) = true
  · simp only [truncNext, dif_pos h] at h₁
    refine Setoid.trans' _ h₁ ?_
    have h₂ := hE.componentSetoid_truncNext (.back ⟨_, h⟩)
    simpa only [truncNext, C.rot_rot_rot] using h₂
  · simpa only [truncNext, dif_neg h] using h₁

/-- Every dart is of the component of its old dart. -/
theorem componentSetoid_origin (u : C.TruncDart E) :
    (C.truncateSeamed hE).componentSetoid (truncEquiv E u)
      (truncEquiv E (.old (truncOrigin u))) := by
  rcases u with d | e | e | e
  · exact Setoid.refl' _ _
  · exact hE.componentSetoid_truncFlip (.side e)
  · exact Setoid.trans' _ (Setoid.symm' _ (hE.componentSetoid_truncNext (.side e)))
      (hE.componentSetoid_truncFlip (.side e))
  · exact Setoid.trans' _ (hE.componentSetoid_truncFlip (.back e))
      (Setoid.trans' _ (Setoid.symm' _ (hE.componentSetoid_truncNext (.side e)))
        (hE.componentSetoid_truncFlip (.side e)))

/-- A component after truncation lies in an old one. -/
theorem componentSetoid_truncOrigin {u v : C.TruncDart E}
    (h : (C.truncateSeamed hE).componentSetoid (truncEquiv E u) (truncEquiv E v)) :
    C.componentSetoid (truncOrigin u) (truncOrigin v) := by
  have hflip : ∀ u : C.TruncDart E,
      C.componentSetoid (truncOrigin u) (truncOrigin (truncFlip u)) := fun u => by
    rcases u with d | e | e | e
    · by_cases hd : E d = true
      · simp [truncFlip, hd, truncOrigin]
      · simp only [truncFlip, dif_neg hd, truncOrigin]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    all_goals exact Setoid.refl' _ _
  have hnext : ∀ u : C.TruncDart E,
      C.componentSetoid (truncOrigin u) (truncOrigin (truncNext hE u)) := fun u => by
    rcases u with d | e | e | e
    · simp only [truncNext]
      split_ifs
      · exact Setoid.trans' _ (componentSetoid_of_sameRegion ⟨1, by simp [truncOrigin]⟩)
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
      · exact componentSetoid_of_sameRegion ⟨1, by simp [truncOrigin]⟩
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
  suffices ∀ d e, (C.truncateSeamed hE).componentSetoid d e → C.componentSetoid
      (truncOrigin ((truncEquiv E).symm d)) (truncOrigin ((truncEquiv E).symm e)) by
    simpa using this _ _ h
  intro d e hde
  induction hde with
  | rel x y hxy =>
    obtain ⟨u, rfl⟩ := (truncEquiv E).surjective x
    rcases hxy with rfl | rfl | rfl
    · rw [truncateSeamed_rot]
      simpa using Setoid.trans' _ (hflip u) (hnext _)
    · rw [truncateSeamed_flip]
      simpa using hflip u
    · rw [truncateSeamed_glue]
      rcases u with d | e | e | e
      · simp only [truncGlue, truncOrigin, symm_apply_apply]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      all_goals simp [truncGlue]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable (hthird : ∀ e, E e = true → C.kind (C.rot (C.rot e)) = .lake)
include hthird

/-- A new lake is joined along the boundary to an old one. -/
theorem exists_boundarySetoid_old {u : C.TruncDart E} (hu : truncKind u = .lake) :
    ∃ d, C.kind d = .lake ∧
      (C.truncateSeamed hE).boundarySetoid (truncEquiv E u) (truncEquiv E (.old d)) := by
  have step := fun u (hu : truncKind u = .lake) => hE.boundarySetoid_truncNext hu
  have hback : ∀ e : {d // E d = true}, (C.truncateSeamed hE).boundarySetoid
      (truncEquiv E (.across e)) (truncEquiv E (.old (C.rot (C.rot e.1)))) := fun e => by
    refine Setoid.trans' _ ?_ (step (.back e) (hthird e.1 e.2))
    have h := boundarySetoid_flip (C := C.truncateSeamed hE) (d := truncEquiv E (.across e))
      (by rw [truncateSeamed_kind]; rfl)
      (by rw [truncateSeamed_flip, truncateSeamed_kind]; exact hthird e.1 e.2)
    rwa [truncateSeamed_flip] at h
  rcases u with d | e | e | e
  · exact ⟨d, hu, Setoid.refl' _ _⟩
  · exact ⟨_, hthird e.1 e.2, Setoid.trans' _ (step (.side e) rfl) (hback e)⟩
  · exact ⟨_, hthird e.1 e.2, hback e⟩
  · exact ⟨_, hthird e.1 e.2, step (.back e) (hthird e.1 e.2)⟩

/-- Lakes joined along the old boundary are joined after truncation. -/
theorem boundarySetoid_old {d e : Fin C.size} (h : C.boundarySetoid d e) :
    (C.truncateSeamed hE).boundarySetoid (truncEquiv E (.old d)) (truncEquiv E (.old e)) := by
  have lake : ∀ {d}, C.kind d = .lake →
      (C.truncateSeamed hE).kind (truncEquiv E (.old d)) = .lake := fun h => by
    rw [truncateSeamed_kind]; exact h
  have step := fun u (hu : truncKind u = .lake) => hE.boundarySetoid_truncNext hu
  have cflip : ∀ u, circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
      (truncEquiv E u) (truncEquiv E (truncFlip u)) := fun u => by
    rw [← truncateSeamed_flip hE u]
    exact circleSetoid_left _ _ _
  have mate : ∀ {p q}, (C.truncateSeamed hE).kind p = .lake →
      (C.truncateSeamed hE).kind q = .lake →
      circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue p q →
      (C.truncateSeamed hE).boundarySetoid p q := fun {p q} hp hq hpq => by
    rcases eq_or_eq_boundaryMate (by simp [hp]) (by simp [hq]) hpq with rfl | h
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ ⟨hp, hq, Or.inr h⟩
  induction h with
  | rel d e h =>
    obtain ⟨hd, he, rfl | rfl⟩ := h
    · refine Setoid.trans' _ (step (.old d) hd) ?_
      simp only [truncNext]
      split_ifs with h'
      · have h₂ := step (.back ⟨_, h'⟩) (hthird _ h')
        simpa only [truncNext, C.rot_rot_rot] using h₂
      · exact Setoid.refl' _ _
    · -- along the edge, over the new lakes
      let P : Fin C.size → Prop := fun z => ∃ u,
        (C.truncateSeamed hE).kind u = .lake ∧
        (C.truncateSeamed hE).boundarySetoid (truncEquiv E (.old d)) u ∧
        circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue u
          (truncEquiv E (.old z))
      obtain ⟨x, ⟨u, hu, hdu, hux⟩, hx⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne
        C.glue_glue (glue_eq_self_iff.2 (by simp [hd])) (P := P)
        ⟨_, lake hd, Setoid.refl' _ _, Setoid.refl' _ _⟩ fun z hz hne => by
          obtain ⟨u, hu, hdu, huz⟩ := hz
          have hglue : circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
              (truncEquiv E (.old (C.flip z))) (truncEquiv E (.old (C.glue (C.flip z)))) := by
            rw [show TruncDart.old (E := E) (C.glue (C.flip z)) = truncGlue (.old (C.flip z))
              from rfl, ← truncateSeamed_glue hE]
            exact circleSetoid_right _ _ _
          by_cases hz : E z = true
          · have hz' : E (C.flip z) = true := (hE.flip z).trans hz
            refine ⟨truncEquiv E (.side ⟨C.flip z, hz'⟩), by rw [truncateSeamed_kind]; rfl,
              Setoid.trans' _ hdu (Setoid.trans' _ (mate hu (by rw [truncateSeamed_kind]; rfl)
                (Setoid.trans' _ huz ?_)) (Setoid.trans' _ (step (.side ⟨z, hz⟩) rfl)
                  (step (.across ⟨z, hz⟩) rfl))), Setoid.trans' _ ?_ hglue⟩
            · have h₁ := cflip (.old z)
              simpa only [truncFlip, dif_pos hz] using h₁
            · exact cflip (.side ⟨C.flip z, hz'⟩)
          · refine ⟨u, hu, hdu, Setoid.trans' _ huz (Setoid.trans' _ ?_ hglue)⟩
            have h₁ := cflip (.old z)
            simpa only [truncFlip, dif_neg hz] using h₁
      change C.flip x = C.boundaryMate d at hx
      have hxE : E x ≠ true := fun h => by
        have := hE.kind _ ((hE.flip x).trans h)
        rw [hx, he] at this
        cases this
      refine Setoid.trans' _ hdu (mate hu (lake he) (Setoid.trans' _ hux ?_))
      have h₁ := cflip (.old x)
      simpa only [truncFlip, dif_neg hxE, hx] using h₁
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **Truncating bridges that end at lakes keeps the boundary connected.** -/
theorem hasConnectedBoundary (hC : C.HasConnectedBoundary) :
    (C.truncateSeamed hE).HasConnectedBoundary := by
  have comp : ∀ d e, C.componentSetoid d e → (C.truncateSeamed hE).componentSetoid
      (truncEquiv E (.old d)) (truncEquiv E (.old e)) := fun d e h => by
    induction h with
    | rel d e h =>
      rcases h with rfl | rfl | rfl
      · rw [← C.next_flip]
        exact Setoid.trans' _ (hE.componentSetoid_old_flip d) (hE.componentSetoid_old_next _)
      · exact hE.componentSetoid_old_flip d
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (truncateSeamed_glue hE (.old d)).symm))
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  refine ⟨fun d => ?_, fun d e hd he hde => ?_⟩
  · obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
    obtain ⟨z, hz, hk⟩ := hC.1 (truncOrigin u)
    exact ⟨_, Setoid.trans' _ (hE.componentSetoid_origin u) (comp _ _ hz),
      (truncateSeamed_kind hE _).trans hk⟩
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  obtain ⟨v, rfl⟩ := (truncEquiv E).surjective e
  rw [truncateSeamed_kind] at hd he
  obtain ⟨x, hx, hux⟩ := hE.exists_boundarySetoid_old hthird hd
  obtain ⟨y, hy, hvy⟩ := hE.exists_boundarySetoid_old hthird he
  refine Setoid.trans' _ hux (Setoid.trans' _ (hE.boundarySetoid_old hthird
    (hC.2 x y hx hy ?_)) (Setoid.symm' _ hvy))
  have h := hE.componentSetoid_truncOrigin (Setoid.trans' _
    (Setoid.symm' _ (componentSetoid_of_boundarySetoid hux))
    (Setoid.trans' _ hde (componentSetoid_of_boundarySetoid hvy)))
  exact h

end IsTruncatable

end NormalSurfaces.Knottedness.PatternedComplex
