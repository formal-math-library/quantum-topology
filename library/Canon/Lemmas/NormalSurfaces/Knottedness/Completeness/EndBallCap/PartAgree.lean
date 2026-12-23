/-
The vertices of the part of an end ball off the band.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Part
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut

/-!
# Vertices off the band of an end ball

The quads of an end ball are in the band. At a corner of the part with no edge of the band none is
met as the vertex is followed round, so there ungluing the quads changes nothing.

## Main results

* `IsEdgeBand.not_bandEndTail_next_glue_iff`: no band at a corner is kept round a vertex.
* `IsEndPart.vertexSetoid_iff`, `IsEndPart.of_vertexSetoid`.
* `IsEndPart.boundaryMate_eq`: old lakes off the band.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Off the set with no point at the tail is to have no edge of it at the corner. -/
theorem not_mem_not_bandEndTail_iff {M : Fin C.size → Prop} {d : Fin C.size} :
    ¬ M d ∧ ¬ bandEndTail M d ↔ ¬ M d ∧ ¬ M (C.rot d) ∧ ¬ M (C.rot (C.rot d)) := by
  unfold bandEndTail
  tauto

/-- No edge of the set at a corner stays so round the vertex across a glued region. -/
theorem IsEdgeBand.not_bandEndTail_next_glue_iff {M : Fin C.size → Prop} (h : IsEdgeBand M)
    {x : Fin C.size}
    (hx : C.kind x = .glued) :
    (¬ M x ∧ ¬ bandEndTail M x) ↔
      ¬ M (C.next (C.glue x)) ∧ ¬ bandEndTail M (C.next (C.glue x)) := by
  set y := C.next (C.glue x) with hy
  have hyk : C.kind y = .glued := by rw [hy, next_apply, C.kind_next, C.kind_glue, hx]
  have h₁ : M y ↔ M (C.rot (C.rot x)) := by
    rw [h.rot_rot_iff, ← h.glue (C.next⁻¹ x), hy]
    refine iff_of_eq (congrArg M ?_)
    have hk : C.kind (C.next⁻¹ x) = .glued := by
      rw [← C.kind_next, ← next_apply, Perm.inv_def, Equiv.apply_symm_apply]; exact hx
    have := C.next_glue_next _ hk
    rw [← next_apply, ← next_apply, Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this
  have h₂ : M (C.rot (C.rot y)) ↔ M x := by
    rw [h.rot_rot_iff, hy, Perm.inv_def, Equiv.symm_apply_apply, h.glue]
  rw [not_mem_not_bandEndTail_iff, not_mem_not_bandEndTail_iff]
  exact ⟨fun ⟨a, _, c⟩ => ⟨fun e => c (h₁.1 e),
      fun e => (h.third y hyk e).elim (fun e => c (h₁.1 e)) fun e => a (h₂.1 e),
      fun e => a (h₂.1 e)⟩,
    fun ⟨a, _, c⟩ => ⟨fun e => c (h₂.2 e),
      fun e => (h.third x hx e).elim (fun e => c (h₂.2 e)) fun e => a (h₁.2 e),
      fun e => a (h₁.2 e)⟩⟩

/-- No edge of the set at a corner stays so round the corner. -/
theorem not_bandEndTail_rot_iff {M : Fin C.size → Prop} (d : Fin C.size) :
    (¬ M d ∧ ¬ bandEndTail M d) ↔ ¬ M (C.rot d) ∧ ¬ bandEndTail M (C.rot d) := by
  rw [not_mem_not_bandEndTail_iff, not_mem_not_bandEndTail_iff, C.rot_rot_rot]
  tauto

namespace Pattern

variable {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

variable {h : P.IsEndBall s K b U} {N : Finset (Fin (C.cut P).size)}

/-- In the part the regions unglued are in the band. -/
theorem IsEndPart.notMem_frontierRegions (hN : P.IsEndPart h N)
    {d : Fin (C.cut P).size} (hd : d ∈ N) (hM : ¬ P.capBand s b K U d) :
    d ∉ P.frontierRegions K U := fun hW => by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  exact hM (h.capBand_of_isEndQuadDart ((hN.quad_mem u hW).1 hd))

/-- A dart of an inner corner is at the vertices of inner corners only, and alike in both
complexes. -/
private theorem IsEndPart.clear_of_vertexSetoid (hN : P.IsEndPart h N) (hS : C.HasSteadyBridges)
    (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s) {x y : Fin (C.cut P).size}
    (hxy : (C.cut P).vertexSetoid x y ∨
      ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid x y)
    (hx : x ∈ N ∧ ¬ P.capBand s b K U x ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) x) :
    (y ∈ N ∧ ¬ P.capBand s b K U y ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) y) ∧
    (C.cut P).vertexSetoid x y ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid x y := by
  let G : Fin (C.cut P).size → Prop := fun d => d ∈ N ∧ ¬ P.capBand s b K U d ∧
    ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) d
  let X1 := (C.cut P).unglue h.isUngluable_frontierRegions
  have hrot : ∀ d, G ((C.cut P).rot d) ↔ G d := fun d =>
    and_congr (hN.rot_mem d) (not_bandEndTail_rot_iff (C := X1) d).symm
  have hM := h.isEdgeBand_capBand hS hcap hs
  have hstep : ∀ d, X1.kind d = .glued → (G (X1.next (X1.glue d)) ↔ G d) := fun d hd =>
    and_congr ((hN.next_mem _).trans (hN.glue_mem d)) (hM.not_bandEndTail_next_glue_iff hd).symm
  have hkind : ∀ d, G d → X1.kind d = (C.cut P).kind d ∧ X1.glue d = (C.cut P).glue d :=
      fun d hd => by
    have hW := hN.notMem_frontierRegions hd.1 hd.2.1
    exact ⟨kind_unglue_of_not_mem _ hW, (glue_unglue _ _).trans (if_neg hW)⟩
  -- a step of the cut complex back to a clear dart starts at one
  have hback : ∀ d, (C.cut P).kind d = .glued → G ((C.cut P).next ((C.cut P).glue d)) → G d :=
    fun d hd hG => by
      have hW : (C.cut P).next ((C.cut P).glue d) ∉ P.frontierRegions K U :=
        hN.notMem_frontierRegions hG.1 hG.2.1
      rw [h.isUngluable_frontierRegions.next_mem_iff] at hW
      have hW' : d ∉ P.frontierRegions K U := fun e =>
        hW (h.isUngluable_frontierRegions.glue_mem d e)
      have hk : X1.kind d = .glued := (kind_unglue_of_not_mem _ hW').trans hd
      refine (hstep d hk).1 ?_
      rwa [show X1.glue d = (C.cut P).glue d from (glue_unglue _ _).trans (if_neg hW')]
  suffices key : ∀ x y, ((C.cut P).vertexSetoid x y → (G x ↔ G y) ∧
      (G x → X1.vertexSetoid x y)) ∧
      (X1.vertexSetoid x y → (G x ↔ G y) ∧ (G x → (C.cut P).vertexSetoid x y)) by
    rcases hxy with e | e
    · obtain ⟨e₁, e₂⟩ := (key x y).1 e
      exact ⟨e₁.1 hx, e, e₂ hx⟩
    · obtain ⟨e₁, e₂⟩ := (key x y).2 e
      exact ⟨e₁.1 hx, e₂ hx, e⟩
  refine fun x y => ⟨fun e => ?_, fun e => ?_⟩
  · induction e with
    | rel x y e =>
      rcases e with rfl | ⟨hk, rfl⟩
      · exact ⟨(hrot x).symm, fun _ => Relation.EqvGen.rel _ _ (Or.inl rfl)⟩
      · have hfwd : G x → G ((C.cut P).next ((C.cut P).glue x)) ∧
            X1.vertexSetoid x ((C.cut P).next ((C.cut P).glue x)) := fun hx => by
          obtain ⟨e₁, e₂⟩ := hkind x hx
          rw [← e₂]
          exact ⟨(hstep x (e₁.trans hk)).2 hx,
            Relation.EqvGen.rel _ _ (Or.inr ⟨e₁.trans hk, rfl⟩)⟩
        exact ⟨⟨fun hx => (hfwd hx).1, hback x hk⟩, fun hx => (hfwd hx).2⟩
    | refl x => exact ⟨Iff.rfl, fun _ => Setoid.refl' _ x⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => Setoid.symm' _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => Setoid.trans' _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  · induction e with
    | rel x y e =>
      rcases e with rfl | ⟨hk, rfl⟩
      · exact ⟨(hrot x).symm, fun _ => Relation.EqvGen.rel _ _ (Or.inl rfl)⟩
      · refine ⟨(hstep x hk).symm, fun hx => ?_⟩
        obtain ⟨e₁, e₂⟩ := hkind x hx
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨e₁.symm.trans hk, congrArg _ e₂⟩)
    | refl x => exact ⟨Iff.rfl, fun _ => Setoid.refl' _ x⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => Setoid.symm' _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => Setoid.trans' _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩

section

variable (hN : P.IsEndPart h N) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s) {d e : Fin (C.cut P).size} (hd : d ∈ N)
  (hnb : ¬ P.capBand s b K U d)
  (hnt : ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
    (P.capBand s b K U) d)
include hN hS hcap hs hd hnb hnt

/-- **Off the band and with no point at the tail the vertices are those of the cut complex.** -/
theorem IsEndPart.vertexSetoid_iff :
    ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e ↔
      (C.cut P).vertexSetoid d e :=
  ⟨fun he => (hN.clear_of_vertexSetoid hS hcap hs (.inr he) ⟨hd, hnb, hnt⟩).2.1,
    fun he => (hN.clear_of_vertexSetoid hS hcap hs (.inl he) ⟨hd, hnb, hnt⟩).2.2⟩

/-- The darts at such a vertex are in the part, off the band and with no point at the tail. -/
theorem IsEndPart.of_vertexSetoid
    (he : ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e) :
    e ∈ N ∧ ¬ P.capBand s b K U e ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) e :=
  (hN.clear_of_vertexSetoid hS hcap hs (.inr he) ⟨hd, hnb, hnt⟩).1

end

/-- **Across an edge of an old lake off the band is the same dart as in the cut complex**, again
one of an old lake off the band. -/
theorem IsEndPart.boundaryMate_eq (hN : P.IsEndPart h N) (hS : C.HasSteadyBridges)
    (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s) {d : Fin (C.cut P).size} (hd : d ∈ N)
    (ho : P.IsOldLakeDart d)
    (hnb : ¬ P.capBand s b K U d) :
    h.opened.boundaryMate d = (C.cut P).boundaryMate d ∧ (C.cut P).boundaryMate d ∈ N ∧
      P.IsOldLakeDart ((C.cut P).boundaryMate d) ∧
      ¬ P.capBand s b K U ((C.cut P).boundaryMate d) := by
  have hB := h.isEdgeBand_capBand hS hcap hs
  let G : Fin (C.cut P).size → Prop := fun x => x ∈ N ∧ ¬ P.capBand s b K U x
  have hW : ∀ x, G x → x ∉ P.frontierRegions K U := fun x hx =>
    hN.notMem_frontierRegions hx.1 hx.2
  have key : ∀ x y, circleSetoid (C.cut P).flip (C.cut P).glue x y →
      (G x ↔ G y) ∧ (G x → circleSetoid h.opened.flip h.opened.glue x y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact ⟨and_congr (hN.flip_mem x).symm (not_congr (hB.flip x)).symm,
          fun _ => circleSetoid_left _ _ _⟩
      by_cases hx : x ∈ P.frontierRegions K U
      · exact ⟨iff_of_false (fun hG => hW x hG hx)
          fun hG => hW _ hG (h.isUngluable_frontierRegions.glue_mem _ hx),
          fun hG => absurd hx (hW x hG)⟩
      have hg : h.opened.glue x = (C.cut P).glue x :=
        (glue_unglue h.isUngluable_frontierRegions x).trans (if_neg hx)
      rw [← hg]
      exact ⟨and_congr (hN.glue_mem x).symm (not_congr (hB.glue x)).symm,
        fun _ => circleSetoid_right _ _ _⟩
    | refl => exact ⟨Iff.rfl, fun _ => Setoid.refl' _ _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => Setoid.symm' _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => Setoid.trans' _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  have hk : (C.cut P).kind d = .lake := ho.1
  have hk' : (C.cut P).kind d ≠ .glued := by rw [hk]; decide
  set m := (C.cut P).boundaryMate d with hm
  obtain ⟨hiff, hcirc⟩ := key d m ((C.cut P).circleSetoid_boundaryMate d)
  have hGm : G m := hiff.1 ⟨hd, hnb⟩
  have hd₁ : h.opened.kind d ≠ .glued := by
    rw [kind_unglue_of_not_mem _ (hW d ⟨hd, hnb⟩)]
    exact hk'
  have hm₁ : h.opened.kind m ≠ .glued := by
    rw [kind_unglue_of_not_mem _ (hW m hGm)]
    exact kind_boundaryMate_ne hk'
  refine ⟨((h.opened.eq_or_eq_boundaryMate hd₁ hm₁ (hcirc ⟨hd, hnb⟩)).resolve_left
    (boundaryMate_ne hk')).symm, hGm.1, ⟨?_, fun p e => hGm.2 ?_⟩, hGm.2⟩
  · have hsep := hcap.cut hS P
    by_cases hf : (C.cut P).kind ((C.cut P).flip d) = .glued
    · have hl : (C.cut P).kind ((C.cut P).flip ((C.cut P).glue ((C.cut P).flip d))) = .lake := by
        rw [hS.cut P _ hf, (C.cut P).flip_flip, hk]
      rcases (C.cut P).eq_or_eq_boundaryMate hk' (by rw [hl]; decide)
        (Setoid.trans' _ (circleSetoid_left _ _ d) (Setoid.trans' _ (circleSetoid_right _ _ _)
          (circleSetoid_left _ _ _))) with e | e
      · refine absurd ((C.cut P).flip.injective (e.trans ((C.cut P).flip_flip d).symm)) ?_
        exact ((C.cut P).glue_ne_iff _).2 hf
      · rw [hm, ← e, hl]
    · have hl : (C.cut P).kind ((C.cut P).flip d) = .lake := by
        cases hc : (C.cut P).kind ((C.cut P).flip d) with
        | glued => exact absurd hc hf
        | lake => rfl
        | cap => exact absurd hc (hsep.kind_flip_ne_cap_of_lake hk)
      rcases (C.cut P).eq_or_eq_boundaryMate hk' (by rw [hl]; decide)
        (circleSetoid_left _ _ d) with e | e
      · exact absurd e ((C.cut P).flip_ne d)
      · rw [hm, ← e, hl]
  · rw [e, capBand_cutEquiv]
    exact (hN.beside_mem p).1 (e ▸ hGm.1)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
