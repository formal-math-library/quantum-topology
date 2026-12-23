/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.PlateExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.BoundaryJoins
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting

/-!
# Plates keep the boundary connected

Groups that are collapsed into kept cells, none into another, are replaced by plates. A group takes
any two values at the ends of its chain by a height without jumps, equal ones when its plate has a
lake side, and a value kept along the boundary of the plated complex is such a pair at each plate.
So it gives one that is kept along the old boundary, and when that was connected the new one is.

## Main results

* `PatternedComplex.exists_boundaryCorner`: boundary components as values of corners.
* `PatternedComplex.PlateData.exists_lake_componentSetoid`: plated components have lakes.
* `PatternedComplex.IsCollapseList.exists_oldValue`: values of plated corners on old ones.
* `PatternedComplex.IsCollapseList.hasConnectedBoundary_plated`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- **A boundary component gives values of the corners** without jumps. -/
theorem exists_boundaryCorner (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)
    (hsep : C.HasSeparateCaps) (a : Fin C.size) :
    ∃ χ : Fin C.size → Prop, (∀ d, χ (C.rot d) ↔ χ d) ∧
      (∀ d, C.kind d = .glued → (χ (C.next (C.glue d)) ↔ χ d)) ∧
      ∀ d, C.kind d = .lake → (χ d ↔ C.boundarySetoid a d) := by
  have hv : ∀ x, C.kind x ≠ .glued →
      (C.kind (C.next (C.boundaryMate x)) = .lake ∧
        C.boundarySetoid a (C.next (C.boundaryMate x))) =
      (C.kind x = .lake ∧ C.boundarySetoid a x) := by
    intro x _
    by_cases hk : C.kind x = .lake
    · have hm := hsep x hk
      have hn : C.kind (C.next (C.boundaryMate x)) = .lake := (C.kind_next _).trans hm
      have h : C.boundarySetoid x (C.next (C.boundaryMate x)) := Setoid.trans' _
        (Relation.EqvGen.rel _ _ ⟨hk, hm, Or.inr rfl⟩)
        (Relation.EqvGen.rel _ _ ⟨hm, hn, Or.inl rfl⟩)
      exact propext ⟨fun e => ⟨hk, Setoid.trans' _ e.2 (Setoid.symm' _ h)⟩,
        fun e => ⟨hn, Setoid.trans' _ e.2 h⟩⟩
    · refine eq_false (fun e => hk ?_) |>.trans (eq_false fun e => hk e.1).symm
      have hm : C.kind (C.boundaryMate x) = .lake := (C.kind_next _).symm.trans e.1
      have := hsep _ hm
      rwa [boundaryMate_boundaryMate] at this
  obtain ⟨χ, hrot, hglue, hval⟩ := exists_cornerValue
    (v := fun x => C.kind x = .lake ∧ C.boundarySetoid a x) hc (hs.hasOpenSideEdges hc) hv
  exact ⟨χ, fun d => iff_of_eq (hrot d), fun d hd => iff_of_eq (hglue d hd),
    fun d hd => (iff_of_eq (hval d (by simp [hd]))).trans (and_iff_right hd)⟩

namespace PlateData

variable {D : C.PlateData}

/-- The ends of a plate at the same side of it are joined along the boundary. -/
theorem boundarySetoid_cover {i k : Fin D.sides} (h : D.succ.SameCycle i k) (b : Bool) :
    (C.plated D).boundarySetoid (D.dartNumber (.cover i b)) (D.dartNumber (.cover k b)) := by
  refine boundarySetoid_of_sameRegion (by rw [plated_kind_apply]; rfl) ?_
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    cases b
    · exact ⟨1, by rw [zpow_one, plated_next_apply]; rfl⟩
    · exact Perm.SameCycle.symm
        ⟨1, by rw [zpow_one, plated_next_apply]; simp [plateNext]⟩

/-- A lake side is joined to the ends of its plate. -/
theorem boundarySetoid_side {i : Fin D.sides} (h : D.side i = none) (j : Fin 4) :
    (C.plated D).boundarySetoid (D.dartNumber (.side (i, j))) (D.dartNumber (.cover i false)) := by
  have hk : ∀ j, (C.plated D).kind (D.dartNumber (.side (i, j))) = .lake := fun j => by
    simp [plateKind, h]
  have h0 := boundarySetoid_flip (hk 0)
    (by rw [plated_flip_apply, plated_kind_apply]; rfl)
  rw [plated_flip_apply] at h0
  refine Setoid.trans' _ (boundarySetoid_of_sameRegion (hk j) ?_) h0
  have step : ∀ j, (C.plated D).SameRegion (D.dartNumber (.side (i, j)))
      (D.dartNumber (.side (i, j - 1))) := fun j => ⟨1, by rw [zpow_one, plated_next_apply]; rfl⟩
  fin_cases j
  · exact Perm.SameCycle.refl _ _
  · exact step 1
  · exact (step 2).trans (step 1)
  · exact ((step 3).trans (step 2)).trans (step 1)

/-- An end at a glued side is joined to the lake beyond the receiving region. -/
theorem exists_boundarySetoid_old {k : Fin D.sides} {c : Fin C.size} (hc : D.side k = some c)
    (h : C.kind (C.flip c) = .lake ∧ C.kind (C.flip (C.next (C.next c))) = .lake) (b : Bool) :
    ∃ d : D.kept, C.kind d.1 = .lake ∧
      (C.plated D).boundarySetoid (D.dartNumber (.cover k b)) (D.dartNumber (.old d)) := by
  have key : ∀ (j : Fin 4) (y : Fin C.size) (hy : D.IsCorner (k, j) y),
      D.plateFlip (.side (k, j)) = .cover k b → C.kind (C.flip y) = .lake →
      ∃ d : D.kept, C.kind d.1 = .lake ∧
        (C.plated D).boundarySetoid (D.dartNumber (.cover k b)) (D.dartNumber (.old d)) := by
    intro j y hy hf hky
    refine ⟨⟨C.flip y, D.flip_mem _ hy.mem⟩, hky, ?_⟩
    have hk₁ : (C.plated D).kind (D.dartNumber (.cover k b)) = .lake := by
      rw [plated_kind_apply]; rfl
    have hk₂ : (C.plated D).kind (D.dartNumber (.old ⟨C.flip y, D.flip_mem _ hy.mem⟩)) = .lake := by
      rw [plated_kind_apply]; exact hky
    refine Relation.EqvGen.rel _ _ ⟨hk₁, hk₂, Or.inr ?_⟩
    refine (eq_or_eq_boundaryMate (by simp [hk₁]) (by simp [hk₂]) ?_).resolve_left
      (D.dartNumber.injective.ne nofun)
    refine Setoid.trans' _ (Setoid.symm' _ ?_)
      (Setoid.trans' _ (circleSetoid_right (C.plated D).flip (C.plated D).glue
        (D.dartNumber (.side (k, j)))) ?_)
    · rw [← hf, ← plated_flip_apply]
      exact circleSetoid_left _ _ _
    · rw [plated_glue_apply, D.plateGlue_side hy]
      have := circleSetoid_left (C.plated D).flip (C.plated D).glue
        (D.dartNumber (.old ⟨y, hy.mem⟩))
      rwa [plated_flip_apply] at this
  cases b
  · exact key 0 c ⟨c, hc, rfl⟩ rfl h.1
  · exact key 2 (C.next (C.next c)) ⟨c, hc, rfl⟩ rfl h.2

/-- Every plate of listed groups with regions has a glued side. -/
theorem IsPlateOf.exists_cycle_side {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates)
    (hne : ∀ p ∈ plates, p.1 ≠ []) (i : Fin D.sides) :
    ∃ k c, D.succ.SameCycle i k ∧ D.side k = some c := by
  obtain ⟨p, hp, off, m, hm, hi, hrow⟩ :=
    exists_block_plateRows plates 0 i (by simp [← h.rows_eq])
  simp only [Nat.zero_add] at hrow
  obtain ⟨e, hside, hsucc, hval⟩ := h.exists_sides hrow
  have hpos : 0 < p.1.length := List.length_pos_iff.2 (hne p hp)
  have hcyc : ∀ m : ℕ, ∀ hm : m < p.1.length + p.2,
      D.succ.SameCycle (e ⟨0, by omega⟩) (e ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => exact fun _ => .refl _ _
    | succ m ih =>
      intro hm
      have := hsucc ⟨m, by omega⟩
      simp only [Nat.mod_eq_of_lt hm] at this
      exact this ▸ (ih (by omega)).apply_right
  refine ⟨e ⟨0, by omega⟩, p.1[0], ?_, by rw [hside]; simp [hpos]⟩
  obtain rfl : i = e ⟨m, hm⟩ := Fin.ext (by rw [hval]; exact hi)
  exact (hcyc m hm).symm

/-- Every lake among plates is joined to a kept lake. -/
theorem IsFitting.exists_boundarySetoid_kept (hfit : D.IsFitting)
    (hglued : ∀ i, ∃ k c, D.succ.SameCycle i k ∧ D.side k = some c) {u : D.PlateDart}
    (hu : (C.plated D).kind (D.dartNumber u) = .lake) :
    ∃ d : D.kept, C.kind d.1 = .lake ∧
      (C.plated D).boundarySetoid (D.dartNumber u) (D.dartNumber (.old d)) := by
  have hcover : ∀ i b, ∃ d : D.kept, C.kind d.1 = .lake ∧
      (C.plated D).boundarySetoid (D.dartNumber (.cover i b)) (D.dartNumber (.old d)) := by
    intro i b
    obtain ⟨k, c, hk, hc⟩ := hglued i
    obtain ⟨d, hd, h⟩ := exists_boundarySetoid_old hc (hfit.kind_end k c hc) b
    exact ⟨d, hd, Setoid.trans' _ (boundarySetoid_cover hk b) h⟩
  rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
  · exact ⟨d, by rwa [plated_kind_apply] at hu, Setoid.refl' _ _⟩
  · have hi : D.side i = none := by
      simpa [plateKind] using hu
    obtain ⟨d, hd, h⟩ := hcover i false
    exact ⟨d, hd, Setoid.trans' _ (boundarySetoid_side hi j) h⟩
  · exact hcover i b

/-- **Plated components have lakes** when the old ones have. -/
theorem exists_lake_componentSetoid (hC : ∀ d, ∃ e, C.componentSetoid d e ∧ C.kind e = .lake)
    (z : Fin (C.plated D).size) :
    ∃ w, (C.plated D).componentSetoid z w ∧ (C.plated D).kind w = .lake := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hcover : ∀ i b, ¬ (C.plated D).componentSetoid z (D.dartNumber (.cover i b)) :=
    fun i b h => hno _ h ((plated_kind_apply _).trans rfl)
  have hnoSide : ∀ i j, ¬ (C.plated D).componentSetoid z (D.dartNumber (.side (i, j))) := by
    intro i j h
    refine hcover i false (Setoid.trans' _ h ?_)
    have h0 : (C.plated D).componentSetoid (D.dartNumber (.side (i, 0)))
        (D.dartNumber (.cover i false)) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inl (plated_flip_apply (D := D) (.side (i, 0))).symm))
    have step : ∀ j, (C.plated D).componentSetoid (D.dartNumber (.side (i, j)))
        (D.dartNumber (.side (i, j - 1))) := fun j =>
      componentSetoid_of_sameRegion ⟨1, by rw [zpow_one, plated_next_apply]; rfl⟩
    fin_cases j
    · exact h0
    · exact Setoid.trans' _ (step 1) h0
    · exact Setoid.trans' _ (step 2) (Setoid.trans' _ (step 1) h0)
    · exact Setoid.trans' _ (step 3) (Setoid.trans' _ (step 2) (Setoid.trans' _ (step 1) h0))
  let S : Fin C.size → Prop := fun x => ∃ hx : x ∈ D.kept,
    (C.plated D).componentSetoid z (D.dartNumber (.old ⟨x, hx⟩))
  obtain ⟨d, hd⟩ : ∃ d, S d := by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
    · exact ⟨d.1, d.2, Setoid.refl' _ _⟩
    · exact absurd (Setoid.refl' _ _) (hnoSide i j)
    · exact absurd (Setoid.refl' _ _) (hcover i b)
  obtain ⟨e, hde, he⟩ := hC d
  have hrot : ∀ x, S x → S (C.rot x) := fun x ⟨hx, h⟩ =>
    ⟨D.rot_mem x hx, Setoid.trans' _ h (Relation.EqvGen.rel _ _ (Or.inl (by
      rw [plated_rot_apply]
      exact congrArg D.dartNumber (congrArg PlateDart.old (Subtype.ext (by
        show C.rot x = C.rot (C.flip (C.flip x))
        rw [C.flip_flip]))))))⟩
  have hflip : ∀ x, S x → S (C.flip x) := fun x ⟨hx, h⟩ =>
    ⟨D.flip_mem x hx, Setoid.trans' _ h (Relation.EqvGen.rel _ _
      (Or.inr (Or.inl (plated_flip_apply (D := D) (.old ⟨x, hx⟩)).symm)))⟩
  have hglue : ∀ x, S x → S (C.glue x) := fun x ⟨hx, h⟩ => by
    have h' := Setoid.trans' _ h (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (plated_glue_apply (.old ⟨x, hx⟩)).symm)))
    by_cases hc : ∃ y, D.IsCorner y x
    · obtain ⟨⟨i, j⟩, hy⟩ := hc
      rw [D.plateGlue_corner hy] at h'
      exact absurd h' (hnoSide i j)
    · rw [D.plateGlue_old hx hc] at h'
      exact ⟨_, h'⟩
  suffices ∀ x y, C.componentSetoid x y → (S x ↔ S y) by
    obtain ⟨he', h⟩ := (this d e hde).1 hd
    exact hno _ h ((plated_kind_apply _).trans he)
  intro x y h
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl | rfl
    · exact ⟨hrot x, fun h => C.rot_rot_rot x ▸ hrot _ (hrot _ h)⟩
    · exact ⟨hflip x, fun h => C.flip_flip x ▸ hflip _ h⟩
    · exact ⟨hglue x, fun h => C.glue_glue x ▸ hglue _ h⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Kept darts of one plated component are of one old component** when the groups collapsed
into one plate are. -/
theorem componentSetoid_of_plated
    (h : ∀ i k c d, D.succ.SameCycle i k → D.side i = some c → D.side k = some d →
      C.componentSetoid (C.glue c) (C.glue d)) {x y : D.kept}
    (hxy : (C.plated D).componentSetoid (D.dartNumber (.old x)) (D.dartNumber (.old y))) :
    C.componentSetoid x y := by
  have : Nonempty (Quotient C.componentSetoid) := ⟨⟦x.1⟧⟩
  obtain ⟨ψ, hψold, hψcell, hψside⟩ := exists_cellFunction D
    (B := Quotient C.componentSetoid) (φ := fun d => ⟦d⟧)
    (fun d => ⟨Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))),
      Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))⟩)
    fun i k c d hik hc hd => Quotient.sound (h i k c d hik hc hd)
  have key : ∀ {x : Fin D.sides × Fin 4} {c : Fin C.size} (hx : D.IsCorner x c),
      ψ (.side x) = ψ (.old ⟨c, hx.mem⟩) := by
    rintro ⟨i, j⟩ c ⟨e, he, rfl⟩
    rw [hψside i e he j, hψold]
    refine Quotient.sound (Setoid.trans' _
      (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))))
      (componentSetoid_of_sameRegion ⟨((j : ℕ) : ℤ), ?_⟩))
    rw [zpow_natCast, Perm.coe_pow]
  have hψglue : ∀ u, ψ (D.plateGlue u) = ψ u := by
    intro u
    rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
    · by_cases h : ∃ x, D.IsCorner x d
      · obtain ⟨x, hx⟩ := h
        rw [D.plateGlue_corner hx]
        exact key hx
      · rw [D.plateGlue_old hd h, hψold, hψold]
        exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))))
    · rcases D.exists_isCorner_or_none x with ⟨c, hx⟩ | hn
      · rw [D.plateGlue_side hx]
        exact (key hx).symm
      · rw [D.plateGlue_side_none hn]
    · rfl
  have hcomp : ∀ z w, (C.plated D).componentSetoid z w →
      ψ (D.dartNumber.symm z) = ψ (D.dartNumber.symm w) := fun z w h => by
    induction h with
    | rel z w h =>
      obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
      rcases h with rfl | rfl | rfl
      · rw [plated_rot_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, (hψcell u).1]
      · rw [plated_flip_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, (hψcell u).2]
      · rw [plated_glue_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hψglue]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h' := hcomp _ _ hxy
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hψold, hψold] at h'
  exact Quotient.exact h'

end PlateData

namespace IsCollapseList

variable {V : Finset (Fin C.size)} {rs : List C.CapRecord} (hrs : C.IsCollapseList V rs)
  {D : C.PlateData} (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs))

include hrs

include hD in
/-- **Values of the plated corners give values of the old ones**: what has no jumps there and is
constant along lakes there gives on the old darts what has no jumps and is constant along lakes. -/
theorem exists_oldValue {A : Type} (hs : C.HasSteadyBridges) (hcap : C.IsVertexCapped)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hV : C.IsProductSet V) {G : D.PlateDart → A}
    (hrot : ∀ u, G (D.plateNext (D.plateFlip u)) = G u)
    (hglue : ∀ u, D.plateKind u = .glued → G (D.plateNext (D.plateGlue u)) = G u)
    (hlake : ∀ u, D.plateKind u = .lake → G (D.plateNext u) = G u) :
    ∃ F : Fin C.size → A, (∀ d, F (C.rot d) = F d) ∧
      (∀ d, C.kind d = .glued → F (C.next (C.glue d)) = F d) ∧
      (∀ d, C.kind d = .lake → F (C.next d) = F d) ∧
      ∀ d (h : d ∈ D.kept), F d = G (.old ⟨d, h⟩) := by
  obtain ⟨f, hfk, hfc, hfree⟩ := hrs.exists_groupHeights hs hcap hm hV hD
    (H := fun z => G (D.dartNumber.symm z))
    (fun z => by
      obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
      simp [PlateData.plated_rot_apply, hrot])
    fun z hz => by
      obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
      simp only [PlateData.plated_next_apply, Equiv.symm_apply_apply]
      exact hlake u ((PlateData.plated_kind_apply u).symm.trans hz)
  simp only [Equiv.symm_apply_apply] at hfk hfc
  refine ⟨f, fun d => ?_, fun d hkd => ?_, fun d hkd => ?_, hfk⟩
  · by_cases h : d ∈ D.kept
    · rw [hfk d h, hfk _ (D.rot_mem d h), ← hrot (.old ⟨d, h⟩)]
      exact congrArg G (congrArg PlateData.PlateDart.old (Subtype.ext (C.next_flip d).symm))
    · exact (hfree d h).1
  · by_cases hd : d ∈ D.kept
    · have e := hglue (.old ⟨d, hd⟩) hkd
      rw [hfk d hd, ← e]
      by_cases hx : ∃ x, D.IsCorner x d
      · obtain ⟨⟨i, j⟩, hx⟩ := hx
        have hp := hx.prev
        have e' : C.next (C.glue (C.next (C.next.symm d))) = C.glue (C.next.symm d) :=
          C.next_glue_next _ hp.kind_eq
        rw [Equiv.apply_symm_apply] at e'
        rw [D.plateGlue_corner hx, e', hfc _ _ hp]
        rfl
      · rw [D.plateGlue_old hd hx, hfk _ (D.next_mem (D.glue_mem d hd
          fun i e j he hc => hx ⟨(i, j), e, he, hc⟩))]
        rfl
    · by_cases hg : C.glue d ∈ D.kept
      · obtain ⟨x, hx⟩ : ∃ x, D.IsCorner x (C.glue d) := by
          by_contra hx
          exact hd (C.glue_glue d ▸ D.glue_mem _ hg fun i e j he hc => hx ⟨(i, j), e, he, hc⟩)
        have e := hfc x _ hx
        rw [C.glue_glue] at e
        rw [e, hfk _ (D.next_mem hg), ← hglue (.side x) (D.plateKind_side hx),
          D.plateGlue_side hx]
        rfl
      · exact (hfree d hd).2.2 hkd hg
  · by_cases h : d ∈ D.kept
    · rw [hfk d h, hfk _ (D.next_mem h)]
      exact hlake (.old ⟨d, h⟩) hkd
    · exact (hfree d h).2.1 (by simp [hkd])

include hD in
/-- **Plates keep the boundary connected.** -/
theorem hasConnectedBoundary_plated (hs : C.HasSteadyBridges) (hcap : C.IsVertexCapped)
    (hsep : C.HasSeparateCaps)
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hV : C.IsProductSet V) (hC : C.HasConnectedBoundary) (hfit : D.IsFitting) :
    (C.plated D).HasConnectedBoundary := by
  refine ⟨PlateData.exists_lake_componentSetoid hC.1, fun z w hz hw hzw => ?_⟩
  have hglued := hD.exists_cycle_side fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact List.map_eq_nil_iff.not.2 (hrs.out_ne_nil hk)
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective w
  obtain ⟨⟨x, hx⟩, hkx, hux⟩ := hfit.exists_boundarySetoid_kept hglued hz
  obtain ⟨⟨y, hy⟩, hky, hvy⟩ := hfit.exists_boundarySetoid_kept hglued hw
  refine Setoid.trans' _ hux (Setoid.trans' _ ?_ (Setoid.symm' _ hvy))
  have hxy : C.componentSetoid x y := by
    refine PlateData.componentSetoid_of_plated (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (fun i m c d him hc hd => ?_)
      (Setoid.trans' _ (Setoid.symm' _ (componentSetoid_of_boundarySetoid hux))
        (Setoid.trans' _ hzw (componentSetoid_of_boundarySetoid hvy)))
    obtain ⟨p, hp, hall⟩ := hD.exists_plate i
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hall i c (.refl _ _) hc)
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 (hall m d him hd)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have : Nonempty (Quotient C.componentSetoid) := ⟨⟦o⟧⟩
    rw [C.glue_glue, C.glue_glue]
    exact Quotient.exact ((hrs.collapsible _ (List.getElem_mem hk)).eq_of_invariant
      (φ := fun d => (⟦d⟧ : Quotient C.componentSetoid))
      (fun d => ⟨Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))),
        Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))⟩)
      (fun d _ _ => Quotient.sound (Setoid.symm' _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))))) ho ho')
  -- the value of a boundary component, carried to the old corners
  obtain ⟨χ, hχrot, hχglue, hχlake⟩ := exists_boundaryCorner (C := C.plated D)
    (hfit.hasSteadyBridges_plated hs) (PlateData.isVertexCapped_plated hcap)
    (hfit.hasSeparateCaps_plated hs hsep) (D.dartNumber (.old ⟨x, hx⟩))
  obtain ⟨F, hFrot, hFglue, hFnext, hFold⟩ := hrs.exists_oldValue hD hs hcap hm hV
    (G := fun u => χ (D.dartNumber u))
    (fun u => propext (by simpa only [PlateData.plated_rot_apply] using hχrot (D.dartNumber u)))
    (fun u hu => propext (by
      simpa only [PlateData.plated_glue_apply, PlateData.plated_next_apply] using
        hχglue (D.dartNumber u) ((PlateData.plated_kind_apply u).trans hu)))
    (fun u hu => propext (by
      have hl := (PlateData.plated_kind_apply u).trans hu
      have hl' : (C.plated D).kind ((C.plated D).next (D.dartNumber u)) = .lake :=
        ((C.plated D).kind_next _).trans hl
      have hb := boundarySetoid_next hl
      rw [← PlateData.plated_next_apply, hχlake _ hl', hχlake _ hl]
      exact ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ hb), fun h => Setoid.trans' _ h hb⟩))
  have hvert : ∀ p q, C.vertexSetoid p q → F p = F q := fun p q h => by
    induction h with
    | rel p q h =>
      rcases h with rfl | ⟨hk, rfl⟩
      exacts [(hFrot p).symm, (hFglue p hk).symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hbound : ∀ p q, C.boundarySetoid p q → F p = F q := fun p q h => by
    induction h with
    | rel p q h =>
      obtain ⟨hp, hq, rfl | rfl⟩ := h
      · exact (hFnext p hp).symm
      · exact (hvert _ _ (vertexSetoid_next_boundaryMate (by simp [hp]))).trans (hFnext _ hq)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h := hbound x y (hC.2 x y hkx hky hxy)
  rw [hFold x hx, hFold y hy] at h
  have hxk := (PlateData.plated_kind_apply (D := D) (.old ⟨x, hx⟩)).trans hkx
  have hyk := (PlateData.plated_kind_apply (D := D) (.old ⟨y, hy⟩)).trans hky
  exact (hχlake _ hyk).1 ((iff_of_eq h).1 ((hχlake _ hxk).2 (Setoid.refl' _ _)))

end IsCollapseList

end NormalSurfaces.Knottedness.PatternedComplex
