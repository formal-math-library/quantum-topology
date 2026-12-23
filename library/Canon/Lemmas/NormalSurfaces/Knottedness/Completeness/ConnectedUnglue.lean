/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.BoundaryJoins
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.ConnectedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# Ungluing keeps the boundary connected

In an exact complex with connected boundary let glued regions be unglued, each of which is joined
along the new boundary to an old lake.  If two old lakes of one new component were on different
boundary components, the number saying whether a corner is on the first would be the level of a
closed surface in the old complex.  Its class is zero, so up to a function of the cells it is a
function of the old vertices, which is constant along the old boundary; and the function of the
cells is constant on the new component, as the level jumps only at unglued regions.

## Main results

* `PatternedComplex.IsUngluable.hasConnectedBoundary`.
* `PatternedComplex.IsUngluable.exists_lake_boundarySetoid`: regions beside old lakes reach them.
* `PatternedComplex.IsClosedList.hasConnectedBoundary`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace IsUngluable

variable {W : Finset (Fin C.size)} (hW : C.IsUngluable W)

include hW in
/-- An old lake stays. -/
theorem kind_unglue_of_lake {d : Fin C.size} (h : C.kind d = .lake) :
    (C.unglue hW).kind d = .lake := by
  rw [kind_unglue_of_not_mem hW (hW.not_mem (by simp [h])), h]

include hW in
/-- **An unglued region with an old lake beside it reaches that lake along the new boundary.** -/
theorem exists_lake_boundarySetoid
    (h : ∀ d ∈ W, ∃ e, C.SameRegion d e ∧ C.kind (C.flip e) = .lake) {d : Fin C.size}
    (hd : d ∈ W) : ∃ e, C.kind e = .lake ∧ (C.unglue hW).boundarySetoid d e := by
  obtain ⟨e, hde, he⟩ := h d hd
  have he' : e ∈ W := by
    obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
    clear he
    induction n with
    | zero => exact hd
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hW.next_mem _ (ih ⟨n, by simp⟩)
  exact ⟨_, he, Setoid.trans' _
    (boundarySetoid_of_sameRegion (C := C.unglue hW) (kind_unglue_of_mem hW hd) hde)
    (boundarySetoid_flip (C := C.unglue hW) (kind_unglue_of_mem hW he')
      (hW.kind_unglue_of_lake he))⟩

open scoped Classical in
/-- Whether the corner of a dart holds a lake of the boundary component of a given dart. -/
noncomputable def onCorner (a d : Fin C.size) : ZMod 2 :=
  if ∃ x, C.rot.SameCycle d x ∧ (C.unglue hW).kind x = .lake ∧ (C.unglue hW).boundarySetoid a x
  then 1 else 0

variable {a : Fin C.size}

/-- The corner of a dart has one value. -/
theorem onCorner_rot (d : Fin C.size) : hW.onCorner a (C.rot d) = hW.onCorner a d := by
  classical
  exact if_congr (exists_congr fun x => by rw [Perm.sameCycle_apply_left]) rfl rfl

/-- At a lake the value says whether it is on the component. -/
theorem onCorner_eq_of_lake {d : Fin C.size} (hd : (C.unglue hW).kind d = .lake) :
    hW.onCorner a d =
      (open Classical in if (C.unglue hW).boundarySetoid a d then 1 else 0) := by
  classical
  exact if_congr ⟨fun ⟨x, hdx, hx, h⟩ => Setoid.trans' _ h
    (Setoid.symm' _ (boundarySetoid_of_sameCycle_rot (C := C.unglue hW) hd hx hdx)),
    fun h => ⟨d, .refl _ _, hd, h⟩⟩ rfl rfl

/-- Along a lake the value is constant. -/
theorem onCorner_next_of_lake {d : Fin C.size} (hd : (C.unglue hW).kind d = .lake) :
    hW.onCorner a (C.next d) = hW.onCorner a d := by
  classical
  have hn : (C.unglue hW).kind (C.next d) = .lake := ((C.unglue hW).kind_next d).trans hd
  have h : (C.unglue hW).boundarySetoid d (C.next d) :=
    Relation.EqvGen.rel _ _ ⟨hd, hn, Or.inl rfl⟩
  rw [hW.onCorner_eq_of_lake hn, hW.onCorner_eq_of_lake hd]
  exact if_congr ⟨fun h' => Setoid.trans' _ h' (Setoid.symm' _ h),
    fun h' => Setoid.trans' _ h' h⟩ rfl rfl

variable (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)
  (hseam : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap)
  (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap)
include hseam hcap

/-- A cap is on no component. -/
theorem onCorner_eq_zero_of_cap {d : Fin C.size} (hd : C.kind d = .cap) :
    hW.onCorner a d = 0 := by
  classical
  refine if_neg fun ⟨x, hdx, hx, _⟩ => ?_
  have hsep : ∀ z, (C.unglue hW).kind z = .lake → C.kind (C.flip z) ≠ .cap := fun z hz => by
    by_cases h : z ∈ W
    · exact hcap z h
    · exact hseam z (by rwa [kind_unglue_of_not_mem hW h] at hz)
  rcases sameCycle_rot_iff.1 hdx with rfl | rfl | rfl
  · rw [kind_unglue_of_not_mem hW (hW.not_mem (by simp [hd])), hd] at hx
    cases hx
  · have h₁ : (C.unglue hW).kind (C.flip d) = .lake :=
      (kind_rot (C := C.unglue hW) d).symm.trans hx
    exact hsep _ h₁ (by rw [C.flip_flip, hd])
  · exact hsep _ hx (by rw [← kind_rot, C.rot_rot_rot, hd])

include hs hc in
/-- Across a glued region that stays the value is kept. -/
theorem onCorner_next_glue {d : Fin C.size} (hd : C.kind d = .glued) (hdW : d ∉ W) :
    hW.onCorner a (C.next (C.glue d)) = hW.onCorner a d := by
  classical
  have key : ∀ d, C.kind d = .glued → d ∉ W → C.kind (C.rot d) ≠ .glued →
      hW.onCorner a (C.next (C.glue d)) = hW.onCorner a d := by
    intro d hd hdW hr
    have e : C.rot (C.rot (C.next (C.glue d))) = C.flip (C.glue d) := by
      rw [next_apply, C.rot_rot_rot]
    have hk : C.kind (C.flip (C.glue d)) = C.kind (C.flip d) := hs d hd
    rw [← hW.onCorner_rot d, ← hW.onCorner_rot (C.next (C.glue d)),
      ← hW.onCorner_rot (C.rot (C.next (C.glue d))), e]
    rcases hkind : C.kind (C.rot d) with _ | _ | _
    · exact absurd hkind hr
    · rw [kind_rot] at hkind
      have h₁ := hW.kind_unglue_of_lake hkind
      have h₂ := hW.kind_unglue_of_lake (hk.trans hkind)
      have h₃ : (C.unglue hW).boundarySetoid (C.flip d) (C.flip (C.glue d)) := by
        refine Relation.EqvGen.rel _ _ ⟨h₁, h₂, Or.inr ?_⟩
        refine ((eq_or_eq_boundaryMate (C := C.unglue hW) (by simp [h₁]) (by simp [h₂])
          ?_).resolve_left fun he => (C.glue_ne_iff d).2 hd (C.flip.injective he))
        refine Setoid.trans' _ (circleSetoid_left (C.unglue hW).flip _ _) ?_
        have : (C.unglue hW).flip (C.flip d) = d := C.flip_flip d
        rw [this]
        refine Setoid.trans' _ (circleSetoid_right _ (C.unglue hW).glue _) ?_
        rw [glue_unglue, if_neg hdW]
        exact circleSetoid_left (C.unglue hW).flip _ _
      rw [← C.next_flip d, hW.onCorner_next_of_lake h₁, hW.onCorner_eq_of_lake h₁,
        hW.onCorner_eq_of_lake h₂]
      exact if_congr ⟨fun h' => Setoid.trans' _ h' (Setoid.symm' _ h₃),
        fun h' => Setoid.trans' _ h' h₃⟩ rfl rfl
    · rw [hW.onCorner_eq_zero_of_cap hseam hcap hkind,
        hW.onCorner_eq_zero_of_cap hseam hcap (hk.trans ((kind_rot d).symm.trans hkind))]
  by_cases hr : C.kind (C.rot d) = .glued
  · -- the same from the other side
    have hr' : C.kind (C.rot (C.next (C.glue d))) ≠ .glued := by
      rw [hs.kind_rot_next_glue hd]
      rcases hc d with h | h | h
      exacts [absurd hd h, absurd hr h, h]
    have hW' : C.next (C.glue d) ∉ W := fun h =>
      hdW ((hW.glue_mem_iff d).1 ((hW.next_mem_iff _).1 h))
    have h := key _ (kind_next_glue hd) hW' hr'
    have e : C.next (C.glue (C.next (C.glue d))) = d := by
      have := C.next_glue_next (C.glue d) (by rw [C.kind_glue, hd])
      rwa [C.glue_glue] at this
    rw [e] at h
    exact h.symm
  · exact key d hd hdW hr

include hs hc in
/-- The values at the corners are the level of a closed surface. -/
theorem isClosedLevel_onCorner : C.IsClosedLevel (hW.onCorner a) where
  apply_rot := hW.onCorner_rot
  jump_next d hd := by
    have hd' : C.kind (C.next d) = .glued := (C.kind_next d).trans hd
    rw [levelJump_of_glued hd, levelJump_of_glued hd']
    by_cases h : d ∈ W
    · have h₁ : C.next (C.glue (C.next d)) = C.glue d := C.next_glue_next d hd
      rw [h₁, hW.onCorner_next_of_lake (kind_unglue_of_mem hW (hW.glue_mem d h)),
        hW.onCorner_next_of_lake (kind_unglue_of_mem hW h)]
    · rw [hW.onCorner_next_glue hs hc hseam hcap hd h,
        hW.onCorner_next_glue hs hc hseam hcap hd' (fun e => h ((hW.next_mem_iff d).1 e)),
        sub_self, sub_self]
  apply_next_cap d hd := by
    rw [hW.onCorner_eq_zero_of_cap hseam hcap hd,
      show hW.onCorner a (C.next d) = 0 from
        hW.onCorner_eq_zero_of_cap hseam hcap ((C.kind_next d).trans hd)]
  apply_next_lake d hd := hW.onCorner_next_of_lake (hW.kind_unglue_of_lake hd)

omit hseam hcap in
/-- Components after ungluing are in components before. -/
theorem componentSetoid_of_unglue {u v : Fin C.size}
    (h : (C.unglue hW).componentSetoid u v) : C.componentSetoid u v := by
  have hup : ∀ u : Fin C.size, C.componentSetoid u (hW.keptGlue u) := fun u => by
    rw [hW.keptGlue_apply]
    split_ifs
    exacts [Setoid.refl' _ _, Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))]
  induction h with
  | rel u v h =>
    rcases h with h | h | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
    · exact hup u
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

include hs hc in
/-- **Ungluing keeps the boundary connected** when every new lake reaches an old one. -/
theorem hasConnectedBoundary (hexact : C.IsExact (ZMod 2)) (hC : C.HasConnectedBoundary)
    (hreach : ∀ d ∈ W, ∃ e, C.kind e = .lake ∧ (C.unglue hW).boundarySetoid d e) :
    (C.unglue hW).HasConnectedBoundary := by
  classical
  refine ⟨fun (d : Fin C.size) => ?_, fun (d e : Fin C.size) hd he hde => ?_⟩
  · by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨e, hde, he⟩ := hC.1 d
    suffices ∀ x y, C.componentSetoid x y →
        ((C.unglue hW).componentSetoid d x ↔ (C.unglue hW).componentSetoid d y) from
      hno e ((this d e hde).1 (Setoid.refl' _ _)) (hW.kind_unglue_of_lake he)
    intro x y hxy
    induction hxy with
    | rel x y h =>
      have hU : ∀ {p q : Fin C.size}, q = C.rot p ∨ q = C.flip p ∨ q = hW.keptGlue p →
          ((C.unglue hW).componentSetoid d p ↔ (C.unglue hW).componentSetoid d q) := fun h =>
        ⟨fun h' => Setoid.trans' _ h' (Relation.EqvGen.rel _ _ h),
          fun h' => Setoid.trans' _ h' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))⟩
      rcases h with h | h | rfl
      · exact hU (Or.inl h)
      · exact hU (Or.inr (Or.inl h))
      · by_cases hx : x ∈ W
        · exact iff_of_false (fun h => hno x h (kind_unglue_of_mem hW hx))
            fun h => hno _ h (kind_unglue_of_mem hW (hW.glue_mem x hx))
        · exact hU (Or.inr (Or.inr (by rw [hW.keptGlue_apply, if_neg hx])))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- old lakes suffice
  have old : ∀ z, (C.unglue hW).kind z = .lake →
      ∃ x, C.kind x = .lake ∧ (C.unglue hW).boundarySetoid z x := fun z hz => by
    by_cases h : z ∈ W
    · exact hreach z h
    · exact ⟨z, by rwa [kind_unglue_of_not_mem hW h] at hz, Setoid.refl' _ _⟩
  obtain ⟨x, hx, hdx⟩ := old d hd
  obtain ⟨y, hy, hey⟩ := old e he
  refine Setoid.trans' _ hdx (Setoid.trans' _ ?_ (Setoid.symm' _ hey))
  by_contra hxy
  obtain ⟨φ, hφ, hjump⟩ := hexact _ (hW.isClosedLevel_onCorner (a := x) hs hc hseam hcap)
  have hglue : ∀ z, C.kind z = .glued →
      hW.onCorner x (C.next (C.glue z)) - hW.onCorner x z = φ (C.glue z) - φ z := fun z hz => by
    have h := congrFun hjump z
    rwa [levelJump_of_glued hz, levelJump_of_glued hz, hφ.apply_next] at h
  -- the function of the cells is constant on the new component
  have hkept : ∀ u : Fin C.size, φ u = φ (hW.keptGlue u) := fun u => by
    rw [hW.keptGlue_apply]
    split_ifs with hu
    · rfl
    · by_cases hk : C.kind u = .glued
      · have h := hglue u hk
        rw [hW.onCorner_next_glue hs hc hseam hcap hk hu, sub_self] at h
        exact (sub_eq_zero.1 h.symm).symm
      · rw [C.glue_eq_self hk]
  have hcell : ∀ u v, (C.unglue hW).componentSetoid u v → φ u = φ v := fun u v h => by
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl | rfl
      · exact (hφ u).1.symm
      · exact (hφ u).2.symm
      · exact hkept u
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- their difference is a function of the old vertices
  have hvert : ∀ u v, C.vertexSetoid u v →
      hW.onCorner x u - φ u = hW.onCorner x v - φ v := fun u v h => by
    induction h with
    | rel u v h =>
      rcases h with rfl | ⟨hk, rfl⟩
      · rw [hW.onCorner_rot, (hφ u).1]
      · rw [hφ.apply_next, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub]
        exact hglue u hk
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hold : ∀ u v, C.boundarySetoid u v →
      hW.onCorner x u - φ u = hW.onCorner x v - φ v := fun u v h => by
    have hnext : ∀ u, C.kind u = .lake →
        hW.onCorner x (C.next u) - φ (C.next u) = hW.onCorner x u - φ u := fun u hu => by
      rw [hW.onCorner_next_of_lake (hW.kind_unglue_of_lake hu), hφ.apply_next]
    induction h with
    | rel u v h =>
      obtain ⟨hu, hv, rfl | rfl⟩ := h
      · exact (hnext u hu).symm
      · exact (hvert _ _ (vertexSetoid_next_boundaryMate (by simp [hu]))).trans (hnext _ hv)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hcomp : (C.unglue hW).componentSetoid x y :=
    Setoid.trans' _ (Setoid.symm' _ (componentSetoid_of_boundarySetoid hdx))
      (Setoid.trans' _ hde (componentSetoid_of_boundarySetoid hey))
  have hC' : C.componentSetoid x y := hW.componentSetoid_of_unglue hcomp
  have h := hold x y (hC.2 x y hx hy hC')
  rw [hcell x y hcomp, sub_left_inj,
    (hW.onCorner_eq_of_lake (hW.kind_unglue_of_lake hx)).trans (if_pos (Setoid.refl' _ _)),
    (hW.onCorner_eq_of_lake (hW.kind_unglue_of_lake hy)).trans (if_neg hxy)] at h
  exact one_ne_zero h

end IsUngluable

/-- **A closed list of darts keeps the boundary connected.** -/
theorem IsClosedList.hasConnectedBoundary {L : List (Fin C.size)} (h : C.IsClosedList L)
    (hC : C.HasConnectedBoundary) : (C.restrict L h).HasConnectedBoundary := by
  have hmate : ∀ i : Fin L.length, C.kind (L.get i) = .lake →
      L.get ((C.restrict L h).boundaryMate i) = C.boundaryMate (L.get i) := fun i hi => by
    have hne : (C.restrict L h).kind i ≠ .glued := by rw [restrict_kind, hi]; simp
    refine ((eq_or_eq_boundaryMate (hi.trans_ne (by decide))
      (kind_boundaryMate_ne (C := C.restrict L h) hne) ?_).resolve_left fun e => ?_)
    · exact (h.circleSetoid_placePerm_iff h.flip_mem_iff h.glue_mem_iff i _).1
        (circleSetoid_boundaryMate (C := C.restrict L h) i)
    · exact boundaryMate_ne hne (h.get_injective e)
  have hmem : ∀ {d e : Fin C.size}, C.componentSetoid d e → (d ∈ L ↔ e ∈ L) := fun hde => by
    induction hde with
    | rel x y e =>
      rcases e with rfl | rfl | rfl
      exacts [(h.rot_mem_iff x).symm, (h.flip_mem_iff x).symm, (h.glue_mem_iff x).symm]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have place : ∀ (i : Fin L.length) {e : Fin C.size} (he : e ∈ L), L.get i = e →
      h.placeEquiv ⟨e, he⟩ = i := fun i e he hie =>
    h.get_injective ((h.get_placeEquiv _).trans hie.symm)
  have comp : ∀ {d e}, C.componentSetoid d e → ∀ (hd : d ∈ L) (he : e ∈ L),
      (C.restrict L h).componentSetoid (h.placeEquiv ⟨d, hd⟩) (h.placeEquiv ⟨e, he⟩) := by
    intro d e hde
    induction hde with
    | rel x y e =>
      intro hx hy
      refine Relation.EqvGen.rel _ _ ?_
      rcases e with rfl | rfl | rfl
      · exact Or.inl (place _ hy (by rw [get_restrict_rot, h.get_placeEquiv]))
      · exact Or.inr (Or.inl (place _ hy (by rw [get_restrict_flip, h.get_placeEquiv])))
      · exact Or.inr (Or.inr (place _ hy (by rw [get_restrict_glue, h.get_placeEquiv])))
    | refl => exact fun _ _ => Setoid.refl' _ _
    | symm _ _ _ ih => exact fun hx hy => Setoid.symm' _ (ih hy hx)
    | trans x y z hxy _ ih ih' =>
      exact fun hx hz => Setoid.trans' _ (ih hx ((hmem hxy).1 hx)) (ih' ((hmem hxy).1 hx) hz)
  have bound : ∀ {d e}, C.boundarySetoid d e → (d ∈ L ↔ e ∈ L) ∧ ∀ (hd : d ∈ L) (he : e ∈ L),
      (C.restrict L h).boundarySetoid (h.placeEquiv ⟨d, hd⟩) (h.placeEquiv ⟨e, he⟩) := by
    intro d e hde
    induction hde with
    | rel x y e =>
      refine ⟨hmem (componentSetoid_of_boundarySetoid (Relation.EqvGen.rel _ _ e)),
        fun hx hy => Relation.EqvGen.rel _ _ ⟨?_, ?_, ?_⟩⟩
      · rw [restrict_kind, h.get_placeEquiv]; exact e.1
      · rw [restrict_kind, h.get_placeEquiv]; exact e.2.1
      · rcases e.2.2 with rfl | rfl
        · exact Or.inl (place _ hy (by rw [h.get_next, h.get_placeEquiv]))
        · exact Or.inr (place _ hy (by
            rw [hmate _ (by rw [h.get_placeEquiv]; exact e.1), h.get_placeEquiv]))
    | refl => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hx hy => Setoid.symm' _ (ih.2 hy hx)⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1,
        fun hx hz => Setoid.trans' _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩
  have self : ∀ i : Fin L.length, h.placeEquiv ⟨L.get i, List.get_mem L i⟩ = i :=
    fun i => place i _ rfl
  refine ⟨fun (i : Fin L.length) => ?_, fun (i j : Fin L.length) hi hj hij => ?_⟩
  · obtain ⟨e, he, hk⟩ := hC.1 (L.get i)
    have heL := (hmem he).1 (List.get_mem L i)
    refine ⟨h.placeEquiv ⟨e, heL⟩, self i ▸ comp he _ heL, ?_⟩
    rw [restrict_kind, h.get_placeEquiv]
    exact hk
  · rw [restrict_kind] at hi hj
    have hcomp : C.componentSetoid (L.get i) (L.get j) := by
      clear hi hj
      induction hij with
      | rel x y e =>
        refine Relation.EqvGen.rel _ _ ?_
        rcases e with rfl | rfl | rfl
        exacts [Or.inl (get_restrict_rot h x), Or.inr (Or.inl (get_restrict_flip h x)),
          Or.inr (Or.inr (get_restrict_glue h x))]
      | refl => exact Setoid.refl' _ _
      | symm _ _ _ ih => exact Setoid.symm' _ ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    have := (bound (hC.2 _ _ hi hj hcomp)).2 (List.get_mem L i) (List.get_mem L j)
    rwa [self, self] at this

end NormalSurfaces.Knottedness.PatternedComplex
