/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ProductCap.Count
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ProductCap.Faces

/-!
# A product over a disc is a cap

Let a complex consist of prisms over a disc, with full ends and as many marked verticals as a plate
has, and let an outer chain run along sides. Then the lakes are the two ends, each a disc, and the
sides at lakes, which the marked verticals cut into the chain and the sides of the plate. So the
complex is a cap: the ends lie on the two sides of the chain and share no mark, and the marks meet
in threes exactly at the two ends of each marked vertical.

## Main results

* `PatternedComplex.IsProductSet.isCap`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {top : Fin C.size → Bool}

/-- The marked verticals of the rim that point one way. -/
private def rimMarks (C : PatternedComplex) (V : Finset (Fin C.size)) (top : Fin C.size → Bool)
    (c : Bool) : Finset (Fin C.size) :=
  V.filter fun u => (C.kind u = .lake ∧ C.mark u = true) ∧ top u = c

/-- Membership among the marked verticals of the rim that point one way. -/
private theorem mem_rimMarks {c : Bool} {u : Fin C.size} :
    u ∈ C.rimMarks V top c ↔ C.IsRimVertical V top c u ∧ C.mark u = true := by
  simp only [rimMarks, Finset.mem_filter, IsRimVertical]
  tauto

/-- A mark ends its own run. -/
private theorem runEnd_of_mark {u : Fin C.size} (hu : C.mark u = true) : C.runEnd u = some u :=
  firstOnWay_of_mem (σ := C.boundaryNext) (p := fun x => C.mark x = true) hu

/-- Without a mark the run goes on. -/
private theorem runEnd_boundaryNext {u : Fin C.size} (hu : ¬ C.mark u = true) :
    C.runEnd (C.boundaryNext u) = C.runEnd u :=
  firstOnWay_apply (σ := C.boundaryNext) (p := fun x => C.mark x = true) hu

/-- The vertical of a region of a chain of sides. -/
private def chainVert (C : PatternedComplex) (o : Fin C.size) : Fin C.size :=
  C.next (C.next (C.next o))

namespace IsProductPart

variable (h : C.IsProductPart V top)
include h

variable (htop : ∀ v ∈ V, C.kind v = .glued → top (C.glue v) = !top v)
include htop

/-! #### The faces at a chain -/

/-- The marked verticals pointing one way are half of all. -/
private theorem two_mul_card_rimMarks (c : Bool) :
    2 * (C.rimMarks V top c).card = C.verticalMarks V := by
  classical
  have hcard : (C.rimMarks V top c).card =
      (V.filter fun u => (C.kind u = .lake ∧ C.mark u = true) ∧ ¬ top u = c).card := by
    refine Finset.card_nbij' C.boundaryMate C.boundaryMate (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => boundaryMate_boundaryMate u) fun u _ => boundaryMate_boundaryMate u <;>
    simp only [rimMarks, Finset.mem_coe, Finset.mem_filter] at hu ⊢ <;>
    obtain ⟨hu, ⟨hk, hmu⟩, ht⟩ := hu <;>
    obtain ⟨h₁, h₂⟩ := h.boundaryMate_lake hu hk <;>
    refine ⟨h₁, ⟨h₂, (mark_boundaryMate u).trans hmu⟩, ?_⟩ <;>
    rw [h.top_boundaryMate htop hu hk] <;> revert ht <;> cases top u <;> cases c <;> simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := V.filter fun u => C.kind u = .lake ∧ C.mark u = true) (fun u => top u = c)
  simp only [Finset.filter_filter] at hsplit
  rw [verticalMarks, two_mul]
  conv_lhs => arg 2; rw [hcard]
  exact hsplit

/-- Darts of one face at ends are at one end. -/
private theorem isEndAt_inj {b b' : Bool} {x y : Fin C.size} (hx : C.IsEndAt V top b x)
    (hy : C.IsEndAt V top b' y) (hxy : C.faceSetoid x y) : b = b' := by
  obtain ⟨u, -, e, hb⟩ := (h.isEndAt_iff_of_faceSetoid htop hxy).1 hx
  obtain ⟨w, -, e', hb'⟩ := hy
  rw [← hb, ← hb', C.endRim.injective (e.symm.trans e')]

/-- No end shares a face with a run. -/
private theorem not_faceSetoid_of_isRunAt {b c : Bool} {L : Option (Fin C.size)} {x y : Fin C.size}
    (hx : C.IsEndAt V top b x) (hy : C.IsRunAt V top c L y) : ¬ C.faceSetoid x y := fun hxy => by
  obtain ⟨u, hu, rfl, -⟩ := (h.isEndAt_iff_of_faceSetoid htop hxy).1 hx
  obtain ⟨w, hw, hs, -⟩ := hy
  rcases h.sameRegion_cases hw.1 hs with e | e | e | e
  · exact h.endRim_not_mem u hu (e ▸ hw.1)
  · exact h.next_ne_endRim hw.1 hu e.symm
  · exact h.endRim_not_mem u hu (e ▸ h.opposite_mem _ hw.1)
  · exact h.next_ne_endRim (h.opposite_mem _ hw.1) hu e.symm

/-- Darts of one face at sides are in one run. -/
private theorem isRunAt_inj {c : Bool} {L L' : Option (Fin C.size)} {x y : Fin C.size}
    (hx : C.IsRunAt V top c L x) (hy : C.IsRunAt V top c L' y) (hxy : C.faceSetoid x y) :
    L = L' := by
  obtain ⟨u, hu, hs, e⟩ := (h.isRunAt_iff_of_faceSetoid htop hxy).1 hx
  obtain ⟨w, hw, hs', e'⟩ := hy
  rcases h.eq_or_eq_opposite_of_sameRegion hu.1 hw.1 (hs.trans hs'.symm) with rfl | rfl
  · exact e.symm.trans e'
  · have := hw.2.2
    rw [h.top_opposite _ hu.1, hu.2.2] at this
    cases c <;> simp at this

/-- An end is one face. -/
private theorem faceSetoid_of_isEndAt (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hconn : C.IsBaseConnected V) {b : Bool} {x y : Fin C.size} (hx : C.IsEndAt V top b x)
    (hy : C.IsEndAt V top b y) : C.faceSetoid x y := by
  obtain ⟨u, hu, rfl, hb⟩ := hx
  obtain ⟨w, hw, rfl, hb'⟩ := hy
  exact h.faceSetoid_endRim htop hall hsep hconn hu hw (hb.trans hb'.symm)

/-- A run is one face. -/
private theorem faceSetoid_of_isRunAt (hall : ∀ u, u ∈ C.productDarts V)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {c : Bool}
    {L : Option (Fin C.size)} {x y : Fin C.size} (hx : C.IsRunAt V top c L x)
    (hy : C.IsRunAt V top c L y) : C.faceSetoid x y := by
  obtain ⟨u, hu, hs, e⟩ := hx
  obtain ⟨w, hw, hs', e'⟩ := hy
  exact Setoid.trans' _ (Setoid.symm' _ (PatternedComplex.faceSetoid_of_sameRegion hu.2.1 hs))
    (Setoid.trans' _ (h.faceSetoid_of_runEnd htop hall hconn hone hu hw (e.trans e'.symm))
      (PatternedComplex.faceSetoid_of_sameRegion hw.2.1 hs'))

omit htop in
/-- A lake is at an end or in a run. -/
private theorem isEndAt_or_isRunAt (hall : ∀ u, u ∈ C.productDarts V) (c : Bool) {d : Fin C.size}
    (hd : C.kind d = .lake) :
    (∃ b, C.IsEndAt V top b d) ∨
      ∃ w, C.IsRimVertical V top c w ∧ C.IsRunAt V top c (C.runEnd w) d := by
  obtain ⟨u, hu, e | e | e⟩ := h.exists_form hall d
  rotate_right
  · exact .inl ⟨top u, u, hu, e, rfl⟩
  all_goals
    have hreg : C.SameRegion u d := by
      first | exact e ▸ Perm.SameCycle.refl _ _ | exact e ▸ ⟨1, rfl⟩
    have huk : C.kind u = .lake := (C.kind_eq_of_sameRegion hreg).symm.trans hd
    by_cases ht : top u = c
    · exact .inr ⟨u, ⟨hu, huk, ht⟩, u, ⟨hu, huk, ht⟩, hreg, rfl⟩
    · have hR : C.IsRimVertical V top c (C.opposite u) := by
        refine ⟨h.opposite_mem u hu, (C.kind_opposite u).trans huk, ?_⟩
        rw [h.top_opposite u hu]
        revert ht
        cases top u <;> cases c <;> simp
      exact .inr ⟨_, hR, _, hR, (Perm.SameCycle.symm ⟨2, by rw [zpow_two]; rfl⟩).trans hreg, rfl⟩

/-- The two ends and one dart for each run are all the faces, once each. -/
private theorem faces_of_runs (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {c : Bool}
    {n f a : Fin C.size} {L : Option (Fin C.size)}
    (rest : List (Option (Fin C.size) × Fin C.size)) (hn : C.IsEndAt V top c n)
    (hf : C.IsEndAt V top (!c) f) (hruns : ∀ p ∈ (L, a) :: rest, C.IsRunAt V top c p.1 p.2)
    (hnd : (L :: rest.map Prod.fst).Nodup)
    (hcov : ∀ w, C.IsRimVertical V top c w → C.runEnd w ∈ L :: rest.map Prod.fst) :
    (a :: n :: f :: rest.map Prod.snd).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
      ∀ d, C.kind d = .lake → ∃ x ∈ a :: n :: f :: rest.map Prod.snd, C.faceSetoid x d := by
  set xs := ((L, a) :: rest).map Prod.snd
  have hperm : ([n, f] ++ xs).Perm (a :: n :: f :: rest.map Prod.snd) := List.perm_middle
  have hend : ∀ b x, C.IsEndAt V top b x → ∀ y ∈ xs, ¬ C.faceSetoid x y := fun b x hx y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact h.not_faceSetoid_of_isRunAt htop hx (hruns p hp)
  refine ⟨(hperm.pairwise_iff fun {x y} hxy e => hxy (Setoid.symm' _ e)).1 ?_, fun d hd => ?_⟩
  · refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨hend _ f hf, ?_⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact fun e => by
          have := h.isEndAt_inj htop hn hf e
          cases c <;> simp at this
      · exact hend _ n hn y hy
    · have hnd' : (((L, a) :: rest).map Prod.fst).Pairwise (· ≠ ·) := hnd
      exact List.pairwise_map.2 <| (List.pairwise_map.1 hnd').imp_of_mem fun hp hq hne e =>
        hne (h.isRunAt_inj htop (hruns _ hp) (hruns _ hq) e)
  suffices ∃ x ∈ [n, f] ++ xs, C.faceSetoid x d by
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hperm.mem_iff.1 hx, e⟩
  rcases h.isEndAt_or_isRunAt hall c hd with ⟨b, hb⟩ | ⟨w, hw, hwd⟩
  · by_cases hbc : b = c
    · exact ⟨n, by simp, h.faceSetoid_of_isEndAt htop hall hsep hconn hn (hbc ▸ hb)⟩
    · exact ⟨f, by simp, h.faceSetoid_of_isEndAt htop hall hsep hconn hf
        (Bool.eq_not.2 hbc ▸ hb)⟩
  · have hw' : C.runEnd w ∈ ((L, a) :: rest).map Prod.fst := hcov w hw
    obtain ⟨p, hp, ep⟩ := List.mem_map.1 hw'
    exact ⟨p.2, List.mem_append_right _ (List.mem_map_of_mem hp),
      h.faceSetoid_of_isRunAt htop hall hconn hone (hruns p hp) (ep ▸ hwd)⟩

/-- With a mark on the rim every run ends at one. -/
private theorem exists_runEnd (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hone : baseEuler h.toIsProductSet = 1) {c : Bool} {u w : Fin C.size}
    (hu : u ∈ C.rimMarks V top c) (hw : C.IsRimVertical V top c w) :
    ∃ u' ∈ C.rimMarks V top c, C.runEnd w = some u' := by
  obtain ⟨huR, hum⟩ := mem_rimMarks.1 hu
  rcases firstOnWay_cases (σ := C.boundaryNext) (p := fun x => C.mark x = true) w with
    ⟨k, e, hk, -⟩ | ⟨-, hno⟩
  · exact ⟨_, mem_rimMarks.2 ⟨h.isRimVertical_pow htop hw k, hk⟩, e⟩
  · obtain ⟨n, hn⟩ := (h.rim_sameCycle htop hall hconn hone hw huR).exists_nat_pow_eq
    exact absurd (hn ▸ hum) (hno n)

/-- A set of marks that holds with each mark the next one holds all. -/
private theorem rimMarks_subset (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hone : baseEuler h.toIsProductSet = 1) {c : Bool} {u₁ : Fin C.size}
    (hu₁ : u₁ ∈ C.rimMarks V top c) {A : Finset (Fin C.size)} (h1 : u₁ ∈ A)
    (hA : ∀ u ∈ A, ∃ u' ∈ A, C.runEnd (C.boundaryNext u) = some u') :
    C.rimMarks V top c ⊆ A := by
  intro x hx
  obtain ⟨hxR, hxm⟩ := mem_rimMarks.1 hx
  obtain ⟨hu₁R, hu₁m⟩ := mem_rimMarks.1 hu₁
  have key : ∀ n : ℕ, ∃ u ∈ A, C.runEnd ((C.boundaryNext ^ n) u₁) = some u := by
    intro n
    induction n with
    | zero => exact ⟨u₁, h1, runEnd_of_mark hu₁m⟩
    | succ n ih =>
      obtain ⟨u, hu, e⟩ := ih
      rw [pow_succ', Perm.mul_apply]
      by_cases hmk : C.mark ((C.boundaryNext ^ n) u₁) = true
      · rw [runEnd_of_mark hmk] at e
        exact Option.some.inj e ▸ hA _ (Option.some.inj e ▸ hu)
      · exact ⟨u, hu, (runEnd_boundaryNext hmk).trans e⟩
  obtain ⟨n, hn⟩ := (h.rim_sameCycle htop hall hconn hone hu₁R hxR).exists_nat_pow_eq
  obtain ⟨u, hu, e⟩ := key n
  rw [hn, runEnd_of_mark hxm] at e
  exact Option.some.inj e ▸ hu

/-- The marks next to an open run are two, and after the second there is one that differs. -/
private theorem exists_next_mark (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V)
    (hone : baseEuler h.toIsProductSet = 1) {c : Bool} {u₁ u₂ : Fin C.size}
    (hu₁ : u₁ ∈ C.rimMarks V top c) (hrun : C.runEnd (C.boundaryNext u₂) = some u₁)
    (hcard : 2 ≤ (C.rimMarks V top c).card) :
    u₁ ≠ u₂ ∧
      ∃ u₃ ∈ C.rimMarks V top c, u₁ ≠ u₃ ∧ C.runEnd (C.boundaryNext u₁) = some u₃ := by
  obtain ⟨u₃, hu₃, e₃⟩ := h.exists_runEnd htop hall hconn hone hu₁
    (h.isRimVertical_boundaryNext htop (mem_rimMarks.1 hu₁).1)
  have hne : u₁ ≠ u₃ := fun e => by
    have := Finset.card_le_card (h.rimMarks_subset htop hall hconn hone hu₁
      (Finset.mem_singleton_self u₁) fun u hu =>
        ⟨u₁, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.1 hu, e₃, e]⟩)
    rw [Finset.card_singleton] at this
    omega
  refine ⟨fun e => ?_, u₃, hu₃, hne, e₃⟩
  rw [← e, e₃] at hrun
  exact hne (Option.some.inj hrun).symm

omit htop in
/-- The ends beside a region of a chain. -/
private theorem isEndAt_chain {c : Bool} {o : Fin C.size}
    (hR : C.IsRimVertical V top c (C.chainVert o)) (ho : C.next (C.chainVert o) = o) :
    C.IsEndAt V top c (C.boundaryMate o) ∧
      C.IsEndAt V top (!c) (C.boundaryMate (C.next (C.next o))) := by
  obtain ⟨hv, hk, hc⟩ := hR
  refine ⟨⟨_, hv, ?_, hc⟩, C.opposite (C.chainVert o), h.opposite_mem _ hv, ?_,
    by rw [h.top_opposite _ hv, hc]⟩
  · conv_lhs => rw [← ho]
    exact h.boundaryMate_next hv (by simp [hk])
  · rw [show C.next o = C.opposite (C.chainVert o) by rw [opposite_apply, ho]]
    exact h.boundaryMate_next (h.opposite_mem _ hv) (by simp [C.kind_opposite, hk])

/-- The faces when the chain is closed. -/
private theorem faces_closed (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {c : Bool}
    {a z : Fin C.size} (hm : C.verticalMarks V = 0)
    (ha : C.IsRimVertical V top c (C.chainVert a)) (hao : C.next (C.chainVert a) = a) :
    (C.capFaces a z 0).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
      ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z 0, C.faceSetoid x d := by
  have hnone : ∀ u, C.IsRimVertical V top c u → C.runEnd u = none := fun u hu => by
    rcases firstOnWay_cases (σ := C.boundaryNext) (p := fun x => C.mark x = true) u with
      ⟨k, -, hk, -⟩ | ⟨e, -⟩
    · have := h.two_mul_card_rimMarks htop c
      have := Finset.card_pos.2 ⟨_, mem_rimMarks.2 ⟨h.isRimVertical_pow htop hu k, hk⟩⟩
      omega
    · exact e
  obtain ⟨hn, hf⟩ := h.isEndAt_chain ha hao
  refine h.faces_of_runs htop hall hsep hconn hone (L := none) [] hn hf ?_ (by simp) ?_
  · simpa using ⟨C.chainVert a, ha, ⟨1, by rw [zpow_one, hao]⟩, hnone _ ha⟩
  · exact fun w hw => by simp [hnone w hw]

/-- The faces when the chain is open. -/
private theorem faces_open (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hconn : C.IsBaseConnected V) (hone : baseEuler h.toIsProductSet = 1) {c : Bool}
    {a z : Fin C.size} {lakes : Fin 3} (h0 : lakes ≠ 0)
    (hm : C.verticalMarks V = (![0, 4, 6] : Fin 3 → ℕ) lakes)
    (ha : C.IsRimVertical V top c (C.chainVert a)) (hao : C.next (C.chainVert a) = a)
    (hz : C.IsRimVertical V top c (C.chainVert z))
    (hrun : C.runEnd (C.chainVert a) = C.runEnd (C.chainVert z))
    (hma : C.mark (C.next a) = true) (hmz : C.mark (C.chainVert z) = true) :
    (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
      (∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) ∧
      (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
        (C.boundaryMate (C.next (C.next (C.next z))))) := by
  classical
  set u₁ := C.chainVert z with hu₁
  set u₂ := C.boundaryMate (C.next a) with hu₂
  set x₃ := C.boundaryMate (C.next (C.next (C.next z)))
  -- the mark before the chain
  have hopp : C.opposite (C.chainVert a) = C.next a := by rw [opposite_apply, hao]
  have ho := h.opposite_mem _ ha.1
  have hok : C.kind (C.opposite (C.chainVert a)) = .lake := (C.kind_opposite _).trans ha.2.1
  obtain ⟨h₁, h₂⟩ := h.boundaryMate_lake ho hok
  rw [hopp, ← hu₂] at h₁ h₂
  have hu₂R : C.IsRimVertical V top c u₂ := ⟨h₁, h₂, by
    rw [hu₂, ← hopp, h.top_boundaryMate htop ho hok, h.top_opposite _ ha.1, Bool.not_not, ha.2.2]⟩
  have hu₂m : C.mark u₂ = true := by rw [hu₂, mark_boundaryMate, hma]
  have hnext₂ : C.boundaryNext u₂ = C.chainVert a := by
    rw [hu₂, boundaryNext_apply, boundaryMate_boundaryMate, ← hopp]
    exact h.next_next_opposite ha.1
  -- the three runs that reach the list
  have hu₁M : u₁ ∈ C.rimMarks V top c := mem_rimMarks.2 ⟨hz, hmz⟩
  have hM := h.two_mul_card_rimMarks htop c
  obtain ⟨hne, u₃, hu₃M, hne₃, e₃⟩ := h.exists_next_mark htop hall hconn hone hu₁M
    (by rw [hnext₂, hrun, runEnd_of_mark hmz])
    (by fin_cases lakes <;> simp at hm h0 ⊢ <;> omega)
  have hu₂M : u₂ ∈ C.rimMarks V top c := mem_rimMarks.2 ⟨hu₂R, hu₂m⟩
  have hA : C.IsRunAt V top c (some u₁) a :=
    ⟨_, ha, ⟨1, by rw [zpow_one, hao]⟩, hrun.trans (runEnd_of_mark hmz)⟩
  have hR₂ : C.IsRunAt V top c (some u₂) u₂ :=
    ⟨u₂, hu₂R, Perm.SameCycle.refl _ _, runEnd_of_mark hu₂m⟩
  have hR₃ : C.IsRunAt V top c (some u₃) x₃ := by
    refine ⟨C.boundaryNext u₁, h.isRimVertical_boundaryNext htop hz, ⟨2, ?_⟩, e₃⟩
    rw [zpow_two, Perm.mul_apply, ← opposite_apply, h.opposite_boundaryNext hz.1]
    rfl
  obtain ⟨hn, hf⟩ := h.isEndAt_chain ha hao
  rcases (by fin_cases lakes <;> simp at h0 ⊢ : lakes = 1 ∨ lakes = 2) with rfl | rfl
  · have hM' : {u₁, u₂} = C.rimMarks V top c := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.2 ⟨hu₁M, Finset.singleton_subset_iff.2 hu₂M⟩)
      (by rw [Finset.card_pair hne]; simp at hm; omega)
    obtain rfl : u₃ = u₂ := by simpa [← hM', hne₃.symm] using hu₃M
    obtain ⟨hp, hc⟩ := h.faces_of_runs htop hall hsep hconn hone (L := some u₁) (a := a)
      [(some u₂, u₂)] hn hf
      (by simp [hA, hR₂]) (by simp [hne]) fun w hw => by
        obtain ⟨u, hu, e⟩ := h.exists_runEnd htop hall hconn hone hu₁M hw
        simpa [e, ← hM'] using hu
    exact ⟨hp, hc, fun _ => h.faceSetoid_of_isRunAt htop hall hconn hone hR₂ hR₃⟩
  · have hne₂₃ : u₂ ≠ u₃ := fun e => by
      have := Finset.card_le_card (h.rimMarks_subset htop hall hconn hone hu₁M
        (Finset.mem_insert_self u₁ {u₂}) fun u hu => by
          rcases Finset.mem_insert.1 hu with rfl | hu
          · exact ⟨u₂, by simp, by rw [e₃, e]⟩
          · exact ⟨u₁, by simp,
              by rw [Finset.mem_singleton.1 hu, hnext₂, hrun, runEnd_of_mark hmz]⟩)
      rw [Finset.card_pair hne] at this
      simp at hm
      omega
    have hM' : {u₁, u₂, u₃} = C.rimMarks V top c := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.2 ⟨hu₁M, Finset.insert_subset_iff.2 ⟨hu₂M,
        Finset.singleton_subset_iff.2 hu₃M⟩⟩)
      (by rw [Finset.card_eq_three.2 ⟨u₁, u₂, u₃, hne, hne₃, hne₂₃, rfl⟩]; simp at hm; omega)
    obtain ⟨hp, hc⟩ := h.faces_of_runs htop hall hsep hconn hone (L := some u₁) (a := a)
      [(some u₂, u₂), (some u₃, x₃)] hn hf (by simp [hA, hR₂, hR₃]) (by simp [hne, hne₃, hne₂₃])
      fun w hw => by
        obtain ⟨u, hu, e⟩ := h.exists_runEnd htop hall hconn hone hu₁M hw
        simpa [e, ← hM'] using hu
    exact ⟨hp, hc, fun e => absurd e (by decide)⟩

/-- The sides of a chain point one way and lie in one run. -/
private theorem chain_rim {out : List (Fin C.size)} {closed : Bool}
    (hch : C.IsOuterChain out closed)
    (hv : ∀ o ∈ out, C.chainVert o ∈ V ∧ C.kind (C.chainVert o) = .lake) {z : Fin C.size}
    (hz : z ∈ out) :
    ∀ o ∈ out, C.IsRimVertical V top (top (C.chainVert z)) (C.chainVert o) ∧
      C.runEnd (C.chainVert o) = C.runEnd (C.chainVert z) := by
  have hstep : ∀ p ∈ out.zip out.tail, C.boundaryNext (C.chainVert p.1) = C.chainVert p.2 ∧
      C.mark (C.chainVert p.1) = false := fun p hp => by
    obtain ⟨hu, hf⟩ := hch.follows p hp
    refine ⟨?_, ?_⟩
    · rw [chainVert, boundaryNext_apply, hf, opposite_apply]
      rfl
    · rw [chainVert, ← mark_boundaryMate, hf, hu]
  refine fun o ho => ⟨⟨(hv o ho).1, (hv o ho).2, ?_⟩, ?_⟩
  · refine eq_of_mem_of_zip (f := fun o => top (C.chainVert o)) (fun q hq => ?_) ho hz
    have h₁ := (List.of_mem_zip hq).1
    have := h.isRimVertical_boundaryNext htop (c := top (C.chainVert q.1))
      ⟨(hv _ h₁).1, (hv _ h₁).2, rfl⟩
    rw [(hstep q hq).1] at this
    exact this.2.2.symm
  · refine eq_of_mem_of_zip (f := fun o => C.runEnd (C.chainVert o)) (fun q hq => ?_) ho hz
    obtain ⟨e, hu⟩ := hstep q hq
    have := runEnd_boundaryNext (C := C) (u := C.chainVert q.1) (by simp [hu])
    rw [e] at this
    exact this.symm

omit htop in
/-- The two ends do not meet across a mark. -/
private theorem not_isEndAt_boundaryMate {b b' : Bool} {d : Fin C.size} (hd : C.mark d = true)
    (hx : C.IsEndAt V top b d) : ¬ C.IsEndAt V top b' (C.boundaryMate d) := by
  obtain ⟨u, hu, rfl, -⟩ := hx
  rintro ⟨u', hu', e, -⟩
  have hk : C.kind u ≠ .glued := fun hg => by simp [h.mark_endRim hu, hg] at hd
  rw [h.boundaryMate_endRim_of_lake hu hk] at e
  exact h.next_ne_endRim hu hu' e

end IsProductPart

namespace IsProductSet

/-- Over a base with boundary the prisms are a product part. -/
private theorem exists_isProductPart (h : C.IsProductSet V) (hsep : C.HasSeparateCaps)
    (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V) (hfull : C.HasFullEnds V)
    (hone : baseEuler h = 1) {v : Fin C.size} (hv : v ∈ V) (hk : C.kind v = .lake) :
    ∃ top, C.IsProductPart V top ∧ ∀ u ∈ V, C.kind u = .glued → top (C.glue u) = !top u := by
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  obtain ⟨top, htop⟩ := h.exists_top hall hconn hone
    ⟨⟨v, hv⟩, (IsProductSet.gluePerm_eq_self_iff (h := h) hgl _).2 (by simp [hk])⟩
  refine ⟨top, ⟨h, hgl, fun u hu hk => ?_, fun u hu => hfull u hu, fun u hu => (htop u hu).1,
    fun u hu => (htop u hu).2.1⟩, fun u hu => (htop u hu).2.2⟩
  have hng : C.kind (C.next u) ≠ .glued := by rw [next_apply, C.kind_next, hk]; decide
  have hend : C.kind (C.flip (C.next u)) = .lake := h.kind_end u hu
  have hng' : C.kind (C.flip (C.next u)) ≠ .glued := by rw [hend]; decide
  rcases eq_or_eq_boundaryMate hng' hng (by
      have := circleSetoid_apply_left C.flip C.glue (C.flip (C.next u))
      rwa [C.flip_flip] at this) with e | e
  · exact C.flip_ne _ e.symm
  · have := hsep _ hend
    rw [← e, next_apply, C.kind_next, hk] at this
    cases this

/-- **A product over a disc is a cap**: prisms over a connected base of Euler characteristic one,
with full ends and as many marked verticals as a plate, and a chain along sides. -/
theorem isCap (h : C.IsProductSet V) (hsep : C.HasSeparateCaps)
    (hall : ∀ u, u ∈ C.productDarts V) (hconn : C.IsBaseConnected V) (hfull : C.HasFullEnds V)
    (hone : baseEuler h = 1) {out : List (Fin C.size)} {lakes : Fin 3}
    (hch : C.IsOuterChain out (decide (lakes = 0))) (hout : ∀ o ∈ out, ∃ v ∈ V, o = C.next v)
    (hm : C.verticalMarks V = (![0, 4, 6] : Fin 3 → ℕ) lakes) : C.IsCap out lakes := by
  classical
  have hv : ∀ o ∈ out, C.chainVert o ∈ V ∧ C.kind (C.chainVert o) = .lake ∧
      C.next (C.chainVert o) = o := fun o ho => by
    obtain ⟨u, hu, rfl⟩ := hout o ho
    rw [show C.chainVert (C.next u) = u from h.rim u hu]
    exact ⟨hu, (C.kind_next u).symm.trans (hch.kind _ ho), rfl⟩
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hch.ne_nil
  have ha : a ∈ out.head? := by simp [hl]
  have hao : a ∈ out := by simp [hl]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast hch.ne_nil⟩
  have hzo := List.mem_of_mem_getLast? hz
  obtain ⟨top, hP, htop⟩ :=
    h.exists_isProductPart hsep hall hconn hfull hone (hv a hao).1 (hv a hao).2.1
  have hchain := hP.chain_rim htop hch (fun o ho => ⟨(hv o ho).1, (hv o ho).2.1⟩) hzo
  have hends := fun o ho => hP.isEndAt_chain (hchain o ho).1 (hv o ho).2.2
  refine ⟨hch, hsep, fun a' ha' o ho => ?_, fun a' ha' => ?_, fun a' ha' d hd hnd hfd => ?_, ?_,
    fun d hd => ?_, ?_⟩
  · obtain rfl := Option.mem_unique ha' ha
    exact ⟨hP.faceSetoid_of_isEndAt htop hall hsep hconn (hends a' hao).1 (hends o ho).1,
      hP.faceSetoid_of_isEndAt htop hall hsep hconn (hends a' hao).2 (hends o ho).2⟩
  · obtain rfl := Option.mem_unique ha' ha
    intro z' hz'
    obtain rfl := Option.mem_unique hz' hz
    by_cases h0 : lakes = 0
    · subst h0
      obtain ⟨hp, hc⟩ := hP.faces_closed htop hall hsep hconn hone (z := z') (by simpa using hm)
        (hchain a' hao).1 (hv a' hao).2.2
      exact ⟨hp, hc, fun e => absurd e (by decide)⟩
    · have := hch.ends a' ha z' hz
      simp only [decide_eq_true_eq, h0, if_false] at this
      exact hP.faces_open htop hall hsep hconn hone h0 hm (hchain a' hao).1 (hv a' hao).2.2
        (hchain z' hzo).1 (hchain a' hao).2 this.1 this.2
  · obtain rfl := Option.mem_unique ha' ha
    exact hP.not_isEndAt_boundaryMate hd
      ((hP.isEndAt_iff_of_faceSetoid htop hnd).1 (hends a' hao).1)
      ((hP.isEndAt_iff_of_faceSetoid htop hfd).1 (hends a' hao).2)
  · have := hP.slitEuler_eq htop hall hsep hone
    fin_cases lakes <;> simp at hm ⊢ <;> omega
  · by_cases h0 : C.markDegree d = 0
    · simp [h0]
    · obtain ⟨e, he⟩ : {e | C.kind e = .lake ∧ C.mark e = true ∧ C.vertexSetoid d e}.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        exact fun e => h0 (by rw [markDegree, e, Set.ncard_empty])
      obtain ⟨u, hu, hk, heu, -⟩ := hP.exists_vertical_of_mark hall he.1 he.2.1
      rw [hP.markDegree_eq htop hall hu hk (Setoid.trans' _ he.2.2 heu)]
      split <;> simp
  · rw [hP.branches_eq htop hall, hm]
    fin_cases lakes <;> simp

end IsProductSet

end PatternedComplex

end NormalSurfaces.Knottedness
