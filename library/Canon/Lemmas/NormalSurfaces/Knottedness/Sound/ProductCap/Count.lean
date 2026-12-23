/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ProductCap.Darts

/-!
# The Euler characteristic of the lakes of a product part

The lakes of prisms over a disc are the two ends and the sides at lakes: two copies of the base
and polygons along the rim.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

/-- Two copies have twice the circles. -/
private theorem numCircles_doublePerm {Φ : Type*} [Finite Φ] (a b : Perm Φ) :
    numCircles (doublePerm a) (doublePerm b) = 2 * numCircles a b := by
  let K : Set (Φ × Bool) := {x | x.2 = true}
  rw [FlagMove.numCircles_eq_add (a := doublePerm a) (b := doublePerm b) (K := K)
    (fun _ => Iff.rfl) fun _ => Iff.rfl, two_mul]
  congr 1
  · let e : Φ ≃ K :=
      { toFun := fun x => ⟨(x, true), rfl⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext rfl x.2.symm) }
    exact (NormalSurfaces.numCircles_congr e (fun _ => rfl) fun _ => rfl).symm
  · let e : Φ ≃ (Kᶜ : Set (Φ × Bool)) :=
      { toFun := fun x => ⟨(x, false), by simp [K]⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext rfl (Bool.eq_false_iff.2 x.2).symm) }
    exact (NormalSurfaces.numCircles_congr e (fun _ => rfl) fun _ => rfl).symm

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {top : Fin C.size → Bool}

/-- The verticals at lakes. -/
private def lakeVerticals (C : PatternedComplex) (V : Finset (Fin C.size)) : Finset (Fin C.size) :=
  V.filter fun v => C.kind v = .lake

/-- Round a region one stays in one polygon. -/
private theorem circleSetoid_of_pow {K : Set C.LakeFlag}
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ K ↔ φ ∈ K) (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ K ↔ φ ∈ K) (n : ℕ)
    (x y : K) (hy : y.1.1.1 = (C.next ^ n) x.1.1.1) :
    circleSetoid (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁) x y := by
  set s := circleSetoid (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁)
  have hflag : ∀ (φ ψ : K), φ.1.1.1 = ψ.1.1.1 → s φ ψ := by
    rintro ⟨⟨⟨d, hd⟩, b⟩, hb⟩ ⟨⟨⟨d', hd'⟩, b'⟩, hb'⟩ (rfl : d = d')
    cases b <;> cases b'
    exacts [Setoid.refl' _ _, circleSetoid_left _ _ _, circleSetoid_left _ _ _, Setoid.refl' _ _]
  induction n generalizing y with
  | zero => exact hflag x y hy.symm
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply] at hy
    have hk : C.kind ((C.next ^ n) x.1.1.1) = .lake :=
      (C.kind_eq_of_sameRegion ⟨n, by simp⟩).trans x.1.1.2
    have hmem : ((⟨(C.next ^ n) x.1.1.1, hk⟩, true) : C.LakeFlag) ∈ K := by
      rw [← h₁, lakeCornerPerm_head]
      obtain ⟨⟨⟨d, hd⟩, b⟩, hyK⟩ := y
      obtain rfl : d = _ := hy
      cases b
      · exact hyK
      · exact (h₀ _).1 hyK
    refine Setoid.trans' _ (ih ⟨_, hmem⟩ rfl)
      (Setoid.trans' _ (circleSetoid_right _ _ _) (hflag _ y ?_))
    rw [hy]
    simp only [Perm.subtypePerm_apply, lakeCornerPerm_head]

namespace IsProductPart

variable (h : C.IsProductPart V top)
include h

variable (htop : ∀ v ∈ V, C.kind v = .glued → top (C.glue v) = !top v)
include htop

/-! #### The Euler characteristic -/

omit htop in
/-- An end dart is a lake. -/
private theorem kind_endRim_ite (p : V) (b : Bool) :
    C.kind (C.endRim (if b then p.1 else C.opposite p.1)) = .lake :=
  h.kind_endRim _ (by cases b <;> simp [h.opposite_mem _ p.2])

/-- The flag at an end over a flag of the base: the first copy at the end of the tail. -/
private def endFlag (x : V × Bool) : C.LakeFlag :=
  (⟨C.endRim (if top x.1.1 ^^ x.2 then x.1.1 else C.opposite x.1.1), h.kind_endRim_ite _ _⟩,
    top x.1.1 ^^ x.2)

omit htop in
/-- Two copies of the base are the flags at the ends. -/
private theorem exists_endFlag_eq_iff (φ : C.LakeFlag) :
    (∃ x, h.endFlag x = φ) ↔ ∃ v ∈ V, φ.1.1 = C.endRim v := by
  constructor
  · rintro ⟨⟨p, s⟩, rfl⟩
    exact ⟨_, by cases top p.1 <;> cases s <;> simp [h.opposite_mem _ p.2], rfl⟩
  rintro ⟨v, hv, e⟩
  obtain ⟨⟨d, hd⟩, b⟩ := φ
  let p : V := if b then ⟨v, hv⟩ else ⟨C.opposite v, h.opposite_mem v hv⟩
  refine ⟨(p, top p.1 ^^ b), Prod.ext (Subtype.ext ?_) ?_⟩
  · simp only [endFlag, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, p]
    cases b <;> simp [h.opposite_opposite v hv] <;> exact e.symm
  · simp [endFlag]

omit htop in
/-- No flag at an end is met twice. -/
private theorem endFlag_injective : Function.Injective h.endFlag := by
  rintro ⟨p, s⟩ ⟨q, t⟩ e
  simp only [endFlag, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨e₁, e₂⟩ := e
  rw [e₂] at e₁
  have : p = q := by
    refine Subtype.ext ?_
    have e₃ := C.endRim.injective e₁
    split_ifs at e₃
    exacts [e₃, C.opposite.injective e₃]
  subst this
  revert e₂
  cases top p.1 <;> cases s <;> cases t <;> simp

omit htop in
/-- Along a side of the base one goes along an end dart. -/
private theorem endFlag_side (x : V × Bool) :
    h.endFlag (doublePerm h.toIsProductSet.sidePerm x) = C.lakeEndPerm (h.endFlag x) := by
  obtain ⟨p, s⟩ := x
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [endFlag, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
      lakeEndPerm_apply, IsProductSet.coe_sidePerm, ← opposite_apply, h.top_opposite _ p.2]
    cases top p.1 <;> cases s <;> simp [h.opposite_opposite _ p.2]
  · simp only [endFlag, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
      lakeEndPerm_apply, IsProductSet.coe_sidePerm, ← opposite_apply, h.top_opposite _ p.2,
      Bool.not_xor]

omit htop in
/-- Round a corner of the base one goes round an end. -/
private theorem endFlag_corner (x : V × Bool) :
    h.endFlag (doublePerm h.toIsProductSet.endPerm x) = C.lakeCornerPerm (h.endFlag x) := by
  obtain ⟨p, s⟩ := x
  have hv := p.2
  simp only [endFlag, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    IsProductSet.coe_endPerm, h.top_flip _ hv, Bool.not_xor]
  rcases (Bool.eq_false_or_eq_true (top p.1 ^^ s)).symm with hb | hb
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [hb, lakeCornerPerm_tail, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      apply C.next.injective
      rw [Equiv.apply_symm_apply, h.next_endRim (h.flip_mem _ hv), endNext_apply, C.flip_flip]
    · simp [hb, lakeCornerPerm_tail]
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [hb, lakeCornerPerm_head, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      rw [h.next_endRim hv, endNext_apply]
    · simp [hb, lakeCornerPerm_head]

/-- Across an edge of the base one goes across the end, unless a mark is in the way. -/
private theorem endFlag_glue (hgl : ∀ d ∈ V, C.glue d ∈ V) (hsep : C.HasSeparateCaps)
    (x : V × Bool) :
    h.endFlag (doublePerm h.toIsProductSet.gluePerm x) = C.slitMatePerm (h.endFlag x) := by
  obtain ⟨p, s⟩ := x
  set hs := h.toIsProductSet
  have hv := p.2
  set b := top p.1 ^^ s with hb
  have hw : (if b then p.1 else C.opposite p.1) ∈ V ∧
      C.kind (if b then p.1 else C.opposite p.1) = C.kind p.1 := by
    cases b <;> simp [h.opposite_mem _ hv, C.kind_opposite]
  by_cases hg : C.kind p.1 = .glued
  · have hm : C.mark (h.endFlag (p, s)).1.1 = false := by
      rw [endFlag, h.mark_endRim hw.1, hw.2, hg]
      rfl
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    rw [slitMatePerm_of_not_mark hm (hsep _ (h.endFlag (p, s)).1.2)]
    have hgp : (hs.gluePerm p).1 = C.glue p.1 := IsProductSet.coe_gluePerm (h := hs) hgl p
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [endFlag, hgp, htop _ hv hg, Bool.not_xor]
      cases top p.1 ^^ s
      · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
        have ho := h.opposite_mem _ hv
        rw [h.boundaryMate_endRim_of_glued ho ((C.kind_opposite _).trans hg),
          h.endPartner_opposite hv, endPartner, if_pos hg,
          h.opposite_opposite _ (h.glue_vert _ hv)]
      · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
        rw [h.boundaryMate_endRim_of_glued hv hg, endPartner, if_pos hg]
    · simp [endFlag, hgp, htop _ hv hg]
  · have hp : hs.gluePerm p = p := (IsProductSet.gluePerm_eq_self_iff (h := hs) hgl p).2 hg
    have hm : C.mark (h.endFlag (p, s)).1.1 = true := by
      rw [endFlag, h.mark_endRim hw.1, hw.2, h.kind_eq_lake hv hg]
      rfl
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, hp]
    rw [slitMatePerm_of_mark hm]

/-- The two ends together have twice the Euler characteristic of the base. -/
private theorem eulerChar_ends (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    {K : Set C.LakeFlag} (hK : K = {φ | ∃ v ∈ V, φ.1.1 = C.endRim v})
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ K ↔ φ ∈ K) (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ K ↔ φ ∈ K)
    (h₂ : ∀ φ, C.slitMatePerm φ ∈ K ↔ φ ∈ K) :
    eulerChar (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁)
      (C.slitMatePerm.subtypePerm h₂) = 2 * baseEuler h.toIsProductSet := by
  have hgl : ∀ d ∈ V, C.glue d ∈ V := fun d hd => h.glue_mem d hd (hall _)
  have hmem : ∀ φ, φ ∈ K ↔ ∃ x, h.endFlag x = φ := fun φ => by
    rw [hK, h.exists_endFlag_eq_iff]
    rfl
  let Ψ : V × Bool → K := fun x => ⟨h.endFlag x, (hmem _).2 ⟨x, rfl⟩⟩
  have hbij : Function.Bijective Ψ := ⟨fun x y e => h.endFlag_injective (congrArg Subtype.val e),
    fun φ => ((hmem φ.1).1 φ.2).imp fun x e => Subtype.ext e⟩
  have hend : ∀ x, Ψ (doublePerm h.toIsProductSet.sidePerm x) =
      C.lakeEndPerm.subtypePerm h₀ (Ψ x) := fun x => Subtype.ext (h.endFlag_side x)
  have hcorner : ∀ x, Ψ (doublePerm h.toIsProductSet.endPerm x) =
      C.lakeCornerPerm.subtypePerm h₁ (Ψ x) := fun x => Subtype.ext (h.endFlag_corner x)
  have hmate : ∀ x, Ψ (doublePerm h.toIsProductSet.gluePerm x) =
      C.slitMatePerm.subtypePerm h₂ (Ψ x) :=
    fun x => Subtype.ext (h.endFlag_glue htop hgl hsep x)
  let e := Equiv.ofBijective Ψ hbij
  rw [eulerChar, ← NormalSurfaces.numCircles_congr e hcorner hmate,
    ← NormalSurfaces.numCircles_congr e hend hmate,
    ← NormalSurfaces.numCircles_congr e hend hcorner, numCircles_doublePerm, numCircles_doublePerm,
    numCircles_doublePerm, IsProductSet.baseEuler_eq_eulerChar, eulerChar]
  push_cast
  ring

omit htop in
/-- Half of the verticals in the boundary point either way. -/
private theorem two_mul_card_rimVerticals (c : Bool) :
    2 * {v | C.IsRimVertical V top c v}.ncard = (V.filter fun v => C.kind v = .lake).card := by
  classical
  have hset : {v | C.IsRimVertical V top c v} =
      (V.filter fun v => C.kind v = .lake ∧ top v = c : Finset (Fin C.size)) := by
    ext v
    simp [IsRimVertical]
  have hcard : (V.filter fun v => C.kind v = .lake ∧ top v = c).card =
      (V.filter fun v => C.kind v = .lake ∧ ¬ top v = c).card := by
    refine Finset.card_nbij' C.opposite C.opposite (fun v hv => ?_) (fun v hv => ?_)
      (fun v hv => ?_) fun v hv => ?_ <;> simp only [Finset.mem_coe, Finset.mem_filter] at hv ⊢
    · refine ⟨h.opposite_mem v hv.1, (C.kind_opposite v).trans hv.2.1, ?_⟩
      simp [h.top_opposite v hv.1, hv.2.2]
    · refine ⟨h.opposite_mem v hv.1, (C.kind_opposite v).trans hv.2.1, ?_⟩
      rw [h.top_opposite v hv.1]
      have := hv.2.2
      revert this
      cases top v <;> cases c <;> simp
    · exact h.opposite_opposite v hv.1
    · exact h.opposite_opposite v hv.1
  rw [hset, Set.ncard_coe_finset, two_mul]
  conv_lhs => arg 2; rw [hcard]
  rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.card_filter_add_card_filter_not]

omit h htop in
/-- Each dart of a set of lakes carries two flags. -/
private theorem card_flags {K : Set C.LakeFlag} {S : Finset (Fin C.size)}
    (hk : ∀ d ∈ S, C.kind d = .lake) (hS : ∀ φ : C.LakeFlag, φ.1.1 ∈ S → φ ∈ K) :
    Nat.card {x : K // x.1.1.1 ∈ S} = 2 * S.card := by
  let e : {x : K // x.1.1.1 ∈ S} ≃ S × Bool :=
    { toFun := fun x => (⟨x.1.1.1.1, x.2⟩, x.1.1.2)
      invFun := fun y => ⟨⟨(⟨y.1.1, hk _ y.1.2⟩, y.2), hS _ y.1.2⟩, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_bool, mul_comm]

omit htop in
/-- The flags of sides are those that are at no end. -/
private theorem not_endRim_iff (hall : ∀ u, u ∈ C.productDarts V) (φ : C.LakeFlag) :
    (¬ ∃ v ∈ V, φ.1.1 = C.endRim v) ↔
      φ.1.1 ∈ C.lakeVerticals V ∪ (C.lakeVerticals V).image C.next := by
  simp only [Finset.mem_union, Finset.mem_image, lakeVerticals, Finset.mem_filter]
  constructor
  · intro hno
    obtain ⟨w, hw, e | e | e⟩ := h.exists_form hall φ.1.1
    · exact .inl ⟨e ▸ hw, φ.1.2⟩
    · exact .inr ⟨w, ⟨hw, (C.kind_next w).symm.trans (e ▸ φ.1.2)⟩, e.symm⟩
    · exact absurd ⟨w, hw, e⟩ hno
  · rintro (⟨hv, -⟩ | ⟨v, ⟨hv, -⟩, e⟩) ⟨w, hw, e'⟩
    · exact h.endRim_not_mem w hw (e' ▸ hv)
    · exact h.next_ne_endRim hv hw (e.trans e')

omit htop in
/-- No vertical is the rim of a side. -/
private theorem disjoint_image_next {S : Finset (Fin C.size)} (hS : S ⊆ C.lakeVerticals V) :
    Disjoint S ((C.lakeVerticals V).image C.next) := Finset.disjoint_left.2 fun d hd hd' => by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd'
  exact h.next_not_mem v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 (hS hd)).1

omit htop in
/-- The slits are at the marked verticals and at the rims of the sides. -/
private theorem slitMate_eq_self_iff (hsep : C.HasSeparateCaps) {φ : C.LakeFlag}
    (hφ : φ.1.1 ∈ C.lakeVerticals V ∪ (C.lakeVerticals V).image C.next) :
    C.slitMatePerm φ = φ ↔
      φ.1.1 ∈ (C.lakeVerticals V).filter (fun v => C.mark v = true) ∪
        (C.lakeVerticals V).image C.next := by
  obtain ⟨⟨d, hd⟩, b⟩ := φ
  rw [Finset.mem_union, Finset.mem_filter]
  cases hm : C.mark d
  · rw [slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, b)) hm (hsep d hd)]
    refine iff_of_false (fun e => by simpa using congrArg Prod.snd e) ?_
    rintro (⟨-, e⟩ | e)
    · exact Bool.false_ne_true e
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 e
      rw [h.mark_next v (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2] at hm
      cases hm
  · rw [slitMatePerm_of_mark (φ := (⟨d, hd⟩, b)) hm]
    exact iff_of_true rfl ((Finset.mem_union.1 hφ).imp (fun e => ⟨e, rfl⟩) id)

omit htop in
/-- Each corner at a vertical is at the rim of a side. -/
private theorem lakeCornerPerm_mem_image {φ : C.LakeFlag} (hφ : φ.1.1 ∈ C.lakeVerticals V) :
    (C.lakeCornerPerm φ).1.1 ∈ (C.lakeVerticals V).image C.next := by
  obtain ⟨⟨d, hd⟩, b⟩ := φ
  have hdV := Finset.mem_filter.1 hφ
  cases b
  · refine Finset.mem_image.2 ⟨C.opposite d, Finset.mem_filter.2
      ⟨h.opposite_mem d hdV.1, (C.kind_opposite d).trans hdV.2⟩, C.next.injective ?_⟩
    simp only [lakeCornerPerm_tail, Equiv.apply_symm_apply]
    exact h.next_next_opposite hdV.1
  · exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 hdV, rfl⟩

omit htop in
/-- Every dart of a side is round the side from a vertical that points down. -/
private theorem exists_sameRegion_isRimVertical {d : Fin C.size}
    (hd : d ∈ C.lakeVerticals V ∪ (C.lakeVerticals V).image C.next) :
    ∃ w, C.IsRimVertical V top false w ∧ C.SameRegion w d := by
  have key : ∀ v ∈ C.lakeVerticals V, ∃ w, C.IsRimVertical V top false w ∧ C.SameRegion w v := by
    intro v hv
    obtain ⟨hv, hk⟩ := Finset.mem_filter.1 hv
    cases ht : top v
    · exact ⟨v, ⟨hv, hk, ht⟩, Perm.SameCycle.refl _ _⟩
    · refine ⟨C.opposite v, ⟨h.opposite_mem _ hv, (C.kind_opposite _).trans hk, ?_⟩,
        Perm.SameCycle.symm ⟨2, by rw [zpow_two]; rfl⟩⟩
      rw [h.top_opposite _ hv, ht]
      rfl
  rcases Finset.mem_union.1 hd with hd | hd
  · exact key d hd
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    exact (key v hv).imp fun w hw => ⟨hw.1, hw.2.apply_right⟩

omit htop in
/-- The sides at lakes give one polygon for each vertical that points down. -/
private theorem numCircles_polygons (hall : ∀ u, u ∈ C.productDarts V) {K : Set C.LakeFlag}
    (hK : K = {φ | ∃ v ∈ V, φ.1.1 = C.endRim v}ᶜ)
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ K ↔ φ ∈ K) (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ K ↔ φ ∈ K) :
    numCircles (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁) =
      {v | C.IsRimVertical V top false v}.ncard := by
  rw [numCircles, ← Nat.card_coe_set_eq]
  set s := circleSetoid (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁)
  have hmemK : ∀ φ, φ ∈ K ↔ φ.1.1 ∈ C.lakeVerticals V ∪ (C.lakeVerticals V).image C.next :=
    fun φ => by
      rw [hK]
      exact h.not_endRim_iff hall φ
  have hK' : ∀ v : {v | C.IsRimVertical V top false v},
      ((⟨v.1, v.2.2.1⟩, false) : C.LakeFlag) ∈ K := fun v =>
    (hmemK _).2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨v.2.1, v.2.2.1⟩))
  refine (Nat.card_congr (Equiv.ofBijective
    (fun v : {v | C.IsRimVertical V top false v} => Quotient.mk s ⟨_, hK' v⟩)
    ⟨fun v w e => ?_, fun q => ?_⟩)).symm
  · have key : s ≤ (Perm.SameCycle.setoid C.next).comap fun x : K => x.1.1.1 := by
      refine circleSetoid_le (fun x => Perm.SameCycle.refl _ _) fun x => ?_
      rw [Setoid.comap_rel]
      obtain ⟨⟨⟨d, hd⟩, b⟩, hx⟩ := x
      cases b
      · exact Perm.SameCycle.symm ⟨1, by
          simp only [zpow_one, Perm.subtypePerm_apply, lakeCornerPerm_tail,
            Equiv.apply_symm_apply]⟩
      · exact ⟨1, by simp only [zpow_one, Perm.subtypePerm_apply, lakeCornerPerm_head]⟩
    refine Subtype.ext ?_
    rcases h.eq_or_eq_opposite_of_sameRegion v.2.1 w.2.1 (key (Quotient.exact e)) with e' | e'
    · exact e'.symm
    · have := w.2.2.2
      rw [e', h.top_opposite _ v.2.1, v.2.2.2] at this
      cases this
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨w, hwB, hreg⟩ := h.exists_sameRegion_isRimVertical ((hmemK x.1).1 x.2)
    obtain ⟨n, hn⟩ := hreg.exists_nat_pow_eq
    exact ⟨⟨w, hwB⟩,
      Quotient.sound (circleSetoid_of_pow h₀ h₁ n ⟨(⟨w, hwB.2.1⟩, false), _⟩ x hn.symm)⟩

omit htop in
/-- The sides at lakes, cut at marks, count half the marked verticals. -/
private theorem eulerChar_sides (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    {K : Set C.LakeFlag} (hK : K = {φ | ∃ v ∈ V, φ.1.1 = C.endRim v}ᶜ)
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ K ↔ φ ∈ K) (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ K ↔ φ ∈ K)
    (h₂ : ∀ φ, C.slitMatePerm φ ∈ K ↔ φ ∈ K) :
    2 * eulerChar (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁)
      (C.slitMatePerm.subtypePerm h₂) = C.verticalMarks V := by
  classical
  set B := C.lakeVerticals V with hBdef
  set N := B.image C.next
  set M := B.filter fun v => C.mark v = true with hM
  have hmemK : ∀ φ : C.LakeFlag, φ ∈ K ↔ φ.1.1 ∈ B ∪ N := fun φ => by
    rw [hK]
    exact h.not_endRim_iff hall φ
  have hlake : ∀ d ∈ B ∪ N, C.kind d = .lake := fun d hd => by
    rcases Finset.mem_union.1 hd with hd | hd
    · exact (Finset.mem_filter.1 hd).2
    · obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hd
      rw [← e, next_apply, C.kind_next, (Finset.mem_filter.1 hv).2]
  have hcardK : ∀ S, S ⊆ B ∪ N → Nat.card {x : K // x.1.1.1 ∈ S} = 2 * S.card := fun S hS =>
    card_flags (fun d hd => hlake d (hS hd)) fun φ hφ => (hmemK φ).2 (hS hφ)
  have hNcard : N.card = B.card := Finset.card_image_of_injective _ C.next.injective
  set hB := (isFlagSurface_lake hsep).2.subtypePerm h₀ h₁ h₂
  have hall' : Nat.card K = 4 * B.card := by
    rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (α := K) fun x => (hmemK x.1).1 x.2),
      hcardK _ (subset_refl _),
      Finset.card_union_of_disjoint (h.disjoint_image_next (subset_refl _)), hNcard]
    simp only [hBdef]
    omega
  have hfix : ∀ x : K, C.slitMatePerm.subtypePerm h₂ x = x ↔ x.1.1.1 ∈ M ∪ N := fun x => by
    rw [Subtype.ext_iff]
    exact h.slitMate_eq_self_iff hsep ((hmemK x.1).1 x.2)
  have hfixcard : Nat.card {x : K // C.slitMatePerm.subtypePerm h₂ x = x} =
      2 * B.card + 2 * M.card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hfix),
      hcardK _ (Finset.union_subset_union (Finset.filter_subset _ _) (subset_refl _)),
      Finset.card_union_of_disjoint (h.disjoint_image_next (Finset.filter_subset _ _)), hNcard]
    simp only [hM, hBdef]
    omega
  -- points: each class reaches a marked rim
  have hpoints : 2 * numCircles (C.lakeCornerPerm.subtypePerm h₁) (C.slitMatePerm.subtypePerm h₂) =
      2 * B.card + 2 * M.card := by
    rw [← hfixcard, ← two_mul_card_fixed_classes hB.invol₁ hB.ne₁ hB.invol₂, numCircles]
    congr 1
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_)).symm
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    by_cases hx : x.1.1.1 ∈ N
    · exact ⟨x, (hfix x).2 (Finset.mem_union_right _ hx), rfl⟩
    exact ⟨C.lakeCornerPerm.subtypePerm h₁ x, (hfix _).2 (Finset.mem_union_right _
      (h.lakeCornerPerm_mem_image ((Finset.mem_union.1 ((hmemK x.1).1 x.2)).resolve_right hx))),
      Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ x))⟩
  -- sides
  have hsides := hB.four_mul_numCircles_sides
  rw [hall', hfixcard] at hsides
  -- polygons: one for each side at a lake
  have hfaces : 2 * numCircles (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁) =
      B.card := by
    rw [h.numCircles_polygons hall hK h₀ h₁, h.two_mul_card_rimVerticals false]
    rfl
  have hvm : C.verticalMarks V = M.card := by
    rw [verticalMarks, hM, hBdef, lakeVerticals, Finset.filter_filter]
  simp only [eulerChar]
  omega

/-- The Euler characteristic of the faces. -/
theorem slitEuler_eq (hall : ∀ u, u ∈ C.productDarts V) (hsep : C.HasSeparateCaps)
    (hone : baseEuler h.toIsProductSet = 1) :
    2 * C.slitEuler = 4 + C.verticalMarks V := by
  classical
  set K : Set C.LakeFlag := {φ | ∃ v ∈ V, φ.1.1 = C.endRim v} with hK
  have hinv : ∀ {r : Perm C.LakeFlag}, (∀ φ, r (r φ) = φ) → (∀ φ ∈ K, r φ ∈ K) →
      ∀ φ, r φ ∈ K ↔ φ ∈ K := fun hr hf φ => ⟨fun e => hr φ ▸ hf _ e, hf φ⟩
  obtain ⟨-, hB⟩ := isFlagSurface_lake hsep
  have h₀ : ∀ φ, C.lakeEndPerm φ ∈ K ↔ φ ∈ K := fun φ => Iff.rfl
  have h₁ : ∀ φ, C.lakeCornerPerm φ ∈ K ↔ φ ∈ K := hinv hB.invol₁ fun φ ⟨v, hv, e⟩ => by
    obtain ⟨d, _ | _⟩ := φ
    · refine ⟨C.flip (C.opposite v), h.flip_mem _ (h.opposite_mem v hv), C.next.injective ?_⟩
      simp only [lakeCornerPerm_tail, Equiv.apply_symm_apply]
      rw [e, h.next_endRim (h.flip_mem _ (h.opposite_mem v hv)), endNext_apply, C.flip_flip,
        h.opposite_opposite v hv]
    · exact ⟨_, h.endNext_mem hv, (congrArg C.next e).trans (h.next_endRim hv)⟩
  have h₂ : ∀ φ, C.slitMatePerm φ ∈ K ↔ φ ∈ K := hinv hB.invol₂ fun φ ⟨v, hv, e⟩ => by
    cases hm : C.mark φ.1.1
    · rw [slitMatePerm_of_not_mark hm (hsep _ φ.1.2)]
      have hg : C.kind v = .glued := by
        by_contra hg
        rw [e, h.mark_endRim hv, h.kind_eq_lake hv hg] at hm
        cases hm
      exact ⟨_, h.endPartner_mem hv, (congrArg C.boundaryMate e).trans
        (h.boundaryMate_endRim_of_glued hv hg)⟩
    · rw [slitMatePerm_of_mark hm]
      exact ⟨v, hv, e⟩
  have hadd := FlagMove.eulerChar_eq_add h₀ h₁ h₂
  rw [h.eulerChar_ends htop hall hsep hK h₀ h₁ h₂, hone] at hadd
  have hs := h.eulerChar_sides hall hsep (K := Kᶜ) (by rw [hK])
    (FlagMove.apply_mem_compl_iff h₀) (FlagMove.apply_mem_compl_iff h₁)
    (FlagMove.apply_mem_compl_iff h₂)
  rw [show C.slitEuler = eulerChar C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm from rfl, hadd]
  omega

end IsProductPart

end PatternedComplex

end NormalSurfaces.Knottedness
