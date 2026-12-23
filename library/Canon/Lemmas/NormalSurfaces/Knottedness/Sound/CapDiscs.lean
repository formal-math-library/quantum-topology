/-
The faces of a cap off its chain are discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs.Chain

/-!
# The faces of a cap

The faces of a cap are counted by their total Euler characteristic. The chain gives at most one,
none when it closes, so each of the other faces, cut open along the marks, is a disc. Hence it has
one boundary circle, and values of its crossings in any group are differences of values on it.

## Main results

* `PatternedComplex.IsCap.exists_facePotential`: potentials on the faces off the chain.
* `PatternedComplex.IsCap.boundarySetoid_of_faceSetoid`: a face has one boundary circle.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

namespace PatternedComplex

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3}

namespace IsOuterChain

variable (h : C.IsOuterChain out (decide (lakes = 0)))
include h

/-- The faces of a plate other than the chain are named by marks of lakes. -/
theorem mark_of_mem_capFaces (hsep : C.HasSeparateCaps) {a z x : Fin C.size} (ha : a ∈ out.head?)
    (hz : z ∈ out.getLast?) (hx : x ∈ (C.capFaces a z lakes).tail) :
    C.kind x = .lake ∧ C.mark x = true := by
  have hao := List.mem_of_mem_head? ha
  have key : ∀ y ∈ C.quadDarts out, C.mark y = true →
      C.kind (C.boundaryMate y) = .lake ∧ C.mark (C.boundaryMate y) = true := fun y hy hm =>
    ⟨hsep y (h.kind_of_mem_quadDarts hy), by rw [mark_boundaryMate, hm]⟩
  have hzo := List.mem_of_mem_getLast? hz
  have hx' : x = C.boundaryMate a ∨ x = C.boundaryMate (C.next (C.next a)) ∨
      (lakes ≠ 0 ∧ (x = C.boundaryMate (C.next a) ∨
        x = C.boundaryMate (C.next (C.next (C.next z))))) := by
    fin_cases lakes <;> simp [capFaces, -next_apply] at hx ⊢ <;> tauto
  have he := h.ends a ha z hz
  rcases hx' with rfl | rfl | ⟨hl, hx'⟩
  · exact key _ (mem_quadDarts.2 ⟨a, hao, .inl rfl⟩) (h.mark_ends a hao).1
  · exact key _ (mem_quadDarts.2 ⟨a, hao, .inr (.inr (.inl rfl))⟩) (h.mark_ends a hao).2
  · simp only [decide_eq_true_eq, hl, if_false] at he
    rcases hx' with rfl | rfl
    · exact key _ (mem_quadDarts.2 ⟨a, hao, .inr (.inl rfl)⟩) he.1
    · exact key _ (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inr rfl))⟩) he.2

open scoped Classical in
/-- **The faces off a chain when the faces of a plate are all.** Each has boundary, and they are
fewer than the different faces named. -/
theorem exists_boundary_and_card_lt (hsep : C.HasSeparateCaps) {a z : Fin C.size}
    (ha : a ∈ out.head?) (hz : z ∈ out.getLast?)
    (hall : ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) :
    let r₀ := C.lakeEndPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.1
    let r₁ := C.lakeCornerPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.1
    let r₂ := C.slitMatePerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.2
    (∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y) ∧ Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) <
      ((C.capFaces a z lakes).map (Quotient.mk C.faceSetoid)).toFinset.card := by
  intro r₀ r₁ r₂
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  have hao := List.mem_of_mem_head? ha
  set T := ((C.capFaces a z lakes).map (Quotient.mk C.faceSetoid)).toFinset with hT
  have hcons : C.capFaces a z lakes = a :: (C.capFaces a z lakes).tail := rfl
  have haT : Quotient.mk C.faceSetoid a ∈ T := by rw [hT, hcons]; simp
  have hrep : ∀ c : {c // c ∈ T.erase (Quotient.mk C.faceSetoid a)},
      ∃ x, C.kind x = .lake ∧ C.mark x = true ∧ x ∉ C.quadDarts out ∧ Quotient.mk _ x = c.1 := by
    rintro ⟨c, hc⟩
    obtain ⟨hne, hc⟩ := Finset.mem_erase.1 hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    rw [hcons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact absurd rfl hne
    · obtain ⟨hk, hm⟩ := h.mark_of_mem_capFaces hsep ha hz hx
      exact ⟨x, hk, hm, fun e => hne (Quotient.sound (Setoid.symm' _ (h.faceSetoid_head ha e))),
        rfl⟩
  choose g hgk hgm hgq hgc using hrep
  have hsurj : ∀ p : K, ∃ c, flagSetoid r₀ r₁ r₂ ⟨(⟨g c, hgk c⟩, false), hgq c⟩ p := by
    rintro ⟨⟨⟨d, hd⟩, b⟩, hp⟩
    obtain ⟨x, hx, hxd⟩ := hall d hd
    have hxT : Quotient.mk C.faceSetoid x ∈ T := List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    have hne : Quotient.mk C.faceSetoid x ≠ Quotient.mk C.faceSetoid a := fun e =>
      hp ((h.mem_quadDarts_iff_of_faceSetoid (Setoid.trans' _ (Setoid.symm' _
        (Quotient.exact e)) hxd)).1 (mem_quadDarts.2 ⟨a, hao, .inl rfl⟩))
    refine ⟨⟨_, Finset.mem_erase.2 ⟨hne, hxT⟩⟩, ?_⟩
    refine (FlagMove.flagSetoid_subtypePerm (K := K) h.apply_mem_iff.1
      h.apply_mem_iff.2.1 h.apply_mem_iff.2.2).ge ?_
    exact flagSetoid_of_faceSetoid (Setoid.trans' _ (Quotient.exact (hgc _)) hxd) _ _ _ _
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hsurj p
    exact ⟨_, Subtype.ext (slitMatePerm_of_mark (hgm c)), Setoid.symm' _ hc⟩
  refine (Nat.card_le_card_of_surjective
    (fun c => Quotient.mk (flagSetoid r₀ r₁ r₂) (⟨(⟨g c, hgk c⟩, false), hgq c⟩ : K))
    fun q => ?_).trans_lt ?_
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    obtain ⟨c, hc⟩ := hsurj p
    exact ⟨c, Quotient.sound hc⟩
  · rw [Nat.card_eq_finsetCard]
    exact Finset.card_erase_lt_of_mem haT

end IsOuterChain

namespace IsCap

variable (h : C.IsCap out lakes)
include h

/-- The faces off the chain have boundary and are no more than their Euler characteristic. -/
theorem exists_boundary_and_card_le :
    let r₀ := C.lakeEndPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.chain.apply_mem_iff.1
    let r₁ := C.lakeCornerPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.chain.apply_mem_iff.2.1
    let r₂ := C.slitMatePerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.chain.apply_mem_iff.2.2
    (∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y) ∧
      (Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) ≤ eulerChar r₀ r₁ r₂ := by
  intro r₀ r₁ r₂
  classical
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  obtain ⟨a, l, hout⟩ := List.exists_cons_of_ne_nil h.chain.ne_nil
  have ha : a ∈ out.head? := by simp [hout]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast h.chain.ne_nil⟩
  obtain ⟨hb, hlt⟩ := h.chain.exists_boundary_and_card_lt h.mate_lake ha hz (h.faces a ha z hz).2.1
  refine ⟨hb, ?_⟩
  have hcard : Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) < (C.capFaces a z lakes).length :=
    hlt.trans_le ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have hadd : C.slitEuler = eulerChar r₀ r₁ r₂ + eulerChar
      (C.lakeEndPerm.subtypePerm (FlagMove.apply_mem_compl_iff (K := K) h.chain.apply_mem_iff.1))
      (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.chain.apply_mem_iff.2.1))
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.chain.apply_mem_iff.2.2)) :=
    FlagMove.eulerChar_eq_add h.chain.apply_mem_iff.1 h.chain.apply_mem_iff.2.1
      h.chain.apply_mem_iff.2.2
  have hχ := h.chain.eulerChar_le h.mate_lake
  rw [h.euler] at hadd
  fin_cases lakes <;> simp [capFaces, K] at hcard hadd hχ ⊢ <;> omega

/-- **Potentials on the faces off the chain**, for values at the corners that agree across their
edges without marks. -/
theorem exists_facePotential {G : Type*} [Group G] {c : Fin C.size → G}
    (hc : ∀ d, C.kind d = .lake → d ∉ C.quadDarts out → C.mark d = false →
      C.crossing c (C.boundaryMate d) * C.crossing c d = 1) :
    ∃ pot : Fin C.size → G,
      (∀ d, C.kind d = .lake → d ∉ C.quadDarts out → pot (C.next d) = pot d) ∧
      ∀ d, C.kind d = .lake → d ∉ C.quadDarts out → C.mark d = false →
        pot d * C.crossing c d * (pot (C.boundaryMate d))⁻¹ = 1 := by
  obtain ⟨hb, hχ⟩ := h.exists_boundary_and_card_le
  set K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  let ψ : K → G := fun p => c (bif p.1.2 then C.next p.1.1.1 else p.1.1.1)
  have hoff : ∀ d, C.kind d = .lake → d ∉ C.quadDarts out → C.mark d = false →
      C.boundaryMate d ∉ C.quadDarts out := fun d hd hq hu e =>
    hq ((h.chain.mem_quadDarts_iff_of_faceSetoid
      (faceSetoid_boundaryMate hd (h.mate_lake d hd) hu)).2 e)
  have hside : ∀ d, C.kind d = .lake → d ∉ C.quadDarts out → C.mark d = false →
      (c (C.next (C.boundaryMate d)))⁻¹ * c (C.boundaryMate d) = (c d)⁻¹ * c (C.next d) := by
    intro d hd hq hu
    have := hc d hd hq hu
    simp only [crossing, turn_apply, boundaryMate_boundaryMate, ← mul_assoc] at this
    have e₁ : c (C.boundaryMate d) * (c (C.next d))⁻¹ * c d = c (C.next (C.boundaryMate d)) :=
      mul_inv_eq_one.1 this
    rw [← e₁]
    group
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ := ((isFlagSurface_lake h.mate_lake).2.subtypePerm (K := K)
    h.chain.apply_mem_iff.1 h.chain.apply_mem_iff.2.1
    h.chain.apply_mem_iff.2.2).exists_potential_of_card_le hb hχ (ψ := ψ) (fun p => by
      obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hp⟩ := p <;>
        simp [ψ, lakeCornerPerm_head, lakeCornerPerm_tail, Perm.subtypePerm_apply, -next_apply])
    fun p => by
      obtain ⟨⟨⟨d, hd⟩, b⟩, hp⟩ := p
      cases hu : C.mark d
      swap
      · simp only [Perm.subtypePerm_apply, slitMatePerm_of_mark (φ := (⟨d, hd⟩, b)) hu]
      simp only [Perm.subtypePerm_apply,
        slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, b)) hu (h.mate_lake d hd)]
      cases b
      · simpa [ψ, lakeEndPerm_apply, -next_apply] using hside d hd hp hu
      · have := congrArg (·⁻¹) (hside d hd hp hu)
        simp only [mul_inv_rev, inv_inv] at this
        simpa [ψ, lakeEndPerm_apply, -next_apply] using this
  classical
  let pot : Fin C.size → G := fun d =>
    if hd : C.kind d = .lake ∧ d ∉ C.quadDarts out then φ ⟨(⟨d, hd.1⟩, false), hd.2⟩ * (c d)⁻¹
    else 1
  have htrue : ∀ d (hd : C.kind d = .lake) (hq : d ∉ C.quadDarts out),
      φ ⟨(⟨d, hd⟩, true), hq⟩ = φ ⟨(⟨d, hd⟩, false), hq⟩ * (c d)⁻¹ * c (C.next d) := by
    intro d hd hq
    have := hφ₀ ⟨(⟨d, hd⟩, false), hq⟩
    simp [ψ, lakeEndPerm_apply, Perm.subtypePerm_apply, -next_apply] at this
    rw [mul_assoc, ← this, mul_inv_cancel_left]
  refine ⟨pot, fun d hd hq => ?_, fun d hd hq hu => ?_⟩
  · have hn : C.kind (C.next d) = .lake := by rw [next_apply, C.kind_next, hd]
    have hnq : C.next d ∉ C.quadDarts out := fun e => hq (h.chain.next_mem_quadDarts_iff.1 e)
    have := hφ₁ ⟨(⟨d, hd⟩, true), hq⟩
    simp only [Perm.subtypePerm_apply, lakeCornerPerm_head] at this
    simp only [pot, dif_pos (show C.kind d = .lake ∧ _ from ⟨hd, hq⟩),
      dif_pos (show C.kind (C.next d) = .lake ∧ _ from ⟨hn, hnq⟩)]
    rw [this, htrue d hd hq]
    group
  · have hm := h.mate_lake d hd
    have hmq := hoff d hd hq hu
    have := hφ₂ ⟨(⟨d, hd⟩, false), hq⟩
    simp [slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, false)) hu hm, Perm.subtypePerm_apply,
      -next_apply] at this
    simp only [pot, dif_pos (show C.kind d = .lake ∧ _ from ⟨hd, hq⟩),
      dif_pos (show C.kind (C.boundaryMate d) = .lake ∧ _ from ⟨hm, hmq⟩), crossing, turn_apply]
    rw [← this, htrue _ hm hmq]
    group

/-- **A face off the chain has one boundary circle.** -/
theorem boundarySetoid_of_faceSetoid {d e : Fin C.size} (hd : C.kind d = .lake)
    (he : C.kind e = .lake) (hq : d ∉ C.quadDarts out) (hmd : C.mark d = true)
    (hme : C.mark e = true) (hde : C.faceSetoid d e) :
    Knottedness.boundarySetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm (⟨d, hd⟩, false)
      (⟨e, he⟩, false) := by
  obtain ⟨hb, hχ⟩ := h.exists_boundary_and_card_le
  set K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  have hqe : e ∉ C.quadDarts out := fun x => hq ((h.chain.mem_quadDarts_iff_of_faceSetoid hde).2 x)
  have hbd := ((isFlagSurface_lake h.mate_lake).2.subtypePerm (K := K) h.chain.apply_mem_iff.1
    h.chain.apply_mem_iff.2.1 h.chain.apply_mem_iff.2.2).boundarySetoid_of_card_le hb hχ
    (x := ⟨(⟨d, hd⟩, false), hq⟩) (y := ⟨(⟨e, he⟩, false), hqe⟩)
    (Subtype.ext (slitMatePerm_of_mark hmd)) (Subtype.ext (slitMatePerm_of_mark hme))
      ((FlagMove.flagSetoid_subtypePerm _ _ _).ge (flagSetoid_of_faceSetoid hde _ _ _ _))
  suffices ∀ u v : K, Knottedness.boundarySetoid (C.lakeEndPerm.subtypePerm h.chain.apply_mem_iff.1)
      (C.lakeCornerPerm.subtypePerm h.chain.apply_mem_iff.2.1)
      (C.slitMatePerm.subtypePerm h.chain.apply_mem_iff.2.2) u v →
      Knottedness.boundarySetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm u.1 v.1 from
    this _ _ hbd
  intro u v r
  induction r with
  | rel u v r =>
    refine Relation.EqvGen.rel _ _ ⟨congrArg Subtype.val r.1, congrArg Subtype.val r.2.1, ?_⟩
    exact r.2.2.imp (congrArg Subtype.val) fun r' =>
      (FlagMove.circleSetoid_subtypePerm _ _).le r'
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end IsCap

end PatternedComplex

end NormalSurfaces.Knottedness
