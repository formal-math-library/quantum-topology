/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.BandSquare
import Canon.Lemmas.NormalSurfaces.Confluence.ExchangeLinked
import Canon.Lemmas.NormalSurfaces.Confluence.ForkCut
import Canon.Lemmas.NormalSurfaces.Confluence.LinkLevels
import Canon.Lemmas.NormalSurfaces.Pattern.NoShort
import Canon.Lemmas.NormalSurfaces.Pattern.SphereCoordinates

/-!
# Two reductions of parallel links

A reduction of parallel links fills a gap between two consecutive levels.  The gaps between the
same two levels give linked fills: along the components the pairs at the two ends of parallel arcs
are left joinable by one band.  Two different pairs of levels can be banded one after the other in
different faces, in either order, so their fills are linked as well.

* `NormalSurfaces.State.IsParallelLinks.linkedBelow`: two reductions are linked below the state.
* `NormalSurfaces.State.linkedBelow_of_isClosed_of_isOpen`: two reductions of a closed open
  spherical state, with one vertex and only its link as a normal sphere.
-/

open Equiv StateCircles FlagSurface Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q A B : State g N}

/-- A tetrahedron has a face other than two given ones, with an edge in it. -/
private theorem exists_other_face : ∀ x z : Fin 4, ∃ a b c : Fin 4,
    a ≠ x ∧ a ≠ z ∧ b ≠ c ∧ a ≠ b ∧ a ≠ c := by
  decide

namespace Crossing

/-- A crossing and its mate on the other side lie on one edge. -/
theorem onEdge_dual {φ : Q.Crossing} {p q : Fin 4} (h : φ.OnEdge p q) :
    (Q.crossingDualEquiv φ).OnEdge p q :=
  ⟨h.1, h.2.2, h.2.1⟩

/-- A crossing and its mate on the other side have one level. -/
theorem level_dual (φ : Q.Crossing) : (Q.crossingDualEquiv φ).level = φ.level := by
  obtain ⟨p, q, h⟩ := φ.exists_onEdge
  rw [h.level_eq, (onEdge_dual h).level_eq, switchIndex_crossingDualEquiv,
    switchIndex_crossingDualEquiv]

/-- A crossing and its mate on the other side end arcs at one corner. -/
theorem isArcEnd_dual {φ : Q.Crossing} {b c : Fin 4} (h : φ.IsArcEnd b c) :
    (Q.crossingDualEquiv φ).IsArcEnd b c := by
  refine ⟨onEdge_dual h.1, ?_⟩
  rw [switchIndex_crossingDualEquiv, arcCount_dual]
  exact h.2

end Crossing

namespace IsParallelLinks

variable (hP : Q.IsParallelLinks)
include hP

/-- There are no bigons. -/
theorem not_bigonFill (A : State g N) : ¬ BigonFill Q A := fun h =>
  forall_not_step_iff.2 ⟨hP.isClosed, hP.isOpen⟩ A h.step

/-- Crossings at the ends of a gap that can be joined lie at consecutive levels. -/
theorem exists_isTubeAt_of_joinable [Finite τ] {t : τ} {p r : Point N} (hgap : Q.IsGap t p r)
    {φ ψ : Q.Crossing} (he : Q.IsGapEnds t p r φ ψ) (hj : Joinable φ ψ) :
    ∃ φ' ψ' : Q.Crossing, ∃ b c, IsTubeAt φ' ψ' b c ∧
      Q.fillGap φ'.tetrahedron φ'.near ψ'.near = Q.fillGap t p r := by
  have hne : ¬ Q.componentSetoid φ ψ := hj.resolve_left fun e =>
    hP.isClosed.not_isShort t p r ⟨hgap, by
      have := (conn_of_sameCurve e).2.1
      rwa [he.tetrahedron_left, he.near_left, he.near_right] at this⟩
  obtain ⟨b, c, h | h⟩ := hP.exists_isTubeAt hgap he hne
  · exact ⟨φ, ψ, b, c, h, by rw [he.tetrahedron_left, he.near_left, he.near_right]⟩
  · exact ⟨ψ, φ, b, c, h, by
      rw [he.tetrahedron_right, he.near_left, he.near_right, fillGap_symm]⟩

end IsParallelLinks

namespace IsTubeAt

variable {φ ψ : Q.Crossing} {b c : Fin 4} (h : IsTubeAt φ ψ b c)
include h

/-- The crossings with the state in which their gap is filled. -/
theorem isGapPair : Q.IsGapPair φ ψ (Q.fillGap φ.tetrahedron φ.near ψ.near) :=
  ⟨_, _, _, Or.inl ⟨h.gapEnds.1, h.gapEnds.2, rfl⟩⟩

/-- The two levels are two components. -/
theorem not_component (hP : Q.IsParallelLinks) : ¬ Q.componentSetoid φ ψ := fun e => by
  have := hP.componentSetoid_le e
  rw [Setoid.ker_def, h.level_eq hP] at this
  omega

/-- **The band between two levels** is a flip and makes their gap a bigon. -/
theorem exists_band [Finite τ] (hP : Q.IsParallelLinks) (hQ : Q.IsSpherical) :
    ∃ R, IsBandBy Q R φ ψ ∧ Flip Q R ∧ R.IsBigon φ.faceSlot φ.near ψ.near ∧
      R.fillGap φ.tetrahedron φ.near ψ.near = Q.fillGap φ.tetrahedron φ.near ψ.near := by
  obtain ⟨hgap, he⟩ := h.gapEnds
  have hne : ¬ Q.rel φ.faceSlot φ.near ψ.near := fun e =>
    hP.isClosed.not_isShort _ _ _ ⟨hgap, Q.conn_of_rel (a := φ.face) e⟩
  obtain ⟨R, hR⟩ := exists_isBandBy φ ψ h.tetrahedron_eq h.face_eq (he.facing hgap) hne
  exact ⟨R, hR, hR.flip (Or.inr (h.not_component hP)) hQ, ⟨hgap.congr hR.band.pts_eq,
    (hR.band.rel_iff _ _).2 (Or.inr (Or.inl ⟨hR.band.rel_left, hR.band.rel_right⟩))⟩,
    hR.band.fillGap_eq (f := φ.faceSlot) hgap⟩

/-- After the band the two levels are merged, and other neighbouring levels stay different. -/
theorem joinable_of_ne [Finite τ] (hP : Q.IsParallelLinks) {R : State g N}
    (hR : IsBandBy Q R φ ψ) {χ ω : Q.Crossing} (hω : ω.level = χ.level + 1)
    (hne : φ.level ≠ χ.level) :
    Joinable (crossingCongr hR.band.pts_eq χ) (crossingCongr hR.band.pts_eq ω) := by
  refine hR.joinable (r := Setoid.ker fun x : Q.Crossing =>
    if x.level = φ.level + 1 then φ.level else x.level) (fun {_ _} => ?_) ?_ ?_
  · intro e'
    simp [Setoid.ker_def, Setoid.ker_def.1 (hP.componentSetoid_le e')]
  · simp [Setoid.ker_def, h.level_eq hP]
  · rw [Setoid.ker_def, hω]
    split_ifs <;> omega

end IsTubeAt

section

variable [Finite τ] (hrev : g.HasNoReversedEdge) (hP : Q.IsParallelLinks) (hQ : Q.IsSpherical)
  (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
    LinkedBelow y.weight a b)

include hrev hP hQ hone

open Classical in
/-- **One pair of levels**: along a component the fills of the gaps above it are linked. -/
theorem IsTubeAt.exists_of_component {φ ψ : Q.Crossing} {b c : Fin 4} (h : IsTubeAt φ ψ b c)
    {χ : Q.Crossing} (hχ : Q.componentSetoid φ χ) :
    ∃ ω : Q.Crossing, ∃ b' c', IsTubeAt χ ω b' c' ∧ LinkedBelow Q.weight
      (Q.fillGap φ.tetrahedron φ.near ψ.near) (Q.fillGap χ.tetrahedron χ.near ω.near) := by
  set A := Q.fillGap φ.tetrahedron φ.near ψ.near
  let S : Q.Crossing → Prop := fun x => ∃ ω : Q.Crossing, ∃ b' c', IsTubeAt x ω b' c' ∧
    LinkedBelow Q.weight A (Q.fillGap x.tetrahedron x.near ω.near)
  suffices Q.componentSetoid ≤ Setoid.ker S from
    Eq.mp (Setoid.ker_def.1 (this hχ)) ⟨ψ, b, c, h, EqvGen.refl _⟩
  have hend : ∀ x, S x → S x.endFlip := by
    rintro x ⟨ω, b', c', hx, hl⟩
    obtain ⟨d, hd⟩ := hx.endFlip hP
    refine ⟨_, _, d, hd, EqvGen.trans _ _ _ hl ?_⟩
    refine hx.isGapPair.linkedBelow_of_cut hrev hQ hP.not_bigonFill hone
      (linkedBelow_of_flip_bigonFill hone hrev)
      (Or.inr (hx.not_component hP)) hd.isGapPair ?_
    have hne : x ≠ ω := hx.isGapPair.ne
    have v3 := (FlagMove.repair_apply (τ := Q.endPerm) Q.isFlagSurface.invol₀
      Q.isFlagSurface.ne₀ hne).2.2.1
    have := circleSetoid_right Q.sidePerm (FlagMove.repair Q.endPerm x ω) (Q.endPerm x)
    rwa [v3] at this
  have hside : ∀ x, S x → S x.sideFlip := fun x ⟨ω, b', c', hx, hl⟩ =>
    ⟨_, b', c', hx.sideFlip hP, hl⟩
  have hsheet : ∀ x, S x → S x.sheetFlip := by
    rintro x ⟨ω, b', c', hx, hl⟩
    refine ⟨_, _, _, hx.sheetFlip hP, ?_⟩
    obtain ⟨hgap, he⟩ := hx.gapEnds
    have hs : ω.faceSlot = x.faceSlot := he.faceSlot_eq
    have := (hgap.partner (f := x.faceSlot) he.onFace.1 he.onFace.2).2
    change LinkedBelow Q.weight A (Q.fillGap (g.partner x.faceSlot).1
      (x.near.map (g.vertexMap x.faceSlot)) (ω.near.map (g.vertexMap ω.faceSlot)))
    rw [hs]
    simp only [fillGap, this]
    exact hl
  refine flagSetoid_le (fun x => ?_) (fun x => ?_) fun x => ?_ <;>
    refine Setoid.ker_def.2 (propext ⟨?_, fun e => ?_⟩)
  · exact hend x
  · exact x.endFlip_endFlip ▸ hend _ e
  · exact hside x
  · exact x.sideFlip_sideFlip ▸ hside _ e
  · exact hsheet x
  · exact x.sheetFlip_sheetFlip ▸ hsheet _ e

/-- **Two fills of one side between levels are linked.** -/
theorem IsTubeAt.linkedBelow {φ ψ χ ω : Q.Crossing} {b c b' c' : Fin 4} (hG : IsTubeAt φ ψ b c)
    (hH : IsTubeAt χ ω b' c') :
    LinkedBelow Q.weight (Q.fillGap φ.tetrahedron φ.near ψ.near)
      (Q.fillGap χ.tetrahedron χ.near ω.near) := by
  by_cases hlev : φ.level = χ.level
  · obtain ⟨ω', b₁, c₁, h', hl⟩ :=
      hG.exists_of_component hrev hP hQ hone (hP.componentSetoid_iff.2 hlev)
    exact hH.unique hP.hasNoReturn h' ▸ hl
  -- take the second gap in another face of the same tetrahedron
  obtain ⟨a, b₁, c₁, ha, ha', hbc, hab, hac⟩ :=
    exists_other_face φ.face (g.partner φ.faceSlot).2
  obtain ⟨χ', hχt, hχa, hχe, hχi⟩ := hP.exists_isArcEnd φ.tetrahedron hbc hab hac (hP.level_lt χ)
  obtain ⟨ω', b₂, c₂, hH', hl⟩ := hH.exists_of_component hrev hP hQ hone (χ := χ')
    (hP.componentSetoid_iff.2 (((hP.level_eq hχe).trans hχi).symm))
  refine EqvGen.trans _ _ _ ?_ (EqvGen.symm _ _ hl)
  have hlev' : φ.level ≠ χ'.level := fun e => hlev (e.trans ((hP.level_eq hχe).trans hχi))
  have hk₁ : χ'.faceSlot ≠ φ.faceSlot := fun e => ha (hχa.symm.trans (congrArg Prod.snd e))
  have hk₂ : χ'.faceSlot ≠ g.partner φ.faceSlot := fun e =>
    ha' (hχa.symm.trans (congrArg Prod.snd e))
  have hk₃ : φ.faceSlot ≠ g.partner χ'.faceSlot := fun e =>
    hk₂ (by rw [e, g.partner_partner])
  have hk₄ : g.partner φ.faceSlot ≠ g.partner χ'.faceSlot := fun e =>
    hk₁ (by rw [← g.partner_partner χ'.faceSlot, ← e, g.partner_partner])
  obtain ⟨R, hR, hQR, hRb, hRA⟩ := hG.exists_band hP hQ
  obtain ⟨S, hS, hQS, hSb, hSB⟩ := hH'.exists_band hP hQ
  have hRoff := hR.band.rel_eq _ hk₁ hk₂
  have hSoff := hS.band.rel_eq _ hk₁.symm hk₃
  obtain ⟨T, hT, hTf, hTf'⟩ := hR.exists_square hS.band.pts_eq hSoff
  have hST : Flip S T := hT.flip (hH'.joinable_of_ne hP hS (hG.level_eq hP) hlev'.symm) hQS.right
  have hTpts : T.pts = Q.pts := hT.band.pts_eq.trans hS.band.pts_eq
  have hTS : ∀ k, k ≠ φ.faceSlot → k ≠ g.partner φ.faceSlot → T.rel k = S.rel k := hT.band.rel_eq
  have hT' : IsBandBy R T (crossingCongr hR.band.pts_eq χ') (crossingCongr hR.band.pts_eq ω') := by
    refine hS.transfer hR.band.pts_eq hRoff (hTS _ hk₁ hk₂) hTpts fun k e e' => ?_
    by_cases h₁ : k = φ.faceSlot
    · rw [h₁]; exact hTf
    by_cases h₂ : k = g.partner φ.faceSlot
    · rw [h₂]; exact hTf'
    exact (hTS k h₁ h₂).trans ((hS.band.rel_eq k e e').trans (hR.band.rel_eq k h₁ h₂).symm)
  have hRT : Flip R T := hT'.flip (hG.joinable_of_ne hP hR (hH'.level_eq hP) hlev') hQR.right
  have hTb : T.IsBigon φ.faceSlot φ.near ψ.near :=
    ⟨hG.gapEnds.1.congr hTpts, hTf ▸ hRb.rel⟩
  have hRw := hQR.weight_eq
  have hSw := hQS.weight_eq
  have hA : BigonFill R (Q.fillGap φ.tetrahedron φ.near ψ.near) := hRA ▸ hRb.bigonFill
  have hB : BigonFill S (Q.fillGap χ'.tetrahedron χ'.near ω'.near) := hSB ▸ hSb.bigonFill
  exact EqvGen.trans _ _ _ (hRw ▸ linkedBelow_of_flip_bigonFill hone hrev hRT hA hTb.bigonFill)
    (EqvGen.symm _ _ (hSw ▸ linkedBelow_of_flip_bigonFill hone hrev hST hB hTb.bigonFill))

/-- **Fills of the two sides between levels are linked.** -/
theorem IsTubeAt.linkedBelow_dual {φ ψ : Q.Crossing} {χ ω : Q.dual.Crossing} {b c b' c' : Fin 4}
    (hG : IsTubeAt φ ψ b c) (hH : IsTubeAt χ ω b' c') :
    LinkedBelow Q.weight (Q.fillGap φ.tetrahedron φ.near ψ.near)
      (Q.dual.fillGap χ.tetrahedron χ.near ω.near).dual := by
  obtain ⟨χ, rfl⟩ := Q.crossingDualEquiv.surjective χ
  have hχlev : (Q.crossingDualEquiv χ).level = χ.level := Crossing.level_dual χ
  have hlev : φ.level ≠ χ.level := fun e => by
    -- one component has gaps of one colour
    obtain ⟨ω', b₁, c₁, h', -⟩ :=
      hG.exists_of_component hrev hP hQ hone (hP.componentSetoid_iff.2 e)
    obtain ⟨rfl, rfl⟩ := hH.left.unique hP.dual.hasNoReturn (Crossing.isArcEnd_dual h'.left)
    exact lt_asymm h'.near_lt hH.near_lt
  obtain ⟨a, b₁, c₁, ha, ha', hbc, hab, hac⟩ :=
    exists_other_face φ.face (g.partner φ.faceSlot).2
  obtain ⟨χ', hχt, hχa, hχe, hχi⟩ :=
    hP.dual.exists_isArcEnd φ.tetrahedron hbc hab hac (hP.dual.level_lt (Q.crossingDualEquiv χ))
  obtain ⟨ω', b₂, c₂, hH', hl⟩ := hH.exists_of_component hrev hP.dual
    (Q.isSpherical_dual_iff.2 hQ) hone (χ := χ')
    (hP.dual.componentSetoid_iff.2 (((hP.dual.level_eq hχe).trans hχi).symm))
  refine EqvGen.trans _ (Q.dual.fillGap χ'.tetrahedron χ'.near ω'.near).dual _ ?_ ?_
  swap
  · rw [Q.weight_dual] at hl
    exact EqvGen.symm _ _ hl.dual
  have hlev' : φ.level ≠ χ'.level := fun e =>
    hlev (e.trans (((hP.dual.level_eq hχe).trans hχi).trans hχlev))
  obtain ⟨R, hR, hQR, hRb, hRA⟩ := hG.exists_band hP hQ
  obtain ⟨S, hS, hQS, hSb, hSB⟩ := hH'.exists_band hP.dual (Q.isSpherical_dual_iff.2 hQ)
  have hk₁ : χ'.faceSlot ≠ φ.faceSlot := fun e => ha (hχa.symm.trans (congrArg Prod.snd e))
  have hk₂ : χ'.faceSlot ≠ g.partner φ.faceSlot := fun e =>
    ha' (hχa.symm.trans (congrArg Prod.snd e))
  have hk₃ : φ.faceSlot ≠ g.partner χ'.faceSlot := fun e =>
    hk₂ (by rw [e, g.partner_partner])
  have hdR : R.dual.pts = Q.dual.pts := funext fun t => congrArg compl (congrFun hR.band.pts_eq t)
  have hdS : S.dual.pts = Q.pts :=
    (funext fun t => congrArg compl (congrFun hS.band.pts_eq t)).trans
      (congrArg State.pts Q.dual_dual)
  have back : ∀ {k}, S.rel k = Q.dual.rel k → S.dual.rel k = Q.rel k := fun e =>
    (dual_rel_eq hS.band.pts_eq e).trans (by rw [dual_dual])
  have hSoff : S.dual.rel φ.faceSlot = Q.rel φ.faceSlot :=
    back (hS.band.rel_eq _ hk₁.symm hk₃)
  obtain ⟨T, hT, hTf, hTf'⟩ := hR.exists_square hdS hSoff
  have hQS' : Flip Q S.dual := by simpa using hQS.dual
  have hjS : Joinable (crossingCongr hdS φ) (crossingCongr hdS ψ) := by
    have := hH'.joinable_of_ne hP.dual hS (χ := Q.crossingDualEquiv φ)
      (ω := Q.crossingDualEquiv ψ)
      (by rw [Crossing.level_dual, Crossing.level_dual, hG.level_eq hP])
      (by rw [Crossing.level_dual]; exact hlev'.symm)
    exact joinable_swap_iff.2 this
  have hST : Flip S.dual T := hT.flip hjS hQS'.right
  have hTpts : T.pts = Q.pts := hT.band.pts_eq.trans hdS
  have hTdpts : T.dual.pts = Q.dual.pts := funext fun t => congrArg compl (congrFun hTpts t)
  have hTk : T.dual.rel χ'.faceSlot = S.rel χ'.faceSlot :=
    (dual_rel_eq hT.band.pts_eq (hT.band.rel_eq _ hk₁ hk₂)).trans (by rw [dual_dual])
  have hT' : IsBandBy R.dual T.dual (crossingCongr hdR χ') (crossingCongr hdR ω') := by
    refine hS.transfer hdR (dual_rel_eq hR.band.pts_eq (hR.band.rel_eq _ hk₁ hk₂)) hTk hTdpts
      fun k e e' => dual_rel_eq (hTpts.trans hR.band.pts_eq.symm) ?_
    by_cases h₁ : k = φ.faceSlot
    · rw [h₁]; exact hTf
    by_cases h₂ : k = g.partner φ.faceSlot
    · rw [h₂]; exact hTf'
    exact (hT.band.rel_eq k h₁ h₂).trans
      ((back (hS.band.rel_eq k e e')).trans (hR.band.rel_eq k h₁ h₂).symm)
  have hjR : Joinable (crossingCongr hdR χ') (crossingCongr hdR ω') := by
    obtain ⟨x, rfl⟩ := Q.crossingDualEquiv.surjective χ'
    obtain ⟨y, rfl⟩ := Q.crossingDualEquiv.surjective ω'
    rw [Crossing.level_dual] at hlev'
    have := hG.joinable_of_ne hP hR (χ := x) (ω := y)
      (by rw [← Crossing.level_dual y, hH'.level_eq hP.dual, Crossing.level_dual]) hlev'
    exact (joinable_swap_iff.2 this :)
  have hRT : Flip R T := by
    simpa using (hT'.flip hjR (R.isSpherical_dual_iff.2 hQR.right)).dual
  have hTb : T.IsBigon φ.faceSlot φ.near ψ.near :=
    ⟨hG.gapEnds.1.congr hTpts, hTf ▸ hRb.rel⟩
  have hA : BigonFill R (Q.fillGap φ.tetrahedron φ.near ψ.near) := hRA ▸ hRb.bigonFill
  have hB : BigonFill S.dual (Q.dual.fillGap χ'.tetrahedron χ'.near ω'.near).dual :=
    hSB ▸ hSb.bigonFill.dual
  exact EqvGen.trans _ _ _ (hQR.weight_eq ▸ linkedBelow_of_flip_bigonFill hone hrev hRT hA
      hTb.bigonFill)
    (EqvGen.symm _ _ (hQS'.weight_eq ▸ linkedBelow_of_flip_bigonFill hone hrev hST hB
        hTb.bigonFill))

/-- **Two reductions of parallel links are linked below them.** -/
theorem IsParallelLinks.linkedBelow (hA : Reduction Q A) (hB : Reduction Q B) :
    LinkedBelow Q.weight A B := by
  have hn := hP.not_bigonFill
  -- each reduction fills a gap between levels, of one of the two sides
  have key : ∀ {A}, Reduction Q A →
      (∃ φ ψ : Q.Crossing, ∃ b c, IsTubeAt φ ψ b c ∧
        A = Q.fillGap φ.tetrahedron φ.near ψ.near) ∨
      ∃ φ ψ : Q.dual.Crossing, ∃ b c, IsTubeAt φ ψ b c ∧
        A = (Q.dual.fillGap φ.tetrahedron φ.near ψ.near).dual := by
    intro A h
    obtain ⟨φ, ψ, ⟨t, p, r, ⟨hg, he, hA⟩ | ⟨hg, he, hA⟩⟩, hj⟩ := h.exists_isGapPair hn
    · obtain ⟨φ', ψ', b, c, h', e⟩ := hP.exists_isTubeAt_of_joinable hg he hj
      exact Or.inl ⟨φ', ψ', b, c, h', hA.trans e.symm⟩
    · obtain ⟨φ', ψ', b, c, h', e⟩ :=
        hP.dual.exists_isTubeAt_of_joinable hg he (joinable_swap_iff.2 hj)
      exact Or.inr ⟨φ', ψ', b, c, h', by rw [e, ← hA, dual_dual]⟩
  rcases key hA with ⟨φ, ψ, b, c, hG, rfl⟩ | ⟨φ, ψ, b, c, hG, rfl⟩ <;>
    rcases key hB with ⟨χ, ω, b', c', hH, rfl⟩ | ⟨χ, ω, b', c', hH, rfl⟩
  · exact hG.linkedBelow hrev hP hQ hone hH
  · exact hG.linkedBelow_dual hrev hP hQ hone hH
  · exact EqvGen.symm _ _ (hH.linkedBelow_dual hrev hP hQ hone hG)
  · exact Q.weight_dual ▸
      (hG.linkedBelow hrev hP.dual (Q.isSpherical_dual_iff.2 hQ) hone hH).dual

end

/-- **Two reductions of a closed open spherical state are linked below it**, when there is one
vertex and every normal sphere is its link. -/
theorem linkedBelow_of_isClosed_of_isOpen {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {Q A B : State g N} (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {v : g.space} (hv : ∀ t a, g.vertex t a = v)
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hc : Q.IsClosed) (ho : Q.IsOpen) (hQ : Q.IsSpherical) (hA : Reduction Q A)
    (hB : Reduction Q B) : LinkedBelow Q.weight A B :=
  IsParallelLinks.linkedBelow hrev
    ⟨hc, ho, fun _ _ _ hab => arcCount_eq_numComponents hc ho hrev hQ hN hv hab⟩ hQ hone hA hB

end NormalSurfaces.State
