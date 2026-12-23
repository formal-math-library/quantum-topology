import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SquareColumns

/-!
# The rows out of the retract of a switched triangle

In the second configuration of a third move the inclusions of the common retract are, read in the
links of the mirror images, the identity and, into the state with the small circle, the saddle
followed by the birth of the circle; for the slid code after the renaming of the slide.

## Main results

* `LinkHomology.ReidemeisterThreeData.linkEntry_mirrorLinks_leftLink_small`;
* `LinkHomology.ReidemeisterThreeData.linkEntry_mirrorLinks_rightLink_small`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)
open ReidemeisterOneData (markedCircle_mirrorPoint_iff)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}

/-- Links along a map of points of mirror images are links along the map read between the
diagrams. -/
theorem mirrorLinks_map
    (ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram) :
    mirrorLinks (some fun p q => q = ψ p) = some fun p q => q = mirrorPointMap ψ p := by
  refine congrArg some (funext fun p => funext fun q => propext ⟨?_, fun h => ?_⟩)
  · rintro ⟨p', q', rfl, rfl, rfl⟩
    exact (mirrorPointMap_mirrorPoint ψ p').symm
  · obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
    exact ⟨p', _, rfl, rfl, (mirrorPointMap_mirrorPoint ψ p').symm.trans h.symm⟩

namespace ReidemeisterThreeData

variable (M : ReidemeisterThreeData D.mirror D'.mirror)
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)
  {q : Bool × Bool} {B : Finset M.Outer}

/-- Exchanging `a` for `b` leads from the slid image of the middle state to that with the small
circle. -/
theorem insert_erase_image_mirrorBlock :
    insert (M.samePlace M.crossingB)
        ((((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
          M.samePlace).erase (M.samePlace M.crossingA)) =
      ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)) := by
  have hA : ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) =
      M.blockState false (true, false) Bᶜ := M.compl_mirrorBlock
  refine (congrArg (fun Y : Finset (Fin D.mirror.numCrossings) => insert (M.samePlace M.crossingB)
    ((Y.image M.samePlace).erase (M.samePlace M.crossingA))) hA).trans ?_
  rw [M.image_blockState]
  refine Eq.trans ?_ (M.compl_mirrorBlock' (i := false) (q := (true, false)) (B := B)).symm
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ho', -, -, hc'⟩ := M.mem_blockState' (i := false) (q := (false, true)) (B := Bᶜ)
  refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
  · simp [ho' x, M.samePlace_injective.eq_iff, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
      show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
  · simp [M.samePlace_injective.eq_iff, hab]
  · simp
  · simp [hc', M.samePlace_injective.eq_iff, hac.symm, hbc.symm]

/-- The corners of the middle state of the switched triangle, in the mirror image. -/
theorem mem_compl_mirrorBlock :
    M.crossingA ∈ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) ∧
      M.crossingB ∉ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) ∧
      M.crossingC ∉ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) := by
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := Bᶜ)
  have e := M.compl_mirrorBlock (i := false) (q := (true, false)) (B := B)
  exact ⟨(Iff.of_eq (congrArg (M.crossingA ∈ ·) e)).2 (ha.2 rfl),
    fun h => Bool.noConfusion (hb.1 ((Iff.of_eq (congrArg (M.crossingB ∈ ·) e)).1 h)),
    fun h => Bool.noConfusion (hc.1 ((Iff.of_eq (congrArg (M.crossingC ∈ ·) e)).1 h))⟩

/-- The link of a state of the retract to itself, read between the diagrams, is the identity. -/
theorem linkEntry_mirrorLinks_leftLink_self (J : Finset (Fin D.numCrossings)) :
    linkEntry k hD hD J J (mirrorLinks (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Jᶜ : Finset (Fin D.numCrossings)))) = 𝟙 _ := by
  refine (congrArg (fun l => linkEntry k hD hD J J (mirrorLinks l)) (M.leftLink_self _)).trans
    ((pointSurface_congr k hD hD (R' := Eq) ?_ ?_).trans (pointSurface_eq_id k hD _))
  · rintro p z ⟨p', q', rfl, rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rintro p _ rfl
    obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
    exact ⟨_, _, ⟨p', p', rfl, rfl, rfl⟩, rfl, rfl⟩

/-- From the middle state into the one with the small circle: a saddle and the birth of the
circle. -/
theorem linkEntry_mirrorLinks_leftLink_small (B : Finset M.Outer) :
    linkEntry k hD hD (M.mirrorBlock false (true, false) B) (M.mirrorBlock false (false, true) B)
        (mirrorLinks (M.leftLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock false (false, true) B)ᶜ : Finset (Fin D.numCrossings)))) =
      M.isTriangleMove_mirror.birthCircle hD k B := by
  have hm := M.isTriangleMove_mirror
  obtain ⟨-, hb', hc'⟩ := M.mem_compl_mirrorBlock (B := B)
  have hsmall : insert M.crossingB
      (((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).erase M.crossingA) =
      ((M.mirrorBlock false (false, true) B)ᶜ : Finset (Fin D.numCrossings)) :=
    (congrArg (fun Y : Finset (Fin D.mirror.numCrossings) =>
      insert M.crossingB (Finset.erase Y M.crossingA)) M.compl_mirrorBlock).trans
      ((M.insert_erase_blockState Bᶜ).trans
        (M.compl_mirrorBlock (i := false) (q := (false, true)) (B := B)).symm)
  have hne : ((M.mirrorBlock false (false, true) B)ᶜ : Finset (Fin D.numCrossings)) ≠
      (M.mirrorBlock false (true, false) B)ᶜ := fun e =>
    hb' ((congrArg (M.crossingB ∈ ·) (hsmall.trans e)).mp (Finset.mem_insert_self _ _))
  refine (congrArg (fun l => linkEntry k hD hD _ _ (mirrorLinks l))
    (M.leftLink_small hne hc' hsmall.symm)).trans ?_
  have hcut := hm.isCuts.1
  refine Eq.trans ?_ (Eq.trans (relabel_comp_saddle_comp_cup k hD hD
    (joinState_covBy_of_local (hm.not_mem _ _) hm.covBy_second.1 B)
    (B := M.mirrorBlock false (true, false) B) (φ := id) (Equiv.refl _) (fun _ => rfl)
    (Cobordism.matching_eq_of_isEmpty _ _)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hD hD B)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hD hD B)
    (inl (M.mirrorCornerEmb 0, M.mirrorBase 0 + orientSlot (!M.clockwise) 0))
    (fun z hz => hcut.circleEquiv_of_ne (hm.not_mem _ _) (hm.not_mem _ _) hD B hz)
    ?_).symm ?_)
  · have hbt := M.markedCircle_mirror_small hD B
    refine pointSurface_congr k hD hD (fun p z h => ?_) fun p z h => ?_
    · obtain ⟨p', q', ⟨rfl, hp⟩, rfl, rfl⟩ := h
      exact ⟨_, _, ⟨rfl, fun e => hp
        ((markedCircle_mirrorPoint_iff D _ _ _).1 (e.trans hbt.symm))⟩, rfl, rfl⟩
    · obtain ⟨z', rfl⟩ := mirrorPoint_surjective D z
      exact ⟨mirrorPoint D z', mirrorPoint D z', ⟨z', z', ⟨rfl, fun e => h.2
        (((markedCircle_mirrorPoint_iff D _ _ _).2 e).trans hbt)⟩, rfl, rfl⟩,
        ((closedCircleOf_eq_iff_markedCircle hD _ _).2 h.1).symm, rfl⟩
  · rintro (x | j)
    · obtain ⟨x' | j, hx', hS, hU⟩ := hm.exists_off_small (inl x)
      · exact ⟨inl x', markedCircle_ne_of_closed hD (hm.not_mem _ _) B hcut.closed hx',
          (markedCircle_eq_of_local hD B hS).symm, (markedCircle_eq_of_local hD B hU).symm⟩
      · exact j.elim0
    · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
  · have gen : ∀ {W X Y Z : UndottedCob k 0} (e : W ⟶ W) (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        e = 𝟙 W → ((e ≫ f) ≫ g) ≫ h = f ≫ g ≫ h := fun e f g h he => by
      rw [he, Category.id_comp, Category.assoc]
    exact gen _ _ _ _ (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _)))

/-- From the middle state no link leads to the other two states of the square. -/
theorem linkEntry_mirrorLinks_leftLink_corner (hq : q.1 = q.2) :
    linkEntry k hD hD (M.mirrorBlock false (true, false) B) (M.mirrorBlock false q B)
        (mirrorLinks (M.leftLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock false q B)ᶜ : Finset (Fin D.numCrossings)))) = 0 := by
  obtain ⟨ha', hb', -⟩ := M.mem_compl_mirrorBlock (B := B)
  obtain ⟨-, ha, hb, -⟩ := M.mem_blockState (i := false) (q := (!q.2, !q.1)) (B := Bᶜ)
  have e := M.compl_mirrorBlock (i := false) (q := q) (B := B)
  have ha₁ := (Iff.of_eq (congrArg (M.crossingA ∈ ·) e)).trans ha
  have hb₁ := (Iff.of_eq (congrArg (M.crossingB ∈ ·) e)).trans hb
  have hnone : ∀ {Y : Finset (Fin D.mirror.numCrossings)},
      Y = ((M.mirrorBlock false q B)ᶜ : Finset (Fin D.numCrossings)) →
        M.leftLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) Y =
          none := by
    rintro Y rfl
    refine M.leftLink_of_ne (fun e' => ?_) fun ⟨_, e'⟩ => ?_
    · have h₁ := ha₁.1 ((congrArg (M.crossingA ∈ ·) e').mpr ha')
      have h₂ := mt hb₁.2 fun h => hb' ((congrArg (M.crossingB ∈ ·) e').mp h)
      simp [hq] at h₁ h₂
      simp [h₁] at h₂
    · have h₁ := mt ha₁.2 fun h => by
        rcases Finset.mem_insert.1 ((congrArg (M.crossingA ∈ ·) e').mp h) with h | h
        exacts [M.crossing_ne.1 h, Finset.notMem_erase _ _ h]
      have h₂ := hb₁.1 ((congrArg (M.crossingB ∈ ·) e').mpr (Finset.mem_insert_self _ _))
      simp [hq] at h₁ h₂
      simp [h₁] at h₂
  rw [hnone rfl]
  rfl

/-- At the kept layer the forward link of the slid code is the renaming. -/
theorem linkEntry_mirrorLinks_rightLink_layer (q : Bool × Bool) (B : Finset M.Outer) :
    linkEntry k hD hD' (M.mirrorBlock true q B) (M.mirrorBlock' true q.swap B)
        (mirrorLinks (M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock' true q.swap B)ᶜ : Finset (Fin D'.numCrossings)))) =
      ((M.isTriangleMove_mirror.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).hom := by
  have hc : M.crossingC ∈ ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings)) :=
    (Iff.of_eq (congrArg (M.crossingC ∈ ·) M.compl_mirrorBlock)).2
      ((M.mem_blockState (i := true) (q := (!q.2, !q.1)) (B := Bᶜ)).2.2.2.2 rfl)
  have hlink : M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
      ((M.mirrorBlock' true q.swap B)ᶜ : Finset (Fin D'.numCrossings)) =
      some fun p p' => p' = M.isotopyPoint p :=
    (if_pos hc).trans (if_pos M.image_compl_mirrorBlock.symm)
  refine (congrArg (fun l => linkEntry k hD hD' _ _ (mirrorLinks l)) hlink).trans ?_
  rw [mirrorLinks_map, M.isotopyPoint_eq]
  exact (iso₀_hom_eq_pointSurface k hD hD' (M.isTriangleMove_mirror.layerEquiv q) B _
    (M.follows_mirrorPlaceEquiv hD true q.swap
      (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
      (fun s hs => (modelSlot_fixed s hs).2) M.circlesAgree_mirror_isotopy)
    fun _ => rfl).symm

/-- The links from the middle state into the slid square. -/
theorem rightLink_compl_mirrorBlock (Y : Finset (Fin D'.numCrossings)) :
    M.rightLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) Y =
      if Y = ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)) then
        some fun p p' => p' = M.bigonPoint p
      else if Y = ((M.mirrorBlock' false (false, true) B)ᶜ : Finset (Fin D'.numCrossings)) then
        some fun p p' => markedCircle (M.bigonPoint p)
            ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)) =
          markedCircle p'
            ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)) ∧
          markedCircle p' Y ≠ markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) Y
      else none := by
  refine (if_neg M.mem_compl_mirrorBlock.2.2).trans ?_
  have himg : ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
      M.samePlace = ((M.mirrorBlock' false (false, true) B)ᶜ : Finset (Fin D'.numCrossings)) :=
    M.image_compl_mirrorBlock
  exact congrArg₂ (fun T S : Finset (Fin D'.numCrossings) =>
    if Y = T then some fun p p' => p' = M.bigonPoint p
    else if Y = S then some fun p p' => markedCircle (M.bigonPoint p) T = markedCircle p' T ∧
      markedCircle p' Y ≠ markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) Y
    else none) M.insert_erase_image_mirrorBlock himg

/-- Into the matching state of the slid square the forward link is the renaming. -/
theorem linkEntry_mirrorLinks_rightLink_middle (B : Finset M.Outer) :
    linkEntry k hD hD' (M.mirrorBlock false (true, false) B)
        (M.mirrorBlock' false (true, false) B)
        (mirrorLinks (M.rightLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)))) =
      (M.isTriangleMove_mirror.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).hom := by
  refine (congrArg (fun l => linkEntry k hD hD' _ _ (mirrorLinks l))
    ((M.rightLink_compl_mirrorBlock _).trans (if_pos rfl))).trans ?_
  rw [mirrorLinks_map, M.bigonPoint_eq]
  exact (iso₀_hom_eq_pointSurface k hD hD' M.isTriangleMove_mirror.middleEquiv B _
    (M.follows_mirrorPlaceEquiv hD false (true, false)
      UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_mirror_bigon)
    fun _ => rfl).symm

/-- Into the state with the small circle it is the renaming, a saddle and the birth of the
circle. -/
theorem linkEntry_mirrorLinks_rightLink_small (B : Finset M.Outer) :
    linkEntry k hD hD' (M.mirrorBlock false (true, false) B)
        (M.mirrorBlock' false (false, true) B)
        (mirrorLinks (M.rightLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock' false (false, true) B)ᶜ : Finset (Fin D'.numCrossings)))) =
      (M.isTriangleMove_mirror.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).hom ≫
        M.isTriangleMove_mirror.symm.birthCircle hD' k B := by
  have hm := M.isTriangleMove_mirror
  have hne : ((M.mirrorBlock' false (false, true) B)ᶜ : Finset (Fin D'.numCrossings)) ≠
      (M.mirrorBlock' false (true, false) B)ᶜ := fun e => by
    have h := @(hm.symm.bijective_triangleState (Equiv.swap false true)).1
      ⟨true, (false, true), B⟩ ⟨true, (true, false), B⟩ (compl_injective e)
    simp at h
  refine (congrArg (fun l => linkEntry k hD hD' _ _ (mirrorLinks l))
    ((M.rightLink_compl_mirrorBlock _).trans ((if_neg hne).trans (if_pos rfl)))).trans ?_
  have hiso := circleEquiv_closedCircleOf hD hD' hm.middleEquiv B _
    (M.follows_mirrorPlaceEquiv hD false (true, false)
      UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_mirror_bigon) fun _ => rfl
  rw [← M.bigonPoint_eq] at hiso
  have hcut := hm.symm.isCuts.1
  refine Eq.trans ?_ (Eq.trans (relabel_comp_saddle_comp_cup k hD hD'
    (joinState_covBy_of_local (hm.symm.not_mem _ _) hm.symm.covBy_second.1 B)
    (B := M.mirrorBlock false (true, false) B) (φ := mirrorPointMap M.bigonPoint) _ hiso
    (hm.middleEquiv.localMatch.matching_eq hD hD' B)
    ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).circleEquiv hD' hD' B)
    ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).matching_eq hD' hD' B)
    (inl (M.mirrorSlidCornerEmb 0, M.mirrorSlidBase 0 + orientSlot (!M.clockwise) 0))
    (fun z hz => hcut.circleEquiv_of_ne (hm.symm.not_mem _ _) (hm.symm.not_mem _ _) hD' B hz)
    ?_).symm ?_)
  · have hbt := M.markedCircle_mirror_slid_small hD' B
    have hS := fun x y => markedCircle_mirrorPoint_iff D'
      (M.mirrorBlock' false (true, false) B) x y
    have hA := fun x y => markedCircle_mirrorPoint_iff D'
      (M.mirrorBlock' false (false, true) B) x y
    refine congrArg (fun R => pointSurface k hD hD' _ _ R)
      (funext fun p => funext fun z => propext ⟨?_, ?_⟩)
    · rintro ⟨p', q', ⟨he, hn⟩, rfl, rfl⟩
      refine ⟨?_, fun e => hn ((hA _ _).1 (e.trans hbt.symm))⟩
      rw [mirrorPointMap_mirrorPoint]
      exact (hS _ _).2 he
    · rintro ⟨he, hn⟩
      obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
      obtain ⟨q', rfl⟩ := mirrorPoint_surjective D' z
      rw [mirrorPointMap_mirrorPoint] at he
      exact ⟨p', q', ⟨(hS _ _).1 he, fun e => hn (((hA _ _).2 e).trans hbt)⟩, rfl, rfl⟩
  · rintro (x | j)
    · obtain ⟨x' | j, hx', hS, hU⟩ := hm.symm.exists_off_small (inl x)
      · exact ⟨inl x', markedCircle_ne_of_closed hD' (hm.symm.not_mem _ _) B hcut.closed hx',
          (markedCircle_eq_of_local hD' B hS).symm, (markedCircle_eq_of_local hD' B hU).symm⟩
      · exact j.elim0
    · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- From the middle state no link leads to the other two states of the slid square. -/
theorem linkEntry_mirrorLinks_rightLink_corner (hq : q.1 = q.2) :
    linkEntry k hD hD' (M.mirrorBlock false (true, false) B) (M.mirrorBlock' false q B)
        (mirrorLinks (M.rightLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock' false q B)ᶜ : Finset (Fin D'.numCrossings)))) = 0 := by
  have hne : ∀ q' : Bool × Bool, q'.1 ≠ q'.2 →
      ((M.mirrorBlock' false q B)ᶜ : Finset (Fin D'.numCrossings)) ≠
        (M.mirrorBlock' false q' B)ᶜ := fun q' h e => h <| by
    have h' := @(M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true)).1
      ⟨true, q, B⟩ ⟨true, q', B⟩ (compl_injective e)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, and_true] at h'
    exact h' ▸ hq
  refine (congrArg (fun l => linkEntry k hD hD' _ _ (mirrorLinks l))
    ((M.rightLink_compl_mirrorBlock _).trans
      ((if_neg (hne (true, false) (by decide))).trans
        (if_neg (hne (false, true) (by decide)))))).trans ?_
  rfl

end ReidemeisterThreeData

end Canon.LinkHomology
