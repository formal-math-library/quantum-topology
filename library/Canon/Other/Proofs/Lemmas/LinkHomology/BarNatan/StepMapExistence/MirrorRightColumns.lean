import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MirrorTrianglePiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MirrorTrianglePoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.CapSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# The projection of the slid code of a third move in the second configuration

In the second configuration the maps of points of the mirror images, read between the diagrams,
follow the slide of the switched triangle. So the columns of the projection of the slid code onto
the common retract are the upside-down surfaces of the links of the mirror images, with their
signs.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.mirrorEntry_right_layer`;
* `Canon.LinkHomology.ReidemeisterThreeData.mirrorEntry_right_middle`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut exit corners reverse)

variable {D D' : LinkDiagram}

/-- Maps of points between mirror images that agree on circles do so between the diagrams. -/
theorem circlesAgree_mirrorPointMap
    {ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram}
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {X : Finset (Fin D.mirror.numCrossings)} {X' : Finset (Fin D'.mirror.numCrossings)}
    (hB : (Bᶜ : Finset (Fin D.numCrossings)) = X) (hB' : (B'ᶜ : Finset (Fin D'.numCrossings)) = X')
    (h : CirclesAgree ψ X X') : CirclesAgree (mirrorPointMap ψ) B B' := fun p q => by
  subst hB hB'
  obtain ⟨p, rfl⟩ := mirrorPoint_surjective D p
  obtain ⟨q, rfl⟩ := mirrorPoint_surjective D q
  rw [mirrorPointMap_mirrorPoint, mirrorPointMap_mirrorPoint]
  exact ((ReidemeisterOneData.markedCircle_mirrorPoint_iff D' B' _ _).trans (h p q)).trans
    (ReidemeisterOneData.markedCircle_mirrorPoint_iff D B p q).symm

/-- The links along a map between mirror images, read between the diagrams. -/
theorem mirrorPoint_links_eq
    (ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram) :
    (fun (p : MarkedPoint D'.toUnorientedDiagram) (q : MarkedPoint D.toUnorientedDiagram) =>
      ∃ q' p', p' = ψ q' ∧ mirrorPoint D q' = q ∧ mirrorPoint D' p' = p) =
      fun p q => p = mirrorPointMap ψ q := by
  funext p q
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨q', p', rfl, rfl, rfl⟩
    exact (mirrorPointMap_mirrorPoint ψ q').symm
  · obtain ⟨q', rfl⟩ := mirrorPoint_surjective D q
    exact ⟨q', _, rfl, rfl, ((mirrorPointMap_mirrorPoint ψ q').symm.trans h.symm)⟩

namespace ReidemeisterThreeData

variable (k : Type*) [CommRing k] (M : ReidemeisterThreeData D.mirror D'.mirror)
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)
  {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

include hD in
/-- A transfer of points that fixes the ways out follows the switched slide on matched states. -/
theorem follows_mirrorPlaceEquiv (i' : Bool) (q' : Bool × Bool)
    (hmatch : UnorientedVirtualTangleDiagram.Triangle.Matches (corners i q) (corners i' q'))
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4} (hψ : ∀ s, IsOut s → ψ (modelSlot s) = modelSlot s)
    (hagree : CirclesAgree (mirrorPointMap (M.slidPoint ∘ M.localPoint ψ))
      (M.mirrorBlock i q B) (M.mirrorBlock' i' q' B))
    (x : Fin D.numCrossings × Fin 4) (y : Fin D'.numCrossings × Fin 4)
    (hy : (M.mirrorPlaceEquiv ∘ toExit (!M.clockwise) M.mirrorCornerEmb M.mirrorBase (corners i q))
      (inl x) = inl y) :
    markedCircle (mirrorPointMap (M.slidPoint ∘ M.localPoint ψ) (inl x))
        (M.mirrorBlock' i' q' B) = markedCircle (inl y) (M.mirrorBlock' i' q' B) := by
  have hoff : ∀ z : Fin D.numCrossings × Fin 4,
      (∀ l, M.localSlot l = (D.rotateSlots (mirrorShift D)).symm z → ψ l = l) →
      ∀ w, M.mirrorPlaceEquiv (inl z) = inl w →
      mirrorPointMap (M.slidPoint ∘ M.localPoint ψ) (inl z) = inl w := fun z hz w hw => by
    have hx : extendLocal M.localSlot ψ ((D.rotateSlots (mirrorShift D)).symm z) =
        (D.rotateSlots (mirrorShift D)).symm z := by
      by_cases h : ∃ l, M.localSlot l = (D.rotateSlots (mirrorShift D)).symm z
      · obtain ⟨l, hl⟩ := h
        rw [← hl, extendLocal_apply M.localSlot_injective, hz l hl]
      · exact extendLocal_of_not ψ fun l e => h ⟨l, e⟩
    show mirrorPoint D' (M.slidPoint (inl (extendLocal M.localSlot ψ _))) = _
    refine (congrArg (fun u => mirrorPoint D' (M.slidPoint (inl u))) hx).trans ?_
    refine (congrArg (mirrorPoint D') (M.slidPoint_inl _)).trans ?_
    exact congrArg inl (inl_injective hw)
  rw [Function.comp_apply] at hy
  by_cases hx : ∃ s, cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (!M.clockwise) M.mirrorCornerEmb M.mirrorBase s = inl x
  · obtain ⟨s, hs⟩ := hx
    have hloc := M.isTriangleMove_mirror.slide.frame.local_exit
      (readsState_triangleState (v := M.mirrorCornerEmb) (base := M.mirrorBase) i q) s
    replace hy := (congrArg M.mirrorPlaceEquiv ((congrArg (toExit (!M.clockwise) M.mirrorCornerEmb
      M.mirrorBase (corners i q)) hs).symm.trans (toExit_cornerPlace (corners i q) s))).symm.trans
      hy
    rw [hs] at hloc
    refine ((hagree _ _).2 (markedCircle_eq_of_local hD B hloc)).trans
      (congrArg (markedCircle · _) (hoff _ (fun l hl => ?_) y hy))
    have he := ((congrArg (D.rotateSlots (mirrorShift D)).symm
      (inl_injective (M.mirror_cornerPlace (exit (corners i q) s)))).trans
        (((D.rotateSlots (mirrorShift D)).symm_apply_apply _)))
    rw [show l = modelSlot (reverse (exit (corners i q) s)) from M.localSlot_injective
      ((hl.trans he).trans (inl_injective (M.cornerPlace_eq _)))]
    exact hψ _ ((UnorientedVirtualTangleDiagram.Triangle.isOut_reverse _).2 (hmatch.1 s).1)
  · replace hy := (congrArg M.mirrorPlaceEquiv (toExit_of_forall_ne
      (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (corners i q) (not_exists.1 hx))).symm.trans hy
    refine congrArg (markedCircle · _) (hoff x (fun l hl => absurd ?_ hx) y hy)
    obtain ⟨s, rfl⟩ : ∃ s, modelSlot (reverse s) = l :=
      (by decide : Function.Surjective fun s => modelSlot (reverse s)) l
    refine ⟨s, (M.mirror_cornerPlace s).trans ?_⟩
    rw [M.cornerPlace_eq]
    exact congrArg inl ((congrArg (D.rotateSlots (mirrorShift D)) hl).trans
      ((D.rotateSlots (mirrorShift D)).apply_symm_apply x))

/-- At a state of the layer the map of the isotopy, read between the diagrams, keeps circles. -/
theorem circlesAgree_mirror_isotopy :
    CirclesAgree (mirrorPointMap (M.slidPoint ∘ M.localPoint Triangle.isotopy))
      (M.mirrorBlock true q B) (M.mirrorBlock' true q.swap B) :=
  circlesAgree_mirrorPointMap (M.compl_mirrorBlock (i := true) (q := q) (B := B))
    (M.compl_mirrorBlock' (i := true) (q := q.swap) (B := B))
    (M.circlesAgree_isotopy (q := (!q.2, !q.1)) (B := Bᶜ))

/-- At the middle state the map of the bigon, read between the diagrams, keeps circles. -/
theorem circlesAgree_mirror_bigon :
    CirclesAgree (mirrorPointMap (M.slidPoint ∘ M.localPoint Triangle.bigon))
      (M.mirrorBlock false (true, false) B) (M.mirrorBlock' false (true, false) B) :=
  circlesAgree_mirrorPointMap (M.compl_mirrorBlock (i := false) (q := (true, false)) (B := B))
    (M.compl_mirrorBlock' (i := false) (q := (true, false)) (B := B))
    (M.circlesAgree_bigon (B := Bᶜ))

include hD' in
/-- The marked side of the slid small circle, read in the switched slid diagram, is on the circle
that the cut closes. -/
theorem markedCircle_mirror_slid_small (B : Finset M.Outer) :
    markedCircle (mirrorPoint D' (M.slidPoint (inl (M.crossingB, M.t))))
        (M.mirrorBlock' false (false, true) B) =
      markedCircle (inl (M.mirrorSlidCornerEmb 0,
          M.mirrorSlidBase 0 + orientSlot (!M.clockwise) 0))
        (M.mirrorBlock' false (false, true) B) := by
  rw [M.slidPoint_inl]
  refine markedCircle_eq_of_local hD' B (.symm _ _ ?_)
  have e := M.isTriangleMove.slide.map_corner (1, 0)
  rw [M.cornerPlace_eq, show UnorientedVirtualTangleDiagram.Triangle.slide (1, 0) = (0, 1)
    from rfl, show M.localSlot (modelSlot (1, 0)) = (M.crossingB, M.t) from
      M.localSlot_eq.2.2.2.2.2.1] at e
  have e' := (congrArg (mirrorPlace D') e).trans (M.mirror_slidCornerPlace (1, 0)).symm
  exact (congrArg (fun z => (ofLinkDiagram D').localSetoid M.mirrorOuterEmb'
    (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase false (false, true))
    (cornerPlace (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      (!M.clockwise) M.mirrorSlidCornerEmb M.mirrorSlidBase (0, 0)) z) e').mpr
    M.isTriangleMove_mirror.symm.small_corner.2

/-- The columns of the projection of the slid code onto a state of the layer are the renamings. -/
theorem mirrorEntry_right_layer (q : Bool × Bool) (B : Finset M.Outer)
    (A : Finset (Fin D'.numCrossings)) :
    mirrorEntry k hD' hD A (M.mirrorBlock true q B)
        (M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))) =
      ((layeredSplitting (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase
          (Equiv.swap false true j)) k hD'
          (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π false ≫
        (layerStates M.mirrorOuterEmb' k hD'
          (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π q.swap ≫
        (M.isTriangleMove_mirror.layerIso hD hD' k q).inv) A B := by
  have hm := M.isTriangleMove_mirror
  let L' : Bool → Bool × Bool → Finset (Fin D'.numCrossings) := fun j =>
    triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j)
  have hinv : ∀ σ, invertedPairs (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      (finCongr M.numCrossings_eq) σ = 0 := fun σ =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2)
  have hc : M.crossingC ∈ ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings)) :=
    (Iff.of_eq (congrArg (M.crossingC ∈ ·) M.compl_mirrorBlock)).2
      ((M.mem_blockState (i := true) (q := (!q.2, !q.1)) (B := Bᶜ)).2.2.2.2 rfl)
  have himg := M.image_compl_mirrorBlock (i := true) (q := q) (B := B)
  rw [IsTriangleMove.layerIso, LocalMatch.signedIso_inv]
  simp only [hinv, pow_zero]
  let φ : ∀ B : Finset M.Outer,
      (⟨stateSmoothing hD' (M.mirrorBlock' true q.swap B)⟩ : UndottedCob k 0) ⟶
        ⟨stateSmoothing hD (M.mirrorBlock true q B)⟩ := fun B =>
    (1 : k) • ((hm.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).inv
  have hb := hm.symm.bijective_triangleState (Equiv.swap false true)
  have hs : blockSign M.mirrorOuterEmb' (L' false q.swap) B = 0 :=
    (M.blockSign_mirrorBlock (i := true) (q := q.swap) (B := B)).2
  have hlink : ∀ Y, M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings)) Y =
      if Y = ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings)).image M.samePlace then
        some fun p p' => p' = M.isotopyPoint p else none := fun _ => if_pos hc
  refine (congrArg (mirrorEntry k hD' hD A _) (hlink _)).trans ?_
  by_cases h : M.mirrorBlock' true q.swap B = A
  · subst h
    refine Eq.trans ?_ (layer_π_comp_diagonal
      (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
      (hD := hD') (L := L') (j := false) (q := q.swap) hb φ B hs).symm
    refine Eq.trans ?_ (one_smul k _).symm
    rw [if_pos himg.symm, mirrorEntry_of_sum_eq
      ((congrArg (fun X : Finset (Fin D'.numCrossings) => ∑ c ∈ X, (c : ℕ)) himg.symm).trans
        M.sum_image_samePlace)]
    simp only [linkEntry, Option.map_some, Option.elim_some]
    rw [M.isotopyPoint_eq]
    refine (congrArg (fun R => pointSurface k hD' hD _ _ R) (mirrorPoint_links_eq _)).trans ?_
    exact (relabelIso_inv_eq_pointSurface k hD hD' _
      (circleEquiv_closedCircleOf hD hD' (hm.layerEquiv q) B _
        (M.follows_mirrorPlaceEquiv hD true q.swap
          (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
          (fun s hs => (modelSlot_fixed s hs).2) M.circlesAgree_mirror_isotopy)
        fun _ => rfl) _).symm
  · refine Eq.trans ?_ (layer_π_comp_diagonal_of_ne
      (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
      (hD := hD') (L := L') (j := false) (q := q.swap) hb φ B h).symm
    rw [if_neg fun e => h (compl_injective (himg.symm.trans e.symm))]
    exact smul_zero _

/-- The columns of the projection of the slid code onto the middle state. -/
theorem mirrorEntry_right_middle (B : Finset M.Outer) (A : Finset (Fin D'.numCrossings)) :
    mirrorEntry k hD' hD A (M.mirrorBlock false (true, false) B)
        (M.rightLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))) =
      ((layeredSplitting (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase
          (Equiv.swap false true j)) k hD'
          (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.swap false true))).π true ≫
        M.isTriangleMove_mirror.symm.squareProjection hD' k ≫
        (M.isTriangleMove_mirror.middleIso hD hD' k).inv) A B := by
  have hm := M.isTriangleMove_mirror
  have h2 := M.mirrorBase_two
  have h2' := hm.third.trans h2
  let L' : Bool → Bool × Bool → Finset (Fin D'.numCrossings) := fun j =>
    triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j)
  have hs : ∀ j, M.mirrorSlidCornerEmb j = M.samePlace (M.corner j) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) ((M.corner_injective.swap_apply 0 1 _).trans
      (congrArg M.corner (Equiv.swap_apply_self 0 1 j)))
  have hlt : ∀ j l : Fin 3, j < l → M.corner j < M.corner l := fun j l h =>
    Nat.add_lt_add_left (Fin.lt_def.1 h) _
  have hcap : IsTriangleMove.capSaddleExponent M.mirrorSlidCornerEmb = 1 := by
    unfold IsTriangleMove.capSaddleExponent
    rw [Finset.filter_singleton, Finset.filter_singleton, if_neg, if_neg]
    · rfl
    · rw [hs, hs]
      exact (hlt 0 2 (by decide)).le.not_gt
    · rw [hs, hs]
      exact (hlt 1 2 (by decide)).le.not_gt
  have hmid : (({M.mirrorCornerEmb 0} : Finset _).filter fun l => l < M.mirrorCornerEmb 2).card +
      (({M.mirrorSlidCornerEmb 2} : Finset _).filter fun l => l < M.mirrorSlidCornerEmb 0).card
        = 1 := by
    rw [Finset.filter_singleton, Finset.filter_singleton, if_pos, if_neg]
    · rfl
    · rw [hs, hs]
      exact (hlt 0 2 (by decide)).le.not_gt
    · exact hlt 1 2 (by decide)
  have hX := M.compl_mirrorBlock (i := false) (q := (true, false)) (B := B)
  obtain ⟨ho, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := Bᶜ)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hc₀ : M.crossingC ∉ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    fun h => Bool.noConfusion (hc.1 ((Iff.of_eq (congrArg (M.crossingC ∈ ·) hX)).1 h))
  have ha₀ : M.crossingA ∈ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    (Iff.of_eq (congrArg (M.crossingA ∈ ·) hX)).2 (ha.2 rfl)
  have hb₀ : M.crossingB ∉ ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) :=
    fun h => Bool.noConfusion (hb.1 ((Iff.of_eq (congrArg (M.crossingB ∈ ·) hX)).1 h))
  have himg : ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
      M.samePlace = ((M.mirrorBlock' false (false, true) B)ᶜ : Finset (Fin D'.numCrossings)) :=
    M.image_compl_mirrorBlock
  obtain ⟨ho', ha', hb', hc'⟩ := M.mem_blockState' (i := false) (q := (false, true)) (B := Bᶜ)
  have hbig₀ : insert (M.samePlace M.crossingB)
      ((M.blockState' false (false, true) Bᶜ).erase (M.samePlace M.crossingA)) =
      M.blockState' false (true, false) Bᶜ := by
    refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
    · simp [ho' x, M.samePlace_injective.eq_iff, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
    · simp [M.samePlace_injective.eq_iff, hab]
    · simp
    · simp [hc', M.samePlace_injective.eq_iff, hac.symm, hbc.symm]
  have hbig : insert (M.samePlace M.crossingB)
      ((((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
        M.samePlace).erase (M.samePlace M.crossingA)) =
      ((M.mirrorBlock' false (true, false) B)ᶜ : Finset (Fin D'.numCrossings)) :=
    ((congrArg (fun Y : Finset (Fin D'.mirror.numCrossings) => insert (M.samePlace M.crossingB)
      (Y.erase (M.samePlace M.crossingA))) (himg.trans (M.compl_mirrorBlock'
        (i := false) (q := (false, true)) (B := B)))).trans hbig₀).trans
      (M.compl_mirrorBlock' (i := false) (q := (true, false)) (B := B)).symm
  have hbij := hm.symm.bijective_triangleState (Equiv.swap false true)
  have hne : M.mirrorBlock' false (true, false) B ≠ M.mirrorBlock' false (false, true) B :=
    fun e => by
      have h := @hbij.1 ⟨true, (true, false), B⟩ ⟨true, (false, true), B⟩ e
      simp at h
  let ι : ∀ B : Finset M.Outer, (⟨stateSmoothing hD' (M.mirrorBlock' false (true, false) B)⟩ :
      UndottedCob k 0) ⟶ ⟨stateSmoothing hD (M.mirrorBlock false (true, false) B)⟩ := fun B =>
    ((-1) ^ 1 : k) • (hm.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).inv
  let φ₁ : ∀ B : Finset M.Outer, (⟨stateSmoothing hD' (M.mirrorBlock' false (true, false) B)⟩ :
      UndottedCob k 0) ⟶ ⟨stateSmoothing hD (M.mirrorBlock false (true, false) B)⟩ := fun B =>
    𝟙 _ ≫ ι B
  let φ₂ : ∀ B : Finset M.Outer, (⟨stateSmoothing hD' (M.mirrorBlock' false (false, true) B)⟩ :
      UndottedCob k 0) ⟶ ⟨stateSmoothing hD (M.mirrorBlock false (true, false) B)⟩ := fun B =>
    (((-1) ^ IsTriangleMove.capSaddleExponent M.mirrorSlidCornerEmb : k) •
      (((hm.symm.isCuts.2.1.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).iso hD' hD'
          B).hom ≫ UndottedCob.cap k _ ≫
        localSaddle k hD' (hm.symm.not_mem _ _) (hm.symm.covBys_odd h2').2.1.1 B)) ≫ ι B
  have gen : ∀ {V W : Mat_ (UndottedCob k 0)} {X₁ X₂ X₃ : Finset M.Outer → UndottedCob k 0}
      (p : V ⟶ W) (q : W ⟶ ⟨Finset M.Outer, X₁⟩) (φ : ∀ B, X₁ B ⟶ X₂ B) (ψ : ∀ B, X₂ B ⟶ X₃ B),
      (p ≫ q ≫ Mat_.diagonal φ) ≫ Mat_.diagonal ψ = p ≫ q ≫ Mat_.diagonal fun B => φ B ≫ ψ B :=
    fun p q φ ψ => by simp only [Category.assoc, Mat_.diagonal_comp_diagonal]
  have hμ : (hm.middleIso hD hD' k).inv = Mat_.diagonal ι := by
    rw [IsTriangleMove.middleIso, LocalMatch.signedIso_inv]
    simp only [h2, one_ne_zero, if_false, hmid]
    rfl
  have hu := (congrFun (congrFun (((Category.assoc _ _ _).symm.trans (congrArg₂ (fun a b => a ≫ b)
    (hm.symm.comp_squareProjection_eq hD' h2' ((layeredSplitting (L := L') k hD' hbij).π true))
      hμ)).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (fun a b => a + b) (gen _ _ _ _) (gen _ _ _ _)))) A) B).trans
    (Mat_.add_apply _ _ _ _)
  refine Eq.trans ?_ hu.symm
  clear hu
  have hp₁ := fun B => layer_π_comp_diagonal
    (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
    (hD := hD') (L := L') (j := true) (q := (true, false)) hbij φ₁ B
    M.blockSign_mirrorBlock.2
  have hp₂ := fun B => layer_π_comp_diagonal
    (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
    (hD := hD') (L := L') (j := true) (q := (false, true)) hbij φ₂ B
    M.blockSign_mirrorBlock.2
  have hn₁ := fun B (h : M.mirrorBlock' false (true, false) B ≠ A) => layer_π_comp_diagonal_of_ne
    (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
    (hD := hD') (L := L') (j := true) (q := (true, false)) hbij φ₁ B h
  have hn₂ := fun B (h : M.mirrorBlock' false (false, true) B ≠ A) => layer_π_comp_diagonal_of_ne
    (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram) (o := M.mirrorOuterEmb')
    (hD := hD') (L := L') (j := true) (q := (false, true)) hbij φ₂ B h
  let add₂ {W V : UndottedCob k 0} (a b : W ⟶ V) : W ⟶ V := a + b
  have hlink : ∀ Y, M.rightLink
      ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)) Y =
      if Y = insert (M.samePlace M.crossingB)
          ((((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
            M.samePlace).erase (M.samePlace M.crossingA)) then
        some fun p p' => p' = M.bigonPoint p
      else if Y = ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
          M.samePlace then
        some fun p p' => markedCircle (M.bigonPoint p) (insert (M.samePlace M.crossingB)
            ((((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
              M.samePlace).erase (M.samePlace M.crossingA))) =
          markedCircle p' (insert (M.samePlace M.crossingB)
            ((((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings)).image
              M.samePlace).erase (M.samePlace M.crossingA))) ∧
          markedCircle p' Y ≠ markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) Y
      else none := fun _ => if_neg hc₀
  refine (congrArg (mirrorEntry k hD' hD A _) (hlink _)).trans ?_
  have hiso := circleEquiv_closedCircleOf hD hD' hm.middleEquiv B _
    (M.follows_mirrorPlaceEquiv hD false (true, false)
      UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_mirror_bigon) fun _ => rfl
  rw [← M.bigonPoint_eq] at hiso
  by_cases h₁ : M.mirrorBlock' false (true, false) B = A
  · subst h₁
    refine Eq.trans ?_ (congrArg₂ add₂ (hp₁ B) (hn₂ B hne.symm)).symm
    refine Eq.trans ?_ (add_zero _).symm
    refine Eq.trans ?_ (Category.id_comp _).symm
    rw [if_pos hbig.symm, mirrorEntry_of_sum_eq_succ ((congrArg
      (fun X : Finset (Fin D'.numCrossings) => ∑ c ∈ X, (c : ℕ)) hbig.symm).trans
        (M.sum_exchange' ha₀ hb₀))]
    simp only [linkEntry, Option.map_some, Option.elim_some, ι, pow_one]
    refine congrArg ((-1 : k) • ·)
      ((congrArg (fun R => pointSurface k hD' hD _ _ R) (mirrorPoint_links_eq _)).trans ?_)
    exact (relabelIso_inv_eq_pointSurface k hD hD' _ hiso _).symm
  rw [if_neg fun e => h₁ (compl_injective (hbig.symm.trans e.symm))]
  by_cases h₂ : M.mirrorBlock' false (false, true) B = A
  · subst h₂
    refine Eq.trans ?_ (congrArg₂ add₂ (hn₁ B h₁) (hp₂ B)).symm
    refine Eq.trans ?_ (zero_add _).symm
    rw [if_pos himg.symm, mirrorEntry_of_sum_eq ((congrArg
      (fun X : Finset (Fin D'.numCrossings) => ∑ c ∈ X, (c : ℕ)) himg.symm).trans
        M.sum_image_samePlace)]
    simp only [linkEntry, Option.map_some, Option.elim_some]
    have gen₂ : ∀ {U V W Y Z : UndottedCob k 0} (i : ℕ) (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Y)
        (d : Y ⟶ Z), (((-1) ^ i : k) • (a ≫ b ≫ c)) ≫ (((-1) ^ i : k) • d) = a ≫ b ≫ c ≫ d :=
      fun i a b c d => by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add,
          Even.neg_one_pow ⟨i, rfl⟩, one_smul, Category.assoc, Category.assoc]
    refine Eq.trans ?_ ((congrArg (fun x : ℕ =>
      (((-1) ^ x : k) • (((hm.symm.isCuts.2.1.localMatch (hm.symm.not_mem _ _)
        (hm.symm.not_mem _ _)).iso hD' hD' B).hom ≫ UndottedCob.cap k _ ≫
        localSaddle k hD' (hm.symm.not_mem _ _) (hm.symm.covBys_odd h2').2.1.1 B)) ≫ ι B)
      hcap).trans (gen₂ 1 _ _ _ _)).symm
    have hcut := hm.symm.isCuts.2.1
    refine Eq.trans ?_ (cap_comp_saddle_comp_relabel k hD hD'
      (joinState_covBy_of_local (hm.symm.not_mem _ _) (hm.symm.covBys_odd h2').2.1.1 B) _ hiso
      (hm.middleEquiv.localMatch.matching_eq hD hD' B)
      ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).circleEquiv hD' hD' B)
      ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).matching_eq hD' hD' B)
      (inl (M.mirrorSlidCornerEmb 0, M.mirrorSlidBase 0 + orientSlot (!M.clockwise) 0))
      (fun z hz => hcut.circleEquiv_of_ne (hm.symm.not_mem _ _) (hm.symm.not_mem _ _) hD' B hz)
      ?_).symm
    · refine congrArg (fun R => pointSurface k hD' hD _ _ R)
        (funext fun p => funext fun z => propext ?_)
      have hbt := M.markedCircle_mirror_slid_small hD' B
      have hS := fun x y => (ReidemeisterOneData.markedCircle_mirrorPoint_iff D'
        (M.mirrorBlock' false (true, false) B) x y).trans
          (Iff.of_eq (congrArg (fun Y : Finset (Fin D'.numCrossings) =>
            markedCircle x Y = markedCircle y Y) hbig.symm))
      have hA := fun x y => ReidemeisterOneData.markedCircle_mirrorPoint_iff D'
        (M.mirrorBlock' false (false, true) B) x y
      constructor
      · rintro ⟨q', p', ⟨he, hn⟩, rfl, rfl⟩
        refine ⟨?_, fun e => hn ((hA _ _).1 (e.trans hbt.symm))⟩
        rw [mirrorPointMap_mirrorPoint]
        exact (hS _ _).2 he
      · rintro ⟨he, hn⟩
        obtain ⟨p', rfl⟩ := mirrorPoint_surjective D' p
        obtain ⟨q', rfl⟩ := mirrorPoint_surjective D z
        rw [mirrorPointMap_mirrorPoint] at he
        exact ⟨q', p', ⟨(hS _ _).1 he, fun e => hn (((hA _ _).2 e).trans hbt)⟩, rfl, rfl⟩
    · rintro (x | j)
      · obtain ⟨x' | j, hx', hS, hU⟩ := hm.symm.exists_off_small_empty (inl x)
        · exact ⟨inl x', markedCircle_ne_of_closed hD' (hm.symm.not_mem _ _) B hcut.closed hx',
            (markedCircle_eq_of_local hD' B hS).symm, (markedCircle_eq_of_local hD' B hU).symm⟩
        · exact j.elim0
      · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
  refine Eq.trans ?_ (congrArg₂ add₂ (hn₁ B h₁) (hn₂ B h₂)).symm
  rw [if_neg fun e => h₂ (compl_injective (himg.symm.trans e.symm))]
  exact (smul_zero _).trans (add_zero _).symm

end ReidemeisterThreeData

end Canon.LinkHomology

end
