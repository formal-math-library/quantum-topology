import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SaddleDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveFrame
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.TriangleRows
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleParts
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# The formal maps of a third Reidemeister move exist

The brackets of the two sides retract onto one cone, and the rows of the two inclusions are the
identity and the saddle with a disc on the small circle, for the slid diagram after the planar
isotopy. So projecting from the one side and including into the other is Bar-Natan's map.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut exit corners)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The states of `D` with given smoothings at the corners and given outer state. -/
abbrev blockState (i : Bool) (q : Bool × Bool) (B : Finset M.Outer) : Finset (Fin D.numCrossings) :=
  extendedState M.outerEmb (triangleState M.cornerEmb M.triangleBase i q) B

/-- The states of `D'` with given smoothings at the corners and given outer state. -/
abbrev blockState' (i : Bool) (q : Bool × Bool) (B : Finset M.Outer) :
    Finset (Fin D'.numCrossings) :=
  extendedState M.outerEmb' (triangleState M.slidCornerEmb M.slidBase i q) B

variable {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

theorem mem_blockState :
    (∀ x : M.Outer, x.1 ∈ M.blockState i q B ↔ x ∈ B) ∧
      (M.crossingA ∈ M.blockState i q B ↔ q.1 = true) ∧
      (M.crossingB ∈ M.blockState i q B ↔ q.2 = true) ∧
      (M.crossingC ∈ M.blockState i q B ↔ i = true) := by
  have hm := M.isTriangleMove
  refine ⟨fun x => preimage_joinState (hm.not_mem _ _) B x, ?_, ?_, ?_⟩ <;>
    refine (mem_joinState_of_local fun x => fun e => ?_).trans ?_
  · exact x.2 0 e.symm
  · exact hm.mem_iff.1
  · exact x.2 1 e.symm
  · exact hm.mem_iff.2.1
  · exact x.2 2 e.symm
  · refine hm.mem_iff.2.2.trans ?_
    simp [M.triangleBase_two]

theorem eq_blockState {X : Finset (Fin D.numCrossings)} (ho : ∀ x : M.Outer, x.1 ∈ X ↔ x ∈ B)
    (ha : M.crossingA ∈ X ↔ q.1 = true) (hb : M.crossingB ∈ X ↔ q.2 = true)
    (hc : M.crossingC ∈ X ↔ i = true) : X = M.blockState i q B := by
  obtain ⟨ho', ha', hb', hc'⟩ := M.mem_blockState (i := i) (q := q) (B := B)
  ext x
  by_cases hx : ∀ j, M.corner j ≠ x
  · exact (ho ⟨x, hx⟩).trans (ho' ⟨x, hx⟩).symm
  · push Not at hx
    obtain ⟨j, rfl⟩ := hx
    fin_cases j
    exacts [ha.trans ha'.symm, hb.trans hb'.symm, hc.trans hc'.symm]

theorem mem_blockState' :
    (∀ x : M.Outer, M.samePlace x.1 ∈ M.blockState' i q B ↔ x ∈ B) ∧
      (M.samePlace M.crossingA ∈ M.blockState' i q B ↔ q.2 = true) ∧
      (M.samePlace M.crossingB ∈ M.blockState' i q B ↔ q.1 = true) ∧
      (M.samePlace M.crossingC ∈ M.blockState' i q B ↔ i = true) := by
  have hm := M.isTriangleMove
  have hs : ∀ j, M.slidCornerEmb j = M.samePlace (M.corner (Equiv.swap 0 1 j)) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 j)
  refine ⟨fun x => preimage_joinState (hm.not_mem' _ _) B x, ?_, ?_, ?_⟩ <;>
    refine (mem_joinState_of_local fun x => fun e => ?_).trans ?_
  · exact x.2 0 (M.samePlace_injective e).symm
  · rw [show M.samePlace M.crossingA = M.slidCornerEmb 1 from (hs 1).symm]
    exact hm.symm.mem_iff.2.1
  · exact x.2 1 (M.samePlace_injective e).symm
  · rw [show M.samePlace M.crossingB = M.slidCornerEmb 0 from (hs 0).symm]
    exact hm.symm.mem_iff.1
  · exact x.2 2 (M.samePlace_injective e).symm
  · rw [show M.samePlace M.crossingC = M.slidCornerEmb 2 from (hs 2).symm]
    refine hm.symm.mem_iff.2.2.trans ?_
    simp [hm.third.trans M.triangleBase_two]

theorem eq_blockState' {X : Finset (Fin D'.numCrossings)}
    (ho : ∀ x : M.Outer, M.samePlace x.1 ∈ X ↔ x ∈ B)
    (ha : M.samePlace M.crossingA ∈ X ↔ q.2 = true) (hb : M.samePlace M.crossingB ∈ X ↔ q.1 = true)
    (hc : M.samePlace M.crossingC ∈ X ↔ i = true) : X = M.blockState' i q B := by
  obtain ⟨ho', ha', hb', hc'⟩ := M.mem_blockState' (i := i) (q := q) (B := B)
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
  by_cases hx : ∀ j, M.corner j ≠ x
  · exact (ho ⟨x, hx⟩).trans (ho' ⟨x, hx⟩).symm
  · push Not at hx
    obtain ⟨j, rfl⟩ := hx
    fin_cases j
    exacts [ha.trans ha'.symm, hb.trans hb'.symm, hc.trans hc'.symm]

/-- The states of `D'` in the same places as those of a block of `D`. -/
theorem image_blockState :
    (M.blockState i q B).image M.samePlace = M.blockState' i q.swap B := by
  obtain ⟨ho, ha, hb, hc⟩ := M.mem_blockState (i := i) (q := q) (B := B)
  exact M.eq_blockState' (fun x => (M.samePlace_injective.mem_finset_image).trans (ho x))
    (M.samePlace_injective.mem_finset_image.trans ha)
    (M.samePlace_injective.mem_finset_image.trans hb)
    (M.samePlace_injective.mem_finset_image.trans hc)

theorem agreeOutside_blockState {i' : Bool} {q' : Bool × Bool} :
    M.AgreeOutside (M.blockState i q B) (M.blockState' i' q' B) := fun c hc =>
  (M.mem_blockState'.1 ⟨c, hc⟩).trans (M.mem_blockState.1 ⟨c, hc⟩).symm

/-- Outer crossings come first, so blocks of states carry no sign. -/
theorem blockSign_blockState :
    blockSign M.outerEmb (triangleState M.cornerEmb M.triangleBase i q) B = 0 ∧
      blockSign M.outerEmb' (triangleState M.slidCornerEmb M.slidBase i q) B = 0 := by
  constructor <;> refine blockSign_eq_zero (fun _ _ h => h) (fun x y hy => ?_) B <;>
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
  · exact M.lt_corner x.2 j
  · show M.samePlace x.1 < Fin.cast M.numCrossings_eq _
    rw [show Equiv.swap M.crossingA M.crossingB (M.cornerEmb j) = M.corner (Equiv.swap 0 1 j) from
      M.corner_injective.swap_apply 0 1 j]
    exact M.lt_corner x.2 _

include hD in
/-- A transfer of points that fixes the ways out follows the maps of places of matched states. -/
theorem follows_placeMap (i' : Bool) (q' : Bool × Bool)
    (hmatch : UnorientedVirtualTangleDiagram.Triangle.Matches (corners i q) (corners i' q'))
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4} (hψ : ∀ s, IsOut s → ψ (modelSlot s) = modelSlot s)
    (hagree : CirclesAgree (M.slidPoint ∘ M.localPoint ψ) (M.blockState i q B)
      (M.blockState' i' q' B))
    (x : Fin D.numCrossings × Fin 4) (y : Fin D'.numCrossings × Fin 4)
    (hy : (M.placeEquiv ∘ toExit M.clockwise M.cornerEmb M.triangleBase (corners i q)) (inl x) =
      inl y) :
    markedCircle ((M.slidPoint ∘ M.localPoint ψ) (inl x)) (M.blockState' i' q' B) =
      markedCircle (inl y) (M.blockState' i' q' B) := by
  have hoff : ∀ x : Fin D.numCrossings × Fin 4, (∀ l, M.localSlot l = x → ψ l = l) →
      (M.slidPoint ∘ M.localPoint ψ) (inl x) = inl (M.slideEquiv x) := fun x hx => by
    rw [Function.comp_apply, ← M.slidPoint_inl]
    refine congrArg M.slidPoint (congrArg inl ?_)
    by_cases h : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := h
      rw [extendLocal_apply M.localSlot_injective, hx l rfl]
    · exact extendLocal_of_not ψ fun l e => h ⟨l, e⟩
  rw [Function.comp_apply] at hy
  by_cases hx : ∃ s, cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      M.clockwise M.cornerEmb M.triangleBase s = inl x
  · obtain ⟨s, hs⟩ := hx
    have hfr := M.isTriangleMove.slide.frame
    have hloc := hfr.local_exit (readsState_triangleState (v := M.cornerEmb)
      (base := M.triangleBase) i q) s
    replace hy := (congrArg M.placeEquiv (toExit_cornerPlace (corners i q) s)).symm.trans
      ((congrArg (fun z => M.placeEquiv (toExit M.clockwise M.cornerEmb M.triangleBase
        (corners i q) z)) hs).trans hy)
    rw [M.cornerPlace_eq] at hy
    rw [M.cornerPlace_eq] at hs
    rw [M.cornerPlace_eq, M.cornerPlace_eq] at hloc
    obtain rfl : M.localSlot (modelSlot s) = x := inl_injective hs
    obtain rfl : M.slideEquiv (M.localSlot (modelSlot (exit (corners i q) s))) = y :=
      inl_injective hy
    refine ((hagree _ _).2 (markedCircle_eq_of_local hD B hloc)).trans
        (congrArg (markedCircle · _) ?_)
    refine hoff _ fun l hl => ?_
    rw [M.localSlot_injective hl]
    exact hψ _ (hmatch.1 s).1
  · replace hy := (congrArg M.placeEquiv (toExit_of_forall_ne (D :=
      (ofLinkDiagram D).toUnorientedVirtualTangleDiagram) (corners i q)
        (not_exists.1 hx))).symm.trans hy
    obtain rfl : M.slideEquiv x = y := inl_injective hy
    refine congrArg (markedCircle · _) (hoff x fun l hl => absurd ?_ hx)
    obtain ⟨s, rfl⟩ : ∃ s, modelSlot s = l := (by decide : Function.Surjective modelSlot) l
    exact ⟨s, (M.cornerPlace_eq s).trans (congrArg inl hl)⟩

theorem modelSlot_fixed (s : Slot) (hs : IsOut s) :
    Triangle.bigon (modelSlot s) = modelSlot s ∧ Triangle.isotopy (modelSlot s) = modelSlot s := by
  revert s; decide

theorem circlesAgree_bigon :
    CirclesAgree (M.slidPoint ∘ M.localPoint Triangle.bigon) (M.blockState false (true, false) B)
      (M.blockState' false (true, false) B) := by
  refine M.circlesAgree_slid (χ := Triangle.collapse (2, 2) (0, 3) (0, 3))
    M.agreeOutside_blockState ?_
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨-, ha', hb', hc'⟩ := M.mem_blockState' (i := false) (q := (true, false)) (B := B)
  rw [M.cornerBits_eq, M.cornerBits'_eq]
  simp only [ha, hb, hc, ha', hb', hc']
  exact Triangle.match_bigon

theorem circlesAgree_isotopy :
    CirclesAgree (M.slidPoint ∘ M.localPoint Triangle.isotopy) (M.blockState true q B)
      (M.blockState' true q.swap B) := by
  obtain ⟨χ, hχ⟩ := match_isotopy q.1 q.2
  refine M.circlesAgree_slid (χ := χ) M.agreeOutside_blockState ?_
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := true) (q := q) (B := B)
  obtain ⟨-, ha', hb', hc'⟩ := M.mem_blockState' (i := true) (q := q.swap) (B := B)
  rw [M.cornerBits_eq, M.cornerBits'_eq]
  simpa [ha, hb, hc, ha', hb', hc'] using hχ

/-- A block of states of `D` in a layer, among all of them. -/
abbrev blockInclusion (i : Bool) (q : Bool × Bool) :
    blockStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase i q) ⟶ allStates k hD :=
  (layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase i)).ι q ≫
    (layeredSplitting (L := fun j => triangleState M.cornerEmb M.triangleBase j) k hD
      (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool))).ι i

/-- A block of states of `D'` in a layer, among all of them. -/
abbrev blockInclusion' (i : Bool) (q : Bool × Bool) :
    blockStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase i q) ⟶
      allStates k hD' :=
  (layerStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase i)).ι q ≫
    (layeredSplitting (L := fun j => triangleState M.slidCornerEmb M.slidBase j) k hD'
      (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool))).ι i

theorem inSummand_blockState :
    M.InSummand (M.blockState i q B) ↔ i = true ∨ q = (true, false) := by
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := i) (q := q) (B := B)
  rw [InSummand, ha, hb, hc]
  obtain ⟨x, y⟩ := q
  simp

theorem diagonal_comp_blockInclusion {i₀ : Bool} {q₀ : Bool × Bool}
    (φ : ∀ B, (⟨stateSmoothing hD (M.blockState i₀ q₀ B)⟩ : UndottedCob k 0) ⟶
      ⟨stateSmoothing hD (M.blockState i q B)⟩) (B : Finset M.Outer) :
    (Mat_.diagonal φ ≫ M.blockInclusion k hD i q) B (M.blockState i q B) = φ B ∧
      ∀ S, M.blockState i q B ≠ S → (Mat_.diagonal φ ≫ M.blockInclusion k hD i q) B S = 0 :=
  ⟨diagonal_comp_layer_ι (L := fun j => triangleState M.cornerEmb M.triangleBase j) (q := q)
      (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool)) φ B M.blockSign_blockState.1,
    fun _ h => diagonal_comp_layer_ι_of_ne (L := fun j => triangleState M.cornerEmb
        M.triangleBase j)
      (q := q) (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool)) φ B h⟩

theorem diagonal_comp_blockInclusion' {hD : (ofLinkDiagram D).IsPlanar} {i₀ : Bool}
    {q₀ : Bool × Bool}
    (φ : ∀ B, (⟨stateSmoothing hD (M.blockState i₀ q₀ B)⟩ : UndottedCob k 0) ⟶
      ⟨stateSmoothing hD' (M.blockState' i q B)⟩) (B : Finset M.Outer) :
    (Mat_.diagonal φ ≫ M.blockInclusion' k hD' i q) B (M.blockState' i q B) = φ B ∧
      ∀ S, M.blockState' i q B ≠ S → (Mat_.diagonal φ ≫ M.blockInclusion' k hD' i q) B S = 0 :=
  ⟨diagonal_comp_layer_ι (L := fun j => triangleState M.slidCornerEmb M.slidBase j) (q := q)
      (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool)) φ B
      M.blockSign_blockState.2,
    fun _ h => diagonal_comp_layer_ι_of_ne (L := fun j => triangleState M.slidCornerEmb
        M.slidBase j)
      (q := q) (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool)) φ B h⟩

theorem linkEntry_left_layer (q : Bool × Bool) (B : Finset M.Outer)
    (A : Finset (Fin D.numCrossings)) :
    linkEntry k hD hD (M.blockState true q B) A (M.leftLink (M.blockState true q B) A) =
      M.blockInclusion k hD true q B A := by
  have hc := (M.mem_blockState (i := true) (q := q) (B := B)).2.2.2.2 rfl
  rw [show M.blockInclusion k hD true q = Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD
    (M.blockState true q B)⟩ : UndottedCob k 0)) ≫ M.blockInclusion k hD true q from
      ((congrArg (· ≫ _) (Mat_.diagonal_id _)).trans (Category.id_comp _)).symm]
  by_cases h : M.blockState true q B = A
  · subst h
    refine Eq.trans ?_ ((M.diagonal_comp_blockInclusion k hD _ B).1).symm
    rw [leftLink, if_pos rfl]
    exact pointSurface_eq_id k hD _
  · refine Eq.trans ?_ ((M.diagonal_comp_blockInclusion k hD _ B).2 _ h).symm
    rw [leftLink, if_neg (Ne.symm h), if_neg fun e => e.1 hc]
    rfl

theorem linkEntry_right_layer (q : Bool × Bool) (B : Finset M.Outer)
    (A : Finset (Fin D'.numCrossings)) :
    linkEntry k hD hD' (M.blockState true q B) A (M.rightLink (M.blockState true q B) A) =
      ((M.isTriangleMove.layerIso hD hD' k q).hom ≫ M.blockInclusion' k hD' true q.swap) B A := by
  have hc := (M.mem_blockState (i := true) (q := q) (B := B)).2.2.2.2 rfl
  have hinv : ∀ σ, invertedPairs (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      (finCongr M.numCrossings_eq) σ = 0 := fun σ =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2)
  rw [IsTriangleMove.layerIso, LocalMatch.signedIso_hom]
  simp only [hinv, pow_zero]
  rw [rightLink]
  simp only [M.image_blockState, if_pos hc]
  by_cases h : M.blockState' true q.swap B = A
  · subst h
    refine Eq.trans ?_ ((M.diagonal_comp_blockInclusion' k hD' _ B).1).symm
    rw [one_smul, if_pos rfl, M.isotopyPoint_eq]
    exact (iso₀_hom_eq_pointSurface k hD hD' (M.isTriangleMove.layerEquiv q) B _
      (M.follows_placeMap hD true q.swap (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
        (fun s hs => (modelSlot_fixed s hs).2) M.circlesAgree_isotopy)
      fun _ => rfl).symm
  · refine Eq.trans ?_ ((M.diagonal_comp_blockInclusion' k hD' _ B).2 _ h).symm
    rw [if_neg (Ne.symm h)]
    rfl

theorem linkEntry_left_middle (B : Finset M.Outer) (A : Finset (Fin D.numCrossings)) :
    linkEntry k hD hD (M.blockState false (true, false) B) A
        (M.leftLink (M.blockState false (true, false) B) A) =
      (M.isTriangleMove.squareInclusion hD k ≫
        (layeredSplitting (L := fun j => triangleState M.cornerEmb M.triangleBase j) k hD
          (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool))).ι false) B A := by
  have hm := M.isTriangleMove
  obtain ⟨ho, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hsmall : insert M.crossingB ((M.blockState false (true, false) B).erase M.crossingA) =
      M.blockState false (false, true) B := by
    refine M.eq_blockState (fun x => ?_) ?_ ?_ ?_
    · simp [ho x, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
    · simp [hab]
    · simp
    · simp [hc, hac.symm, hbc.symm]
  have hne : M.blockState false (true, false) B ≠ M.blockState false (false, true) B := fun e => by
    have h := (M.mem_blockState (i := false) (q := (false, true)) (B := B)).2.1
    rw [← e] at h
    simpa using h.1 (ha.2 rfl)
  rw [hm.squareInclusion_comp_eq hD M.triangleBase_two]
  refine Eq.trans ?_ (Mat_.add_apply (M := blockStates M.outerEmb k hD
    (triangleState M.cornerEmb M.triangleBase false (true, false))) (N := allStates k hD)
      _ _ B A).symm
  simp only [leftLink, hsmall]
  by_cases h₁ : M.blockState false (true, false) B = A
  · subst h₁
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion k hD _ B).1)
      ((M.diagonal_comp_blockInclusion k hD _ B).2 _ hne.symm)).symm
    rw [if_pos rfl]
    exact (pointSurface_eq_id k hD _).trans (add_zero _).symm
  rw [if_neg (Ne.symm h₁)]
  by_cases h₂ : M.blockState false (false, true) B = A
  · subst h₂
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion k hD _ B).2 _ h₁)
      ((M.diagonal_comp_blockInclusion k hD _ B).1)).symm
    rw [if_pos ⟨fun h => Bool.noConfusion (hc.1 h), rfl⟩, zero_add]
    have hcut := hm.isCuts.1
    have hcov := hm.covBys_even M.triangleBase_two
    refine Eq.trans ?_ (Eq.trans (relabel_comp_saddle_comp_cup k hD hD
      (joinState_covBy_of_local (hm.not_mem _ _) hcov.2.1.1 B)
      (B := M.blockState false (true, false) B) (φ := id) (Equiv.refl _) (fun _ => rfl)
      (Cobordism.matching_eq_of_isEmpty _ _)
      ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hD hD B)
      ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hD hD B)
      (inl (M.cornerEmb 0, M.triangleBase 0 + orientSlot M.clockwise 0))
      (fun z hz => hcut.circleEquiv_of_ne (hm.not_mem _ _) (hm.not_mem _ _) hD B hz)
      ?_).symm ?_)
    · refine pointSurface_congr k hD hD (fun p z h => ?_) fun p z h => ?_
      all_goals
        have hbt : markedCircle (inl (M.crossingB, M.t)) (M.blockState false (false, true) B) =
            markedCircle (inl (M.cornerEmb 0, M.triangleBase 0 + orientSlot M.clockwise 0))
              (M.blockState false (false, true) B) := by
          refine markedCircle_eq_of_local hD B (.symm _ _ ?_)
          have e : cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
              M.clockwise M.cornerEmb M.triangleBase (1, 0) = inl (M.crossingB, M.t) :=
            (M.cornerPlace_eq (1, 0)).trans (congrArg inl M.localSlot_eq.2.2.2.2.2.1)
          exact e ▸ hm.small_corner.2
      · obtain ⟨rfl, hz⟩ := h
        exact ⟨z, z, ⟨rfl, fun e => hz (e.trans hbt.symm)⟩, rfl, rfl⟩
      · exact ⟨z, z, ⟨rfl, fun e => h.2 (e.trans hbt)⟩,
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
  refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion k hD _ B).2 _ h₁)
    ((M.diagonal_comp_blockInclusion k hD _ B).2 _ h₂)).symm
  rw [if_neg fun e => h₂ e.2.symm]
  exact (add_zero _).symm

theorem linkEntry_right_middle (B : Finset M.Outer) (A : Finset (Fin D'.numCrossings)) :
    linkEntry k hD hD' (M.blockState false (true, false) B) A
        (M.rightLink (M.blockState false (true, false) B) A) =
      ((M.isTriangleMove.middleIso hD hD' k).hom ≫ M.isTriangleMove.symm.squareInclusion hD' k ≫
        (layeredSplitting (L := fun j => triangleState M.slidCornerEmb M.slidBase j) k hD'
          (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool))).ι false) B A := by
  have hm := M.isTriangleMove
  have h2 := M.triangleBase_two
  have h2' := hm.third.trans h2
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ho', ha', hb', hc'⟩ := M.mem_blockState' (i := false) (q := (false, true)) (B := B)
  have hbig : insert (M.samePlace M.crossingB)
      ((M.blockState' false (false, true) B).erase (M.samePlace M.crossingA)) =
      M.blockState' false (true, false) B := by
    refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
    · simp [ho' x, M.samePlace_injective.eq_iff, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
    · simp [M.samePlace_injective.eq_iff, hab]
    · simp
    · simp [hc', M.samePlace_injective.eq_iff, hac.symm, hbc.symm]
  have hne : M.blockState' false (true, false) B ≠ M.blockState' false (false, true) B
      := fun e => by
    have h := (M.mem_blockState' (i := false) (q := (true, false)) (B := B)).2.1
    rw [e] at h
    simpa using h.1 (ha'.2 rfl)
  have hiso := iso₀_hom_eq_pointSurface k hD hD' hm.middleEquiv B _
    (M.follows_placeMap hD false (true, false)
        UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_bigon) fun _ => rfl
  have hε := circleEquiv_closedCircleOf hD hD' hm.middleEquiv B _
    (M.follows_placeMap hD false (true, false)
        UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_bigon) fun _ => rfl
  rw [← M.bigonPoint_eq] at hiso hε
  rw [IsTriangleMove.middleIso, LocalMatch.signedIso_hom, hm.symm.squareInclusion_comp_eq hD' h2',
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc (Mat_.diagonal _),
    Mat_.diagonal_comp_diagonal, Mat_.diagonal_comp_diagonal]
  refine Eq.trans ?_ (Mat_.add_apply (M := blockStates M.outerEmb k hD
    (triangleState M.cornerEmb M.triangleBase false (true, false))) (N := allStates k hD')
      _ _ B A).symm
  simp only [rightLink, M.image_blockState, Prod.swap_prod_mk, hbig,
    if_neg (fun h => Bool.noConfusion (hc.1 h) : M.crossingC ∉ M.blockState false (true, false) B)]
  by_cases h₁ : M.blockState' false (true, false) B = A
  · subst h₁
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion' k hD' _ B).1)
      ((M.diagonal_comp_blockInclusion' k hD' _ B).2 _ hne.symm)).symm
    rw [if_pos rfl, if_pos h2, pow_zero, one_smul, Category.comp_id, add_zero]
    exact hiso.symm
  rw [if_neg (Ne.symm h₁)]
  by_cases h₂ : M.blockState' false (false, true) B = A
  · subst h₂
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion' k hD' _ B).2 _ h₁)
      ((M.diagonal_comp_blockInclusion' k hD' _ B).1)).symm
    rw [if_pos rfl, if_pos h2, pow_zero, one_smul, zero_add]
    have hcut := hm.symm.isCuts.1
    have hcov := hm.symm.covBys_even h2'
    refine Eq.trans ?_ (Eq.trans (relabel_comp_saddle_comp_cup k hD hD'
      (joinState_covBy_of_local (hm.symm.not_mem _ _) hcov.2.1.1 B)
      (B := M.blockState false (true, false) B) (φ := M.bigonPoint) _ hε
      (hm.middleEquiv.localMatch.matching_eq hD hD' B)
      ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).circleEquiv hD' hD' B)
      ((hcut.localMatch (hm.symm.not_mem _ _) (hm.symm.not_mem _ _)).matching_eq hD' hD' B)
      (inl (M.slidCornerEmb 0, M.slidBase 0 + orientSlot M.clockwise 0))
      (fun z hz => hcut.circleEquiv_of_ne (hm.symm.not_mem _ _) (hm.symm.not_mem _ _) hD' B hz)
      ?_).symm ?_)
    · have hbt : markedCircle (M.slidPoint (inl (M.crossingB, M.t)))
          (M.blockState' false (false, true) B) =
          markedCircle (inl (M.slidCornerEmb 0, M.slidBase 0 + orientSlot M.clockwise 0))
            (M.blockState' false (false, true) B) := by
        rw [M.slidPoint_inl]
        refine markedCircle_eq_of_local hD' B (.symm _ _ ?_)
        have e := hm.slide.map_corner (1, 0)
        rw [M.cornerPlace_eq, show UnorientedVirtualTangleDiagram.Triangle.slide (1, 0) = (0, 1)
          from rfl] at e
        have e' : inl (M.slideEquiv (M.crossingB, M.t)) =
            cornerPlace (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
              M.clockwise M.slidCornerEmb M.slidBase (0, 1) := by
          rw [← M.localSlot_eq.2.2.2.2.2.1]
          exact e
        exact e' ▸ hm.symm.small_corner.1
      have hbig' : insert (M.samePlace M.crossingB)
          (((M.blockState false (true, false) B).image M.samePlace).erase
            (M.samePlace M.crossingA)) = M.blockState' false (true, false) B :=
        (congrArg (fun X => insert (M.samePlace M.crossingB) (X.erase (M.samePlace M.crossingA)))
          (M.image_blockState (i := false) (q := (true, false)) (B := B))).trans hbig
      exact pointSurface_congr k hD hD'
        (fun p z h => ⟨p, z, ⟨Eq.mp (congrArg (fun X => markedCircle _ X = markedCircle z X) hbig')
            h.1, fun e => h.2 (e.trans hbt.symm)⟩, rfl, rfl⟩)
        fun p z h => ⟨p, z, ⟨Eq.mp (congrArg (fun X => markedCircle _ X = markedCircle z X)
            hbig'.symm) h.1, fun e => h.2 (e.trans hbt)⟩, rfl, rfl⟩
    · rintro (x | j)
      · obtain ⟨x' | j, hx', hS, hU⟩ := hm.symm.exists_off_small (inl x)
        · exact ⟨inl x', markedCircle_ne_of_closed hD' (hm.symm.not_mem _ _) B hcut.closed hx',
            (markedCircle_eq_of_local hD' B hS).symm, (markedCircle_eq_of_local hD' B hU).symm⟩
        · exact j.elim0
      · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
    · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg₂ (· + ·) ((M.diagonal_comp_blockInclusion' k hD' _ B).2 _ h₁)
    ((M.diagonal_comp_blockInclusion' k hD' _ B).2 _ h₂)).symm
  rw [if_neg (Ne.symm h₂)]
  exact (add_zero _).symm

theorem numNegative_eq (M : ReidemeisterThreeData D D') : D'.numNegative = D.numNegative := by
  let e := (Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)
  show (Finset.univ.filter fun c => D'.isPositive c = false).card =
    (Finset.univ.filter fun c => D.isPositive c = false).card
  rw [← Finset.card_map e.toEmbedding (s := Finset.univ.filter fun c => D.isPositive c = false)]
  congr 1
  ext c
  obtain ⟨c, rfl⟩ := e.surjective c
  have h : D'.isPositive (e c) = D.isPositive c := M.isPositive_eq c
  simp [h]

/-- A block of `D` lies in the common retract only if it is the middle one or in the kept layer. -/
theorem exists_blockState_eq {X : Finset (Fin D.numCrossings)} (hX : M.InSummand X) :
    ∃ i q B, (i = true ∨ i = false ∧ q = (true, false)) ∧ M.blockState i q B = X := by
  obtain ⟨⟨i, q, B⟩, hB⟩ :=
    (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool)).surjective X
  refine ⟨i, q, B, ?_, hB⟩
  have h := (M.inSummand_blockState (i := i) (q := q) (B := B)).1
    (by rw [show M.blockState i q B = X from hB]; exact hX)
  cases i <;> simp_all

theorem stateDegree_eq_of_leftLink {X A : Finset (Fin D.numCrossings)} (hX : M.InSummand X)
    (hA : linkEntry k hD hD X A (M.leftLink X A) ≠ 0) :
    (ofLinkDiagram D).stateDegree A = (ofLinkDiagram D).stateDegree X := by
  show (A.card : ℤ) - _ = (X.card : ℤ) - _
  by_cases h : A = X
  · rw [h]
  rw [leftLink, if_neg h] at hA
  split_ifs at hA with hA'
  · obtain ⟨ha, hb⟩ := hX.resolve_left hA'.1
    rw [hA'.2, Finset.card_insert_of_notMem fun e => hb (Finset.mem_of_mem_erase e),
      Finset.card_erase_add_one ha]
  · exact absurd rfl hA

theorem stateDegree_eq_of_rightLink {X : Finset (Fin D.numCrossings)}
    {A : Finset (Fin D'.numCrossings)} (hX : M.InSummand X)
    (hA : linkEntry k hD hD' X A (M.rightLink X A) ≠ 0) :
    (ofLinkDiagram D').stateDegree A = (ofLinkDiagram D).stateDegree X := by
  show (A.card : ℤ) - (D'.numNegative : ℕ) = (X.card : ℤ) - (D.numNegative : ℕ)
  rw [M.numNegative_eq]
  have hs : (X.image M.samePlace).card = X.card :=
    Finset.card_image_of_injective _ M.samePlace_injective
  simp only [rightLink] at hA
  split_ifs at hA with hc h1 h2 h3
  · rw [h1, hs]
  · exact absurd rfl hA
  · obtain ⟨ha, hb⟩ := hX.resolve_left hc
    rw [h2, Finset.card_insert_of_notMem fun e => hb
        (M.samePlace_injective.mem_finset_image.1 (Finset.mem_of_mem_erase e)),
      Finset.card_erase_add_one (M.samePlace_injective.mem_finset_image.2 ha), hs]
  · rw [h3, hs]
  · exact absurd rfl hA

/-- The rows at the kept layer and at the middle state of maps that restrict there to the two
inclusions of the common retract are the two links. -/
theorem linkEntry_rows {Z : Mat_ (UndottedCob k 0)}
    {X : (layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase true)).pt ⟶ Z}
    {Y : blockStates M.outerEmb k hD
      (triangleState M.cornerEmb M.triangleBase false (true, false)) ⟶ Z}
    {g : Z ⟶ allStates k hD} {g' : Z ⟶ allStates k hD'}
    (hX : X ≫ g = (layeredSplitting (L := fun j => triangleState M.cornerEmb M.triangleBase j) k hD
      (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool))).ι true)
    (hX' : X ≫ g' = (M.isTriangleMove.layersIso hD hD' k).hom ≫
      (layeredSplitting (L := fun j => triangleState M.slidCornerEmb M.slidBase j) k hD'
        (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool))).ι true)
    (hY : Y ≫ g = M.isTriangleMove.squareInclusion hD k ≫
      (layeredSplitting (L := fun j => triangleState M.cornerEmb M.triangleBase j) k hD
        (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool))).ι false)
    (hY' : Y ≫ g' = (M.isTriangleMove.middleIso hD hD' k).hom ≫
      M.isTriangleMove.symm.squareInclusion hD' k ≫
        (layeredSplitting (L := fun j => triangleState M.slidCornerEmb M.slidBase j) k hD'
          (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool))).ι false) :
    (∀ q B, (∀ A, (((layerStates M.outerEmb k hD
          (triangleState M.cornerEmb M.triangleBase true)).ι q ≫ X) ≫ g) B A =
        linkEntry k hD hD (M.blockState true q B) A (M.leftLink (M.blockState true q B) A)) ∧
      ∀ A, (((layerStates M.outerEmb k hD
          (triangleState M.cornerEmb M.triangleBase true)).ι q ≫ X) ≫ g') B A =
        linkEntry k hD hD' (M.blockState true q B) A (M.rightLink (M.blockState true q B) A)) ∧
    ∀ B, (∀ A, (Y ≫ g) B A = linkEntry k hD hD
        (M.blockState false (true, false) B) A
            (M.leftLink (M.blockState false (true, false) B) A)) ∧
      ∀ A, (Y ≫ g') B A = linkEntry k hD hD' (M.blockState false (true, false) B) A
        (M.rightLink (M.blockState false (true, false) B) A) := by
  refine ⟨fun q B => ?_, fun B => ?_⟩
  · refine ⟨fun A => ?_, fun A => ?_⟩ <;> rw [Category.assoc]
    · rw [hX]
      exact (M.linkEntry_left_layer k hD q B A).symm
    · rw [hX']
      refine ((M.linkEntry_right_layer k hD hD' q B A).trans (congrFun (congrFun ?_ B) A)).symm
      have gen : ∀ {U V V' W W' : Mat_ (UndottedCob k 0)} (a : U ⟶ V) (c : V ⟶ W) (a' : U ⟶ V')
          (c' : V' ⟶ W) (d : W ⟶ W'), a ≫ c = a' ≫ c' → a' ≫ c' ≫ d = a ≫ c ≫ d :=
        fun a c a' c' d h => by rw [← Category.assoc a', ← h, Category.assoc]
      exact gen _ _ _ _ _ (Limits.Bicone.ι_comp_isoOfEquiv_hom _ _ _ _ q)
  · refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [hY]
      exact (M.linkEntry_left_middle k hD B A).symm
    · rw [hY']
      exact (M.linkEntry_right_middle k hD hD' B A).symm

open Classical in
/-- Both codes retract onto one matrix, with maps of degree zero between them, such that the rows
of the two inclusions at the states of the retract are the two links and span both inclusions. -/
theorem exists_retraction_pair :
    ∃ (Z : Mat_ (UndottedCob k 0)) (dZ : Z ⟶ Z)
      (R : DeformationRetraction (edgeMatrix k hD) dZ)
      (R' : DeformationRetraction (edgeMatrix k hD') dZ),
      (IsDegreeZero k hD hD' (R.f ≫ R'.g) ∧ IsHomogeneousMatrix 0 (R.f ≫ R'.g)) ∧
      (IsDegreeZero k hD' hD (R'.f ≫ R.g) ∧ IsHomogeneousMatrix 0 (R'.f ≫ R.g)) ∧
      (∀ S, M.InSummand S → ∃ u : ∀ z, (⟨stateSmoothing hD S⟩ : UndottedCob k 0) ⟶ Z.X z,
        (∀ A, linkEntry k hD hD S A (M.leftLink S A) = ∑ z, u z ≫ R.g z A) ∧
        ∀ A, linkEntry k hD hD' S A (M.rightLink S A) = ∑ z, u z ≫ R'.g z A) ∧
      ∀ z, ∃ c : ∀ S, Z.X z ⟶ (⟨stateSmoothing hD S⟩ : UndottedCob k 0),
        (∀ A, R.g z A = ∑ S with M.InSummand S, c S ≫ linkEntry k hD hD S A (M.leftLink S A)) ∧
        ∀ A, R'.g z A = ∑ S with M.InSummand S,
          c S ≫ linkEntry k hD hD' S A (M.rightLink S A) := by
  classical
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨hf, hg⟩, hf', hg'⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩,
      P, Q, hPQ⟩ :=
    exists_common_retraction_even (k := k) M.isTriangleMove hD hD' M.numNegative_eq
      M.triangleBase_two
  let Λ := layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase true)
  obtain ⟨layer, middle⟩ := M.linkEntry_rows k hD hD' hX hX' hY hY'
  refine ⟨Z, dZ, R, R', ⟨hR.1.comp hR'.2 (add_zero 0), hf.comp_eq hg'⟩,
    ⟨hR'.1.comp hR.2 (add_zero 0), hf'.comp_eq hg⟩, fun S hS => ?_, fun z => ?_⟩
  · obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := M.exists_blockState_eq hS
    · subst hi
      exact ⟨fun z => (Λ.ι q ≫ X) B z, fun A => ((layer q B).1 A).symm.trans
          (Mat_.comp_apply _ _ _ _),
        fun A => ((layer q B).2 A).symm.trans (Mat_.comp_apply _ _ _ _)⟩
    · subst hi hq
      exact ⟨fun z => Y B z, fun A => ((middle B).1 A).symm.trans (Mat_.comp_apply _ _ _ _),
        fun A => ((middle B).2 A).symm.trans (Mat_.comp_apply _ _ _ _)⟩
  · let s : (Bool × Bool) × Finset M.Outer ⊕ Finset M.Outer → Finset (Fin D.numCrossings) :=
      Sum.elim (fun x => M.blockState true x.1 x.2) (M.blockState false (true, false))
    have hs : ∀ t, M.InSummand (s t) := by
      rintro (x | B)
      · exact M.inSummand_blockState.2 (.inl rfl)
      · exact M.inSummand_blockState.2 (.inr rfl)
    let a : ∀ t, Z.X z ⟶ (⟨stateSmoothing hD (s t)⟩ : UndottedCob k 0) := fun t => match t with
      | inl x => (P ≫ Λ.π x.1) z x.2
      | inr B => Q z B
    obtain ⟨c, hc⟩ := exists_sum_eq (X := fun S => (⟨stateSmoothing hD S⟩ : UndottedCob k 0))
      (fun S => M.InSummand S) s hs a
    have span : ∀ {W : Mat_ (UndottedCob k 0)} (G : Z ⟶ W) (A : W.ι),
        G z A = ∑ x : (Bool × Bool) × Finset M.Outer,
            (P ≫ Λ.π x.1) z x.2 ≫ ((Λ.ι x.1 ≫ X) ≫ G) x.2 A +
          ∑ B, Q z B ≫ (Y ≫ G) B A := by
      intro W G A
      have h : G = ∑ q, (P ≫ Λ.π q) ≫ ((Λ.ι q ≫ X) ≫ G) + Q ≫ Y ≫ G := by
        refine ((Category.id_comp G).symm.trans (congrArg (· ≫ G) hPQ.symm)).trans
          ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ (Category.assoc _ _ _)))
        conv_lhs => rw [← Category.comp_id P, ← Mat_.sigmaBicone_total]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        rfl
      refine (congrFun (congrFun h z) A).trans ((Mat_.add_apply _ _ _ _).trans
        (congrArg₂ (· + ·) ?_ (Mat_.comp_apply _ _ _ _)))
      exact ((Mat_.sum_apply (M := Z) (N := W) _ _ z A).trans (Finset.sum_congr rfl fun q _ =>
        Mat_.comp_apply _ _ z A)).trans
        (Fintype.sum_prod_type fun x : (Bool × Bool) × Finset M.Outer =>
          (P ≫ Λ.π x.1) z x.2 ≫ ((Λ.ι x.1 ≫ X) ≫ G) x.2 A).symm
    refine ⟨c, fun A => ?_, fun A => ?_⟩
    · refine ((span R.g A).trans ?_).trans
        (hc fun S => linkEntry k hD hD S A (M.leftLink S A)).symm
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun x _ => congrArg (_ ≫ ·) ((layer x.1 x.2).1 A))
        (Finset.sum_congr rfl fun B _ => congrArg (_ ≫ ·) ((middle B).1 A))
    · refine ((span R'.g A).trans ?_).trans
        (hc fun S => linkEntry k hD hD' S A (M.rightLink S A)).symm
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun x _ => congrArg (_ ≫ ·) ((layer x.1 x.2).2 A))
        (Finset.sum_congr rfl fun B _ => congrArg (_ ≫ ·) ((middle B).2 A))

/-- A chain map of degree zero that carries the one inclusion to the other, and one that carries
it back. -/
theorem exists_isFormalMoveMap :
    (∃ φ, (ReidemeisterMove.three M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ) ∧
      ∃ φ, (ReidemeisterMove.three M).IsFormalInverseMoveMap k hD hD' φ ∧
        IsHomogeneousMap 0 φ := by
  classical
  obtain ⟨Z, dZ, R, R', ⟨hF, hFh⟩, ⟨hG, hGh⟩, row, -⟩ := M.exists_retraction_pair k hD hD'
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hF
    (by rw [← Category.assoc, R.comm_f, Category.assoc, R'.comm_g, Category.assoc])
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hG
    (by rw [← Category.assoc, R'.comm_f, Category.assoc, R.comm_g, Category.assoc])
  refine ⟨⟨φ, fun r S S' hS => ?_, fun r S S' => ?_⟩, ψ, fun r S S₁ hS => ?_, fun r S S' => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := row _ hS
    exact sum_layer_comp_of_rows u hl hr
      (by rw [← Category.assoc, R.g_f, Category.id_comp])
      (fun A hA => (M.stateDegree_eq_of_leftLink k hD hS hA).trans S.2) (layerState S')
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr (hFh _ _)
  · simp only [hψ]
    obtain ⟨u, hl, hr⟩ := row _ hS
    exact sum_layer_comp_of_rows u hr hl
      (by rw [← Category.assoc, R'.g_f, Category.id_comp])
      (fun A hA => (M.stateDegree_eq_of_rightLink k hD hD' hS hA).trans S.2) (layerState S₁)
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hψ r S S')).mpr (hGh _ _)

end Canon.LinkHomology.ReidemeisterThreeData
