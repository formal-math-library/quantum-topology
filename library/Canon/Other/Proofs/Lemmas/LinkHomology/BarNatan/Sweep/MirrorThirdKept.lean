import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdRows
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveInverse

/-!
# The part of a third move in the second configuration that keeps the kept corner

In the second configuration too Bar-Natan's map of a third move and its inverse can be chosen to
keep the smoothings away from the triangle and never to turn the `1`-smoothing of `c` into the
`0`-smoothing. Where they keep the smoothing of `c` they go forth along the projection onto a
single state of the common retract and on along the inclusion on the other side.

## Main definitions

* `ReidemeisterThreeData.mirrorKeptEntry`, `ReidemeisterThreeData.mirrorInverseKeptEntry`.

## Main results

* `ReidemeisterThreeData.exists_mirror_kept_map`,
  `ReidemeisterThreeData.exists_mirror_inverse_kept_map`: the maps with these entries.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {κ : Type} [Fintype κ] [DecidableEq κ] {k : Type*} [CommRing k]
  {hD : D.IsPlanar} {L : Bool → κ → Finset (Fin D.numCrossings)}
  (h : Function.Bijective fun x : (_ : Bool) × (_ : κ) × Finset O =>
    D.joinState o (L x.1 x.2.1) x.2.2) {j : Bool} {q : κ} (B : Finset O)

/-- An entry into a block without sign is the entry into its state. -/
theorem comp_layer_π_apply {N : Mat_ (UndottedCob k b)} (G : N ⟶ allStates k hD) (A : N.ι)
    (hB : blockSign o (L j q) B = 0) :
    (G ≫ (layeredSplitting k hD h).π j ≫ (layerStates o k hD (L j)).π q) A B =
      G A (D.joinState o (L j q) B) := by
  rw [show (layerStates o k hD (L j)).π q = (layerStates o k hD (L j)).π q ≫
    Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD (D.joinState o (L j q) B)⟩ : UndottedCob k b))
    from ((congrArg (_ ≫ ·) (Mat_.diagonal_id _)).trans (Category.comp_id _)).symm]
  refine (Mat_.comp_apply_of_unique_right G _ (D.joinState o (L j q) B) fun S hS =>
    layer_π_comp_diagonal_of_ne (hD := hD) h _ B (Ne.symm hS)).trans ?_
  exact (congrArg (G A _ ≫ ·) (layer_π_comp_diagonal (hD := hD) h _ B hB)).trans
    (Category.comp_id _)

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram exists_common_retraction_odd exists_filtered_inclusion)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror)
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The state of the common retract with the smoothing of a state at `c` and away from the
switched triangle. -/
def mirrorMiddle (B : Finset (Fin D.numCrossings)) : Finset (Fin D.numCrossings) :=
  ((M.middle (Bᶜ : Finset (Fin D.numCrossings)))ᶜ : Finset (Fin D.mirror.numCrossings))

/-- The same for a state of the slid diagram. -/
def mirrorSlidMiddle (C : Finset (Fin D'.numCrossings)) : Finset (Fin D.numCrossings) :=
  ((M.inverseMiddle (Cᶜ : Finset (Fin D'.numCrossings)))ᶜ : Finset (Fin D.mirror.numCrossings))

/-- The entry of a third move in the second configuration between states with one smoothing at
`c`. -/
def mirrorKeptEntry (B : Finset (Fin D.numCrossings)) (C : Finset (Fin D'.numCrossings)) :
    StateHom k hD hD' B C :=
  (if M.crossingC ∈ M.inverseMiddle (Cᶜ : Finset (Fin D'.numCrossings)) then (1 : k) else -1) •
    (mirrorEntry k hD hD B (M.mirrorSlidMiddle C)
        (M.leftLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
          (Bᶜ : Finset (Fin D.numCrossings))) ≫
      linkEntry k hD hD' (M.mirrorSlidMiddle C) C
        (mirrorLinks (M.rightLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
          (Cᶜ : Finset (Fin D'.numCrossings)))))

/-- The entry of the inverse between states with one smoothing at `c`. -/
def mirrorInverseKeptEntry (C : Finset (Fin D'.numCrossings)) (B : Finset (Fin D.numCrossings)) :
    StateHom k hD' hD C B :=
  mirrorEntry k hD' hD C (M.mirrorMiddle B)
      (M.rightLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings))) ≫
    linkEntry k hD hD (M.mirrorMiddle B) B
      (mirrorLinks (M.leftLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings))))

variable {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

theorem mirrorMiddle_mirrorBlock : M.mirrorMiddle (M.mirrorBlock i q B) =
    if i then M.mirrorBlock true q B else M.mirrorBlock false (true, false) B := by
  refine compl_injective (Eq.trans (compl_compl _) ?_)
  refine (congrArg M.middle (M.compl_mirrorBlock (i := i) (q := q) (B := B))).trans
    (M.middle_blockState.trans ?_)
  cases i
  · exact (M.compl_mirrorBlock (i := false) (q := (true, false)) (B := B)).symm
  · exact (M.compl_mirrorBlock (i := true) (q := q) (B := B)).symm

theorem mirrorSlidMiddle_mirrorBlock' : M.mirrorSlidMiddle (M.mirrorBlock' i q B) =
    if i then M.mirrorBlock true q.swap B else M.mirrorBlock false (true, false) B := by
  refine compl_injective (Eq.trans (compl_compl _) ?_)
  refine (congrArg M.inverseMiddle (M.compl_mirrorBlock' (i := i) (q := q) (B := B))).trans
    (M.inverseMiddle_blockState'.trans ?_)
  cases i
  · exact (M.compl_mirrorBlock (i := false) (q := (true, false)) (B := B)).symm
  · exact (M.compl_mirrorBlock (i := true) (q := q.swap) (B := B)).symm

theorem crossingC_mem_inverseMiddle_mirrorBlock' :
    M.crossingC ∈ M.inverseMiddle ((M.mirrorBlock' i q B)ᶜ : Finset (Fin D'.numCrossings)) ↔
      i = true := by
  refine (Iff.of_eq (congrArg (M.crossingC ∈ ·)
    ((congrArg M.inverseMiddle (M.compl_mirrorBlock' (i := i) (q := q) (B := B))).trans
      M.inverseMiddle_blockState'))).trans ?_
  cases i <;> exact M.mem_blockState.2.2.2

/-- The smoothing at `c` in a block of the switched triangles. -/
theorem mem_compl_mirrorBlock_crossingC :
    (M.crossingC ∈ ((M.mirrorBlock i q B)ᶜ : Finset (Fin D.numCrossings)) ↔ i = true) ∧
      (M.samePlace M.crossingC ∈ ((M.mirrorBlock' i q B)ᶜ : Finset (Fin D'.numCrossings)) ↔
        i = true) :=
  ⟨(Iff.of_eq (congrArg (M.crossingC ∈ ·) M.compl_mirrorBlock)).trans M.mem_blockState.2.2.2,
    (Iff.of_eq (congrArg (M.samePlace M.crossingC ∈ ·) M.compl_mirrorBlock')).trans
      M.mem_blockState'.2.2.2⟩

theorem mirror_corners_lt :
    (∀ l ∈ triangleState M.mirrorCornerEmb M.mirrorBase false (false, false),
      M.mirrorCornerEmb 0 < l ∧ M.mirrorCornerEmb 1 < l) ∧
      ∀ l ∈ triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase false (false, false),
        M.mirrorSlidCornerEmb 0 < l ∧ M.mirrorSlidCornerEmb 1 < l := by
  have hs : ∀ j, M.mirrorSlidCornerEmb j = M.samePlace (M.corner j) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) ((M.corner_injective.swap_apply 0 1 _).trans
      (congrArg M.corner (Equiv.swap_apply_self 0 1 j)))
  constructor <;> intro l hl <;> obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hl
  · have h := M.isTriangleMove_mirror.mem_iff (i := false) (q := (false, false))
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · exact absurd (h.1.1 hl) (by simp)
    · exact absurd (h.2.1.1 hl) (by simp)
    · exact ⟨M.corner_lt_corner (j := 1) (k := 2) (by decide),
        M.corner_lt_corner (j := 0) (k := 2) (by decide)⟩
  · have h := M.isTriangleMove_mirror.symm.mem_iff (i := false) (q := (false, false))
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · exact absurd (h.1.1 hl) (by simp)
    · exact absurd (h.2.1.1 hl) (by simp)
    · rw [hs, hs, hs]
      exact ⟨M.corner_lt_corner (j := 0) (k := 2) (by decide),
        M.corner_lt_corner (j := 1) (k := 2) (by decide)⟩

/-- The identification of the middle states of the switched triangles is the renaming, negated. -/
theorem middleIso_mirror_hom :
    (M.isTriangleMove_mirror.middleIso hD hD' k).hom = Mat_.diagonal fun B =>
      (-1 : k) • (M.isTriangleMove_mirror.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).hom := by
  have hs : ∀ j, M.mirrorSlidCornerEmb j = M.samePlace (M.corner j) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) ((M.corner_injective.swap_apply 0 1 _).trans
      (congrArg M.corner (Equiv.swap_apply_self 0 1 j)))
  have hmid : (({M.mirrorCornerEmb 0} : Finset _).filter fun l => l < M.mirrorCornerEmb 2).card +
      (({M.mirrorSlidCornerEmb 2} : Finset _).filter fun l => l < M.mirrorSlidCornerEmb 0).card
        = 1 := by
    rw [Finset.filter_singleton, Finset.filter_singleton, if_pos, if_neg]
    · rfl
    · rw [hs, hs]
      exact (M.corner_lt_corner (j := 0) (k := 2) (by decide)).le.not_gt
    · exact M.corner_lt_corner (j := 1) (k := 2) (by decide)
  rw [IsTriangleMove.middleIso, LocalMatch.signedIso_hom]
  simp only [M.mirrorBase_two, one_ne_zero, if_false, hmid, pow_one]

/-- Links back from a state of the kept layer lead to one with its smoothing at `c` and away from
the triangle. -/
theorem of_leftLink_mirrorBlock {S : Finset (Fin D.numCrossings)}
    (hne : M.leftLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
      (Sᶜ : Finset (Fin D.numCrossings)) ≠ none) :
    S = M.mirrorBlock true q B := by
  by_contra h
  refine hne (M.leftLink_of_ne (fun e => h (compl_injective e)) fun e => ?_)
  exact e.1 (M.mem_compl_mirrorBlock_crossingC.1.2 rfl)

/-- States that agree away from the triangle do so with complementary smoothings. -/
theorem agreeOutside_compl {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)} :
    M.AgreeOutside (Sᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D'.numCrossings)) ↔
      M.AgreeOutside S C := by
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  exact (iff_congr Finset.mem_compl Finset.mem_compl).trans not_iff_not

/-- The columns of a map into the layer of the slid code, read along the renamings. -/
theorem comp_layersIso_hom_apply {Z : Mat_ (UndottedCob k 0)} {N : Mat_ (UndottedCob k 0)}
    (g : N ⟶ Z)
    (X : Z ⟶ (layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)).pt)
    (q : Bool × Bool) (A : N.ι) (B : Finset M.Outer) :
    (g ≫ (X ≫ (M.isTriangleMove_mirror.layersIso hD hD' k).hom) ≫
        (layerStates M.mirrorOuterEmb' k hD'
          (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π q.swap) A B =
      (g ≫ X ≫ (layerStates M.mirrorOuterEmb k hD
          (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) A B ≫
        ((M.isTriangleMove_mirror.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).hom := by
  have hinv : invertedPairs (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      (finCongr M.numCrossings_eq) (triangleState M.mirrorCornerEmb M.mirrorBase true q) = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2)
  have hlayer : (M.isTriangleMove_mirror.layerIso hD hD' k q).hom = Mat_.diagonal fun B =>
      ((M.isTriangleMove_mirror.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).hom := by
    rw [IsTriangleMove.layerIso, LocalMatch.signedIso_hom]
    simp only [hinv, pow_zero, one_smul]
  have e : (M.isTriangleMove_mirror.layersIso hD hD' k).hom ≫
      (layerStates M.mirrorOuterEmb' k hD'
        (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π q.swap =
      (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q ≫
          (M.isTriangleMove_mirror.layerIso hD hD' k q).hom :=
    Limits.Bicone.isoOfEquiv_hom_comp_π _ _ _ _ q
  have gen : ∀ {U V W W' Q Q' : Mat_ (UndottedCob k 0)} (g : U ⟶ V) (x : V ⟶ W) (θ : W ⟶ W')
      (π' : W' ⟶ Q') (π : W ⟶ Q) (ν : Q ⟶ Q'), θ ≫ π' = π ≫ ν →
      g ≫ (x ≫ θ) ≫ π' = (g ≫ x ≫ π) ≫ ν := fun g x θ π' π ν h => by
    simp only [Category.assoc, h]
  refine (congrFun (congrFun ((gen _ _ _ _ _ _ e).trans (congrArg (_ ≫ ·) hlayer)) A) B).trans ?_
  exact Mat_.comp_diagonal _ _ A B

/-- Out of the middle state into the slid square the maps are the links of the mirror images,
negated. -/
theorem comp_middleIso_comp_squareInclusion_apply {N : Mat_ (UndottedCob k 0)}
    (G : N ⟶ blockStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false)))
    (q : Bool × Bool) (A : N.ι) (B : Finset M.Outer) :
    (G ≫ (M.isTriangleMove_mirror.middleIso hD hD' k).hom ≫
        M.isTriangleMove_mirror.symm.squareInclusion hD' k ≫
          (layerStates M.mirrorOuterEmb' k hD'
            (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase false)).π q) A B =
      (-1 : k) • (G A B ≫ linkEntry k hD hD' (M.mirrorBlock false (true, false) B)
        (M.mirrorBlock' false q B)
        (mirrorLinks (M.rightLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock' false q B)ᶜ : Finset (Fin D'.numCrossings))))) := by
  obtain ⟨hid, hbirth, hzero⟩ :=
    M.isTriangleMove_mirror.symm.squareInclusion_comp_π (k := k) hD' M.mirror_corners_lt.2
  have hμ := M.middleIso_mirror_hom k hD hD'
  obtain ⟨_ | _, _ | _⟩ := q
  · refine (congrFun (congrFun ((congrArg (fun x => G ≫ _ ≫ x) (hzero _ rfl)).trans
      ((congrArg (G ≫ ·) Limits.comp_zero).trans Limits.comp_zero)) A) B).trans ?_
    refine (smul_eq_zero_of_right _ ?_).symm
    exact (congrArg (_ ≫ ·) (M.linkEntry_mirrorLinks_rightLink_corner k hD hD'
      (q := (false, false)) rfl)).trans Limits.comp_zero
  · refine (congrFun (congrFun ((congrArg (fun x => G ≫ _ ≫ x) hbirth).trans (congrArg (G ≫ ·)
      ((congrArg (· ≫ _) hμ).trans (Mat_.diagonal_comp_diagonal _ _)))) A) B).trans
      ((Mat_.comp_diagonal _ _ A B).trans ?_)
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (fun x => (-1 : k) • (_ ≫ x))
      (M.linkEntry_mirrorLinks_rightLink_small k hD hD' B).symm
  · refine (congrFun (congrFun ((congrArg (fun x => G ≫ _ ≫ x) hid).trans
      (congrArg (G ≫ ·) ((Category.comp_id _).trans hμ))) A) B).trans
      ((Mat_.comp_diagonal _ _ A B).trans ?_)
    rw [Linear.comp_smul]
    exact congrArg (fun x => (-1 : k) • (_ ≫ x))
      (M.linkEntry_mirrorLinks_rightLink_middle k hD hD' B).symm
  · refine (congrFun (congrFun ((congrArg (fun x => G ≫ _ ≫ x) (hzero _ rfl)).trans
      ((congrArg (G ≫ ·) Limits.comp_zero).trans Limits.comp_zero)) A) B).trans ?_
    refine (smul_eq_zero_of_right _ ?_).symm
    exact (congrArg (_ ≫ ·) (M.linkEntry_mirrorLinks_rightLink_corner k hD hD'
      (q := (true, true)) rfl)).trans Limits.comp_zero

/-- Out of the middle state into the square the maps are the links of the mirror images. -/
theorem comp_squareInclusion_apply {N : Mat_ (UndottedCob k 0)}
    (G : N ⟶ blockStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false)))
    (q : Bool × Bool) (A : N.ι) (B : Finset M.Outer) :
    (G ≫ M.isTriangleMove_mirror.squareInclusion hD k ≫
      (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase false)).π q) A B =
      G A B ≫ linkEntry k hD hD (M.mirrorBlock false (true, false) B) (M.mirrorBlock false q B)
        (mirrorLinks (M.leftLink
          ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
          ((M.mirrorBlock false q B)ᶜ : Finset (Fin D.numCrossings)))) := by
  obtain ⟨hid, hbirth, hzero⟩ :=
    M.isTriangleMove_mirror.squareInclusion_comp_π (k := k) hD M.mirror_corners_lt.1
  obtain ⟨_ | _, _ | _⟩ := q
  · refine (congrFun (congrFun ((congrArg (G ≫ ·) (hzero _ rfl)).trans Limits.comp_zero) A) B).trans
      (Eq.symm ?_)
    exact (congrArg (_ ≫ ·) (M.linkEntry_mirrorLinks_leftLink_corner k hD
      (q := (false, false)) rfl)).trans Limits.comp_zero
  · refine (congrFun (congrFun (congrArg (G ≫ ·) hbirth) A) B).trans
      ((Mat_.comp_diagonal _ _ A B).trans ?_)
    exact congrArg (_ ≫ ·) (M.linkEntry_mirrorLinks_leftLink_small k hD B).symm
  · refine (congrFun (congrFun ((congrArg (G ≫ ·) hid).trans (Category.comp_id G)) A) B).trans ?_
    refine Eq.symm ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact M.linkEntry_mirrorLinks_leftLink_self k hD _
  · refine (congrFun (congrFun ((congrArg (G ≫ ·) (hzero _ rfl)).trans Limits.comp_zero) A) B).trans
      (Eq.symm ?_)
    exact (congrArg (_ ≫ ·) (M.linkEntry_mirrorLinks_leftLink_corner k hD
      (q := (true, true)) rfl)).trans Limits.comp_zero

variable {Z : Mat_ (UndottedCob k 0)}
  {X : Z ⟶ (layerStates M.mirrorOuterEmb k hD
    (triangleState M.mirrorCornerEmb M.mirrorBase true)).pt}
  {Y : Z ⟶ blockStates M.mirrorOuterEmb k hD
    (triangleState M.mirrorCornerEmb M.mirrorBase false (true, false))}

/-- A map given by the columns at the kept layer and, above it, by the column of the middle state
followed by the inclusion of the slid square has the kept entries wherever it does not raise
`c`. -/
theorem apply_eq_mirrorKeptEntry {F : allStates k hD ⟶ allStates k hD'}
    {f : allStates k hD ⟶ Z}
    (hl : ∀ q B S, (f ≫ X ≫ (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) S B =
      mirrorEntry k hD hD S (M.mirrorBlock true q B)
        (M.leftLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          (Sᶜ : Finset (Fin D.numCrossings))))
    (hm : ∀ B S, (f ≫ Y) S B = mirrorEntry k hD hD S (M.mirrorBlock false (true, false) B)
      (M.leftLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
        (Sᶜ : Finset (Fin D.numCrossings))))
    (h₁ : ∀ q S B, F S (M.mirrorBlock' true q B) =
      (f ≫ (X ≫ (M.isTriangleMove_mirror.layersIso hD hD' k).hom) ≫
        (layerStates M.mirrorOuterEmb' k hD'
          (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π q) S B)
    (h₀ : ∀ q S B, (∀ a, (f ≫ (X ≫ (M.isTriangleMove_mirror.layersIso hD hD' k).hom) ≫
        (layerStates M.mirrorOuterEmb' k hD'
          (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π a) S B = 0) →
      F S (M.mirrorBlock' false q B) =
        ((f ≫ Y) ≫ (M.isTriangleMove_mirror.middleIso hD hD' k).hom ≫
          M.isTriangleMove_mirror.symm.squareInclusion hD' k ≫
            (layerStates M.mirrorOuterEmb' k hD'
              (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase false)).π q) S B)
    {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hSC : M.crossingC ∉ (Sᶜ : Finset (Fin D.numCrossings)) ∨
      M.samePlace M.crossingC ∈ (Cᶜ : Finset (Fin D'.numCrossings)) ∨ ¬M.AgreeOutside S C) :
    F S C = M.mirrorKeptEntry k hD hD' S C := by
  obtain ⟨⟨i, q, B⟩, e⟩ :=
    (M.isTriangleMove_mirror.symm.bijective_triangleState (Equiv.refl Bool)).surjective C
  obtain rfl : M.mirrorBlock' i q B = C := e
  rw [mirrorKeptEntry, M.mirrorSlidMiddle_mirrorBlock', if_congr
    M.crossingC_mem_inverseMiddle_mirrorBlock' rfl rfl]
  cases i
  swap
  · rw [if_pos rfl, if_pos rfl, one_smul]
    obtain ⟨q, rfl⟩ : ∃ q', Prod.swap q' = q := ⟨q.swap, q.swap_swap⟩
    rw [Prod.swap_swap]
    refine (h₁ _ S B).trans ((M.comp_layersIso_hom_apply k hD hD' f X q S B).trans ?_)
    rw [hl q B S, M.linkEntry_mirrorLinks_rightLink_layer k hD hD']
  rw [if_neg (by simp : ¬(false = true)), if_neg (by simp : ¬(false = true))]
  refine (h₀ q S B fun a => ?_).trans ?_
  · obtain ⟨a, rfl⟩ : ∃ a', Prod.swap a' = a := ⟨a.swap, a.swap_swap⟩
    refine (M.comp_layersIso_hom_apply k hD hD' f X a S B).trans ?_
    rw [hl a B S]
    by_cases hne : M.leftLink ((M.mirrorBlock true a B)ᶜ : Finset (Fin D.numCrossings))
        (Sᶜ : Finset (Fin D.numCrossings)) = none
    · rw [hne]
      exact (congrArg (· ≫ _) (smul_zero _)).trans Limits.zero_comp
    · have hS := M.of_leftLink_mirrorBlock hne
      subst hS
      rcases hSC with h | h | h
      · exact absurd (M.mem_compl_mirrorBlock_crossingC.1.2 rfl) h
      · simpa using M.mem_compl_mirrorBlock_crossingC.2.1 h
      · refine absurd (M.agreeOutside_compl.1 ?_) h
        rw [M.compl_mirrorBlock, M.compl_mirrorBlock']
        exact M.agreeOutside_blockState
  rw [M.comp_middleIso_comp_squareInclusion_apply k hD hD' (f ≫ Y) q S B, hm B S]

/-- A map given by the columns at the kept layer and, above it, by the column of the middle state
followed by the inclusion of the square has the inverse kept entries wherever it does not raise
`c`. -/
theorem apply_eq_mirrorInverseKeptEntry {G : allStates k hD' ⟶ allStates k hD}
    {f : allStates k hD' ⟶ Z}
    (hl : ∀ q B A, (f ≫ X ≫ (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) A B =
      mirrorEntry k hD' hD A (M.mirrorBlock true q B)
        (M.rightLink ((M.mirrorBlock true q B)ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))))
    (hm : ∀ B A, (f ≫ Y) A B = mirrorEntry k hD' hD A (M.mirrorBlock false (true, false) B)
      (M.rightLink ((M.mirrorBlock false (true, false) B)ᶜ : Finset (Fin D.numCrossings))
        (Aᶜ : Finset (Fin D'.numCrossings))))
    (h₁ : ∀ q C B, G C (M.mirrorBlock true q B) =
      (f ≫ X ≫ (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) C B)
    (h₀ : ∀ q C B, (∀ a, (f ≫ X ≫ (layerStates M.mirrorOuterEmb k hD
        (triangleState M.mirrorCornerEmb M.mirrorBase true)).π a) C B = 0) →
      G C (M.mirrorBlock false q B) =
        ((f ≫ Y) ≫ M.isTriangleMove_mirror.squareInclusion hD k ≫
          (layerStates M.mirrorOuterEmb k hD
            (triangleState M.mirrorCornerEmb M.mirrorBase false)).π q) C B)
    {C : Finset (Fin D'.numCrossings)} {S : Finset (Fin D.numCrossings)}
    (hCS : M.samePlace M.crossingC ∉ (Cᶜ : Finset (Fin D'.numCrossings)) ∨
      M.crossingC ∈ (Sᶜ : Finset (Fin D.numCrossings)) ∨ ¬M.AgreeOutside S C) :
    G C S = M.mirrorInverseKeptEntry k hD hD' C S := by
  obtain ⟨⟨i, q, B⟩, e⟩ :=
    (M.isTriangleMove_mirror.bijective_triangleState (Equiv.refl Bool)).surjective S
  obtain rfl : M.mirrorBlock i q B = S := e
  rw [mirrorInverseKeptEntry, M.mirrorMiddle_mirrorBlock]
  cases i
  swap
  · rw [if_pos rfl]
    refine (h₁ q C B).trans ((hl q B C).trans ?_)
    rw [M.linkEntry_mirrorLinks_leftLink_self k hD, Category.comp_id]
  rw [if_neg (by simp : ¬(false = true))]
  refine (h₀ q C B fun a => ?_).trans ?_
  · rw [hl a B C]
    by_cases hne : M.rightLink ((M.mirrorBlock true a B)ᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings)) = none
    · rw [hne]
      exact smul_zero _
    · have hX := M.mem_blockState (i := true) (q := (!a.2, !a.1)) (B := Bᶜ)
      have e := M.compl_mirrorBlock (i := true) (q := a) (B := B)
      have hm' : M.middle ((M.mirrorBlock true a B)ᶜ : Finset (Fin D.numCrossings)) =
          ((M.mirrorBlock true a B)ᶜ : Finset (Fin D.numCrossings)) :=
        if_pos (M.mem_compl_mirrorBlock_crossingC.1.2 rfl)
      obtain ⟨hag, hcc⟩ := M.agreeOutside_of_rightLink
        (B := ((M.mirrorBlock true a B)ᶜ : Finset (Fin D.numCrossings))) (by rw [hm']; exact hne)
      rcases hCS with h | h | h
      · exact absurd (hcc.2 (M.mem_compl_mirrorBlock_crossingC.1.2 rfl)) h
      · simpa using M.mem_compl_mirrorBlock_crossingC.1.1 h
      · refine absurd (M.agreeOutside_compl.1 fun c hc => ?_) h
        refine (hag c hc).trans ?_
        rw [M.compl_mirrorBlock, M.compl_mirrorBlock]
        exact (M.mem_blockState.1 ⟨c, hc⟩).trans (M.mem_blockState.1 ⟨c, hc⟩).symm
  rw [M.comp_squareInclusion_apply k hD (f ≫ Y) q C B, hm B C]

open Classical in
/-- Bar-Natan's map of a third move in the second configuration can be chosen to keep the
smoothings away from the triangle and the `1`-smoothing of `c`; where it keeps the smoothing of
`c` its entries are the kept ones. -/
theorem exists_mirror_kept_map :
    ∃ (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
      (F : allStates k hD ⟶ allStates k hD'),
    IsDegreeZero k hD hD' F ∧
      (∀ r S S', chainEntry k hD hD' φ r S S' = F (layerState S) (layerState S')) ∧
      (ReidemeisterMove.mirrorThree M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
      ∀ (S : Finset (Fin D.numCrossings)) (C : Finset (Fin D'.numCrossings)),
        (M.crossingC ∉ (Sᶜ : Finset (Fin D.numCrossings)) ∨
          M.samePlace M.crossingC ∈ (Cᶜ : Finset (Fin D'.numCrossings)) ∨ ¬M.AgreeOutside S C) →
        F S C = M.mirrorKeptEntry k hD hD' S C := by
  have hm := M.isTriangleMove_mirror
  have h2' := hm.third.trans M.mirrorBase_two
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨hf, -⟩, -, hg'⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩,
      P, Q, hPQ⟩ :=
    exists_common_retraction_odd (k := k) hm hD hD' M.numNegative_eq_mirror M.mirrorBase_two
  obtain ⟨layer, middle⟩ := M.mirrorEntry_columns k hD hD' hX hX' hY hY'
  let θ := hm.layersIso hD hD' k
  let μ := hm.middleIso hD hD' k
  have cancel : ∀ {U V W W' : Mat_ (UndottedCob k 0)} (f : U ⟶ V) (x : V ⟶ W) (e : W ≅ W')
      (π : U ⟶ W'), f ≫ x = π ≫ e.inv → f ≫ x ≫ e.hom = π := fun f x e π h => by
    rw [← Category.assoc, h, Category.assoc, e.inv_hom_id, Category.comp_id]
  have cut : ∀ {V W W' : Mat_ (UndottedCob k 0)} (x : V ⟶ W) (e : W ≅ W') (p : W ⟶ V),
      (x ≫ e.hom) ≫ e.inv ≫ p = x ≫ p := fun x e p => by
    rw [Category.assoc, e.hom_inv_id_assoc]
  obtain ⟨ι, hc, hιf, hιs, hιh, hι₁, hι₀⟩ := exists_filtered_inclusion hm.symm hD' h2' R'
    hR'.2 hg' (X := X ≫ θ.hom) (Y := Y ≫ μ.hom) (cancel _ _ θ _ hX')
    (cancel R'.f Y μ _ (hY'.trans (Category.assoc _ _ _).symm))
    (P := θ.inv ≫ P) (Q := μ.inv ≫ Q)
    ((congrArg₂ (· + ·) (cut X θ P) (cut Y μ Q)).trans hPQ)
  have hF : IsDegreeZero k hD hD' (R.f ≫ ι) := hR.1.comp hιs (add_zero 0)
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hF
    (by rw [← Category.assoc, R.comm_f, Category.assoc, hc, Category.assoc])
  refine ⟨φ, R.f ≫ ι, hF, hφ, fun r S J hJ => ?_,
    fun r S S' => (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr
      ((hf.comp_eq (c := 0) hιh : IsHomogeneousMatrix 0 _) _ _), fun S C hSC => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := M.exists_mirrorEntry_column k hD hD' hX hX' hY hY' _ hJ
    exact ((Finset.sum_congr rfl fun A' _ => congrArg (_ ≫ ·) (hr (layerState A'))).trans
      (sum_layer_comp_column_of hF (by rw [Category.assoc, hιf, Category.comp_id]) u S)).trans
        (hl (layerState S)).symm
  have hat := fun j q B S => (comp_layer_π_apply
    (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
    (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
    (hD := hD') (k := k) (hm.symm.bijective_triangleState (Equiv.swap false true))
    (j := j) (q := q) B (R.f ≫ ι) S M.blockSign_mirrorBlock.2).symm
  have gen : ∀ {U V W Q Q' : Mat_ (UndottedCob k 0)} (f : U ⟶ V) (i : V ⟶ W) (p : W ⟶ Q)
      (π : Q ⟶ Q') {x : V ⟶ Q}, i ≫ p = x → (f ≫ i) ≫ p ≫ π = f ≫ x ≫ π := fun f i p π x h => by
    simp only [← h, Category.assoc]
  have gen₀ : ∀ {U V W W' Q : Mat_ (UndottedCob k 0)} (f : U ⟶ V) (y : V ⟶ W) (m : W ⟶ W')
      (s : W' ⟶ Q), f ≫ (y ≫ m) ≫ s = (f ≫ y) ≫ m ≫ s := fun f y m s => by
    simp only [Category.assoc]
  refine M.apply_eq_mirrorKeptEntry k hD hD' (f := R.f) (X := X) (Y := Y)
    (fun q B S => (layer q B).1 S) (fun B S => (middle B).1 S) ?_ ?_ hSC
  · intro q S B
    refine (hat false q B S).trans ?_
    exact congrFun (congrFun (gen R.f ι _ ((layerStates M.mirrorOuterEmb' k hD'
      (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase true)).π q) hι₁) S) B
  · intro q S B h
    let π₀ := (layerStates M.mirrorOuterEmb' k hD'
      (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase false)).π q
    refine Eq.trans ?_ ((hι₀ _ R.f q S B h).trans
      (congrFun (congrFun (gen₀ R.f Y μ.hom (hm.symm.squareInclusion hD' k ≫ π₀)) S) B))
    refine Eq.trans ?_ (congrFun (congrFun (Category.assoc R.f ι ((layeredSplitting
      (L := fun j => triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase (Equiv.swap false true j))
      k hD' (hm.symm.bijective_triangleState (Equiv.swap false true))).π true ≫ π₀)) S) B)
    exact hat true q B S

open Classical in
/-- The inverse likewise. -/
theorem exists_mirror_inverse_kept_map :
    ∃ (φ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD)
      (G : allStates k hD' ⟶ allStates k hD),
    IsDegreeZero k hD' hD G ∧
      (∀ r S S', chainEntry k hD' hD φ r S S' = G (layerState S) (layerState S')) ∧
      (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
      ∀ (C : Finset (Fin D'.numCrossings)) (S : Finset (Fin D.numCrossings)),
        (M.samePlace M.crossingC ∉ (Cᶜ : Finset (Fin D'.numCrossings)) ∨
          M.crossingC ∈ (Sᶜ : Finset (Fin D.numCrossings)) ∨ ¬M.AgreeOutside S C) →
        G C S = M.mirrorInverseKeptEntry k hD hD' C S := by
  have hm := M.isTriangleMove_mirror
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨-, hg⟩, hf', -⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩,
      P, Q, hPQ⟩ :=
    exists_common_retraction_odd (k := k) hm hD hD' M.numNegative_eq_mirror M.mirrorBase_two
  obtain ⟨layer, middle⟩ := M.mirrorEntry_columns k hD hD' hX hX' hY hY'
  obtain ⟨ι, hc, hιf, hιs, hιh, hι₁, hι₀⟩ := exists_filtered_inclusion hm hD M.mirrorBase_two R
    hR.2 hg hX hY hPQ
  have hG : IsDegreeZero k hD' hD (R'.f ≫ ι) := hR'.1.comp hιs (add_zero 0)
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hG
    (by rw [← Category.assoc, R'.comm_f, Category.assoc, hc, Category.assoc])
  refine ⟨φ, R'.f ≫ ι, hG, hφ, fun r S J hJ => ?_,
    fun r S S' => (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr
      ((hf'.comp_eq (c := 0) hιh : IsHomogeneousMatrix 0 _) _ _), fun C S hCS => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := M.exists_mirrorEntry_column k hD hD' hX hX' hY hY' _ hJ
    exact ((Finset.sum_congr rfl fun A' _ => congrArg (_ ≫ ·) (hl (layerState A'))).trans
      (sum_layer_comp_column_of hG (by rw [Category.assoc, hιf, Category.comp_id]) u S)).trans
        (hr (layerState S)).symm
  have hat := fun j q B A => (comp_layer_π_apply
    (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
    (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j))
    (hD := hD) (k := k) (hm.bijective_triangleState (Equiv.swap false true))
    (j := j) (q := q) B (R'.f ≫ ι) A M.blockSign_mirrorBlock.1).symm
  have gen : ∀ {U V W Q Q' : Mat_ (UndottedCob k 0)} (f : U ⟶ V) (i : V ⟶ W) (p : W ⟶ Q)
      (π : Q ⟶ Q') {x : V ⟶ Q}, i ≫ p = x → (f ≫ i) ≫ p ≫ π = f ≫ x ≫ π := fun f i p π x h => by
    simp only [← h, Category.assoc]
  refine M.apply_eq_mirrorInverseKeptEntry k hD hD' (f := R'.f) (X := X) (Y := Y)
    (fun q B A => (layer q B).2 A) (fun B A => (middle B).2 A) ?_ ?_ hCS
  · intro q A B
    refine (hat false q B A).trans ?_
    exact congrFun (congrFun (gen R'.f ι _ ((layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase true)).π q) hι₁) A) B
  · intro q A B h
    let π₀ := (layerStates M.mirrorOuterEmb k hD
      (triangleState M.mirrorCornerEmb M.mirrorBase false)).π q
    refine Eq.trans ?_ ((hι₀ _ R'.f q A B h).trans
      (congrFun (congrFun (Category.assoc R'.f Y (hm.squareInclusion hD k ≫ π₀)).symm A) B))
    refine Eq.trans ?_ (congrFun (congrFun (Category.assoc R'.f ι ((layeredSplitting
      (L := fun j => triangleState M.mirrorCornerEmb M.mirrorBase (Equiv.swap false true j))
      k hD (hm.bijective_triangleState (Equiv.swap false true))).π true ≫ π₀)) A) B)
    exact hat true q B A

end Canon.LinkHomology.ReidemeisterThreeData
