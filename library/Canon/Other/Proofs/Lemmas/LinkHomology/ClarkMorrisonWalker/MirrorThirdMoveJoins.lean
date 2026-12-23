import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# The formal links of a third move in the second configuration

If the mirror images of two diagrams differ by a third move, the links of the projections onto
the common retract, read from the retract, are those of the move of the mirror images at the
complementary states. So they too join the circles that outer points join going across.

## Main results

* `LinkHomology.ReidemeisterThreeData.exists_leftLink_circleJoins_mirror`;
* `LinkHomology.ReidemeisterThreeData.exists_rightLink_circleJoins_mirror_of_isStraight`,
  `exists_rightLink_circleJoins_mirror_of_inIsotopyLayer`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum

variable {D D' : LinkDiagram}

/-- A link of the mirror images, between the diagrams. -/
def mirrorLink
    (R : MarkedPoint D.mirror.toUnorientedDiagram →
      MarkedPoint D'.mirror.toUnorientedDiagram → Prop)
    (P : MarkedPoint D.toUnorientedDiagram) (Q : MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∃ p q, R p q ∧ mirrorPoint D p = P ∧ mirrorPoint D' q = Q

theorem circleJoins_mirrorLink_congr {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    {R S : MarkedPoint D.mirror.toUnorientedDiagram →
      MarkedPoint D'.mirror.toUnorientedDiagram → Prop}
    (h : circleJoins (D := D.mirror) (D' := D'.mirror) (Bᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) R =
      circleJoins (D := D.mirror) (D' := D'.mirror) (Bᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) S) :
    circleJoins B B' (mirrorLink R) = circleJoins B B' (mirrorLink S) := by
  suffices ∀ R S, circleJoins (D := D.mirror) (D' := D'.mirror) (Bᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) R ≤
      circleJoins (D := D.mirror) (D' := D'.mirror) (Bᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) S →
      circleJoins B B' (mirrorLink R) ≤ circleJoins B B' (mirrorLink S) from
    le_antisymm (this R S h.le) (this S R h.ge)
  intro R S h
  refine circleJoins_le (fun _ _ => circleJoins_of_sameCircle) ?_
  rintro P Q ⟨p, q, hpq, rfl, rfl⟩
  refine (show circleJoins (D := D.mirror) (D' := D'.mirror) (Bᶜ : Finset (Fin D.numCrossings))
      (B'ᶜ : Finset (Fin D'.numCrossings)) S ≤
    Setoid.comap (Sum.map (mirrorPoint D) (mirrorPoint D')) (circleJoins B B' (mirrorLink S)) from
    circleJoins_le ?_ fun p q hpq => circleJoins_of_link ⟨p, q, hpq, rfl, rfl⟩)
    (h (circleJoins_of_link hpq))
  rintro (p | p) (p' | p') hp
  · exact circleJoins_of_sameCircle
      ((ReidemeisterOneData.markedCircle_mirrorPoint_iff D B p p').2 hp)
  · exact hp.elim
  · exact hp.elim
  · exact circleJoins_of_sameCircle
      ((ReidemeisterOneData.markedCircle_mirrorPoint_iff D' B' p p').2 hp)

end Canon.ClarkMorrisonWalker

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle ClarkMorrisonWalker
open Sum

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
  {J : Finset (Fin D.numCrossings)}

/-- The links that outer points make across the slide of the switched diagrams. -/
abbrev mirrorSlideLink :
    MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop :=
  outerLink M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase M.mirrorSlideEquiv
    (finCongr M.numFreeCircles_eq)

/-- The links that outer points of the switched triangle make to themselves. -/
abbrev mirrorKeepLink :
    MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop :=
  outerLink M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase (Equiv.refl _) (Equiv.refl _)

theorem isJoinedPoint_mirrorPoint_iff (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    IsJoinedPoint false M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase (mirrorPoint D p) ↔
      IsJoinedPoint false M.threeFrame M.corners₃ M.triangleBase p := by
  rw [← M.isOuterPoint_mirror_oldSides_iff, ← M.isOuterPoint_oldSides_iff]
  rcases p with z | k
  · exact not_congr (isSideSlot_map_iff (D := D.mirror) (D' := D)
      (D.rotateSlots (mirrorShift D))
      (fun x => inl_injective (edge_mirrorPlace D (inl x))) (ReidemeisterMove.three M).oldSides z)
  · exact Iff.rfl

theorem mirrorLink_slideLink : mirrorLink M.slideLink = M.mirrorSlideLink := by
  funext P Q
  refine propext ⟨?_, fun ⟨hP, hQ⟩ => ?_⟩
  · rintro ⟨p, q, ⟨hp, rfl⟩, rfl, rfl⟩
    refine ⟨(M.isJoinedPoint_mirrorPoint_iff p).2 hp, ?_⟩
    rcases p with x | k
    · exact congrArg (fun z => mirrorPoint D' (inl (M.slideEquiv z)))
        ((D.rotateSlots (mirrorShift D)).symm_apply_apply x).symm
    · rfl
  · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D P
    refine ⟨p, _, ⟨(M.isJoinedPoint_mirrorPoint_iff p).1 hP, rfl⟩, rfl, ?_⟩
    rw [hQ]
    rcases p with x | k
    · exact congrArg (fun z => mirrorPoint D' (inl (M.slideEquiv z)))
        ((D.rotateSlots (mirrorShift D)).symm_apply_apply x).symm
    · rfl

theorem mirrorLink_keepLink : mirrorLink M.keepLink = M.mirrorKeepLink := by
  funext P Q
  refine propext ⟨?_, fun ⟨hP, hQ⟩ => ?_⟩
  · rintro ⟨p, q, ⟨hp, rfl⟩, rfl, rfl⟩
    exact ⟨(M.isJoinedPoint_mirrorPoint_iff p).2 hp, by rcases p with x | k <;> rfl⟩
  · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D P
    refine ⟨p, _, ⟨(M.isJoinedPoint_mirrorPoint_iff p).1 hP, rfl⟩, rfl, ?_⟩
    rw [hQ]
    rcases p with x | k <;> rfl

theorem isStraight_compl (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J) :
    (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight (Jᶜ : Finset (Fin D.numCrossings)) :=
  (three_isStraight_iff M).2 ((mirrorThree_isStraight_iff M).1 h)

theorem toggle_compl (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J) :
    (((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)) =
      (ClarkMorrisonWalker.Triangle.ofThree M).toggle (Jᶜ : Finset (Fin D.numCrossings)) :=
  (mirrorThree_compl_toggle M h).trans (three_toggle_eq M (M.isStraight_compl h)).symm

/-- The correction in the projection before the slide joins what outer points join. -/
theorem exists_leftLink_circleJoins_mirror
    (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J) :
    ∃ R, M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
        ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J)ᶜ = some R ∧
      circleJoins J ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J) (mirrorLink R) =
        circleJoins J ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J)
          M.mirrorKeepLink := by
  obtain ⟨R, hR, hj⟩ := M.exists_leftLink_circleJoins (M.isStraight_compl h)
  rw [← M.toggle_compl h] at hR hj
  exact ⟨R, hR, (circleJoins_mirrorLink_congr hj).trans (by rw [M.mirrorLink_keepLink])⟩

/-- Into a straight state the links after the slide join what outer points join. -/
theorem exists_rightLink_circleJoins_mirror_of_isStraight
    (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J)
    {B' : Finset (Fin D'.numCrossings)}
    (hB' : B' = J.image M.mirrorPosition ∨
      B' = ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J).image M.mirrorPosition) :
    ∃ R, M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) = some R ∧
      circleJoins J B' (mirrorLink R) = circleJoins J B' M.mirrorSlideLink := by
  obtain ⟨⟨R₂, hR₂, hj₂⟩, ⟨R₁, hR₁, hj₁⟩⟩ :=
    M.exists_rightLink_circleJoins_of_isStraight (M.isStraight_compl h)
  rcases hB' with rfl | rfl
  · have e : ((J.image M.mirrorPosition)ᶜ : Finset (Fin D'.numCrossings)) =
        (Jᶜ : Finset (Fin D.numCrossings)).image M.samePlace := mirrorThree_compl_image M J
    refine ⟨R₁, ?_, ?_⟩
    · rw [e]
      exact hR₁
    · refine (circleJoins_mirrorLink_congr ?_).trans (by rw [M.mirrorLink_slideLink])
      rw [e]
      exact hj₁
  · have e : ((((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J).image
        M.mirrorPosition)ᶜ : Finset (Fin D'.numCrossings)) =
        ((ClarkMorrisonWalker.Triangle.ofThree M).toggle
          (Jᶜ : Finset (Fin D.numCrossings))).image M.samePlace :=
      (mirrorThree_compl_image M _).trans
        (congrArg (Finset.image M.samePlace) (M.toggle_compl h))
    refine ⟨R₂, ?_, ?_⟩
    · rw [e]
      exact hR₂
    · refine (circleJoins_mirrorLink_congr ?_).trans (by rw [M.mirrorLink_slideLink])
      rw [e]
      exact hj₂

/-- In the layer of the isotopy the links after the slide join what outer points join. -/
theorem exists_rightLink_circleJoins_mirror_of_inIsotopyLayer
    (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InIsotopyLayer J) :
    ∃ R, M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        ((J.image M.mirrorPosition)ᶜ : Finset (Fin D'.numCrossings)) = some R ∧
      circleJoins J (J.image M.mirrorPosition) (mirrorLink R) =
        circleJoins J (J.image M.mirrorPosition) M.mirrorSlideLink := by
  obtain ⟨R, hR, hj⟩ := M.exists_rightLink_circleJoins_of_inIsotopyLayer
    (B := (Jᶜ : Finset (Fin D.numCrossings)))
    (@decide_eq_true _ (_) ((mirrorThree_inIsotopyLayer_iff M).1 h))
  have e : ((J.image M.mirrorPosition)ᶜ : Finset (Fin D'.numCrossings)) =
      (Jᶜ : Finset (Fin D.numCrossings)).image M.samePlace := mirrorThree_compl_image M J
  refine ⟨R, ?_, ?_⟩
  · rw [e]
    exact hR
  · refine (circleJoins_mirrorLink_congr ?_).trans (by rw [M.mirrorLink_slideLink])
    rw [e]
    exact hj

end Canon.LinkHomology.ReidemeisterThreeData
