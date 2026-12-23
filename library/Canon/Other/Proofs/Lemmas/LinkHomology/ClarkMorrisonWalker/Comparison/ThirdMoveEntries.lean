import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TriangleEntry
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveJoins

/-!
# The local surfaces of a third move are the formal links up to units

Let comparisons of two diagrams that differ by a third move forget the marks by surfaces coloured
by colourings that agree at the points joined across. Then each allowed local surface at a pair of
states of the move is a unit times the formal link between them, in the second configuration upside
down. These are the inputs of the existence of the maps of third moves and of the proof that
every one of them is a lift up to a unit.

## Main results

* `ClarkMorrisonWalker.exists_unit_ofSurface_leftLink`,
  `ClarkMorrisonWalker.exists_unit_ofSurface_rightLink`;
* `ClarkMorrisonWalker.exists_unit_ofSurface_mirrorLeftLink`,
  `ClarkMorrisonWalker.exists_unit_ofSurface_mirrorRightLink`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'}
  (hω : (ω : R) ^ 2 = -1) (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')

include hω hκ hk

section three

variable (M : ReidemeisterThreeData D D')

/-- A local surface from a straight state to its bigon is a unit times the correction of the
formal inclusion. -/
theorem exists_unit_ofSurface_leftLink (hD' : (ofLinkDiagram D').IsPlanar)
    {B : Finset (Fin D.numCrossings)} (hB : (ofThree M).IsStraight B)
    {f : DisorientedSurface (disorientedSmoothing D B)
      (disorientedSmoothing D ((ofThree M).toggle B))}
    (hf : IsMinimalSeamSurface id (ofThree M).corners (ofThree M).keepOuter B ((ofThree M).toggle B)
      f) (hu : f.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hu = (u : R) •
      κ.entry κ (linkEntry R hD hD B ((ofThree M).toggle B)
        (M.leftLink B ((ofThree M).toggle B))) := by
  have hP := (ReidemeisterThreeData.isFramedPair_of_isStraight hB).1
  obtain ⟨S, hS, hclass⟩ := M.exists_leftLink_circleJoins hB
  rw [hS]
  exact hP.exists_unit_ofSurface_eq_entry (Equiv.refl _) hω hκ hκ hk hk
    (fun P _ => by cases P <;> rfl) (M.keepOuter_iff hP) M.mem_corners_iff hf hclass
    (M.degree_spanned_leftLink hD' ((three_inSummand_iff M).1 (.inr hB)) hS) hu

include hκ' hk'

/-- A local surface across the slide is a unit times the formal link after the slide. -/
theorem exists_unit_ofSurface_rightLink
    (hkk : ∀ P, IsOuterPoint (ofThree M).sides P → k' ((ofThree M).slide P) = k P)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hBB' : (ofThree M).InIsotopyLayer B ∧ B' = B.image (ofThree M).position ∨
      (ofThree M).IsStraight B ∧ (B' = B.image (ofThree M).position ∨
        B' = ((ofThree M).toggle B).image (ofThree M).position))
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B B'
      f) (hu : f.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hu = (u : R) •
      κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) := by
  obtain ⟨i, hP, S, hS, hclass⟩ : ∃ i, IsFramedPair D D' B B' M.threeFrame
      (UnorientedVirtualTangleDiagram.Triangle.Pair.ofMove i) M.corners₃ M.triangleBase
      M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq) M.slideEquiv ∧
      ∃ S, M.rightLink B B' = some S ∧
        circleJoins B B' S = circleJoins B B' M.slideLink := by
    rcases hBB' with ⟨hB, rfl⟩ | ⟨hB, rfl | rfl⟩
    · exact (ReidemeisterThreeData.exists_isFramedPair_of_inIsotopyLayer hB).imp fun i hi =>
        ⟨hi, M.exists_rightLink_circleJoins_of_inIsotopyLayer hB⟩
    · exact ⟨1, (ReidemeisterThreeData.isFramedPair_of_isStraight hB).2.1,
        (M.exists_rightLink_circleJoins_of_isStraight hB).2⟩
    · exact ⟨2, (ReidemeisterThreeData.isFramedPair_of_isStraight hB).2.2,
        (M.exists_rightLink_circleJoins_of_isStraight hB).1⟩
  have hsum : M.InSummand B :=
    (three_inSummand_iff M).1 (hBB'.elim (fun h => .inl h.1) fun h => .inr h.1)
  rw [hS]
  exact hP.exists_unit_ofSurface_eq_entry (finCongr M.numFreeCircles_eq) hω hκ hκ' hk hk'
    (fun P hj => (congrArg k' (M.slidPoint_eq_map P).symm).trans
      (hkk P ((M.isOuterPoint_oldSides_iff P).2 hj)))
    (M.slideOuter_iff hP) M.mem_corners_iff hf hclass
    (M.degree_spanned_rightLink hsum hS) hu

end three

section mirrorThree

variable (M : ReidemeisterThreeData D.mirror D'.mirror)

omit hω hκ hk in
/-- The mirrored entry of some links is a sign times their surface. -/
private theorem exists_unit_entry_mirrorEntry {E E' : LinkDiagram}
    {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
    (μ : FormalComparison (plainFunctor R ω) hE) (μ' : FormalComparison (plainFunctor R ω) hE')
    (A : Finset (Fin E.numCrossings)) (J : Finset (Fin E'.numCrossings))
    (S : MarkedPoint E'.mirror.toUnorientedDiagram → MarkedPoint E.mirror.toUnorientedDiagram →
      Prop)
    {x : (⟨disorientedSmoothing E A, stateShift E A⟩ : UndottedDisorientedCob R ω) ⟶
      ⟨disorientedSmoothing E' J, stateShift E' J⟩}
    (hx : ∃ u : Rˣ, x = (u : R) • μ.entry μ' (pointSurface R hE hE' A J fun p q =>
      ∃ q' p', S q' p' ∧ mirrorPoint E' q' = q ∧ mirrorPoint E p' = p)) :
    ∃ u : Rˣ, x = (u : R) • μ.entry μ' (mirrorEntry R hE hE' A J (some S)) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨s, hs⟩ : IsUnit ((-1) ^ ((∑ c ∈ (Aᶜ : Finset (Fin E.numCrossings)), (c : ℕ)) +
      ∑ c ∈ (Jᶜ : Finset (Fin E'.numCrossings)), (c : ℕ)) : R) := isUnit_one.neg.pow _
  refine ⟨u * s⁻¹, ?_⟩
  rw [mirrorEntry, ← hs, FormalComparison.entry_smul, smul_smul, ← Units.val_mul,
    inv_mul_cancel_right]
  rfl

/-- A local surface at a straight state, upside down, is a unit times the correction of the formal
projection. -/
theorem exists_unit_ofSurface_mirrorLeftLink (hD' : (ofLinkDiagram D').IsPlanar)
    {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).IsStraight J)
    {f : DisorientedSurface (disorientedSmoothing D J)
      (disorientedSmoothing D ((ofMirrorThree M).toggle J))}
    (hf : IsMinimalSeamSurface id (ofMirrorThree M).corners (ofMirrorThree M).keepOuter J
      ((ofMirrorThree M).toggle J) f)
    (hu : f.reverse.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hu = (u : R) •
      κ.entry κ (mirrorEntry R hD hD ((ofMirrorThree M).toggle J) J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (((ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)))) := by
  have hP := (M.isFramedPair_mirror_of_isStraight hJ).1
  obtain ⟨S, hS, hclass⟩ := M.exists_leftLink_circleJoins_mirror hJ
  refine Eq.mpr (congrArg (fun l => ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse
    hu = (u : R) • κ.entry κ (mirrorEntry R hD hD _ J l)) hS) ?_
  refine exists_unit_entry_mirrorEntry κ κ _ _ S ?_
  exact hP.exists_unit_ofSurface_reverse_eq_entry (Equiv.refl _) hω hκ hκ hk hk
    (fun P _ => by cases P <;> rfl) (M.mirror_keepOuter_iff hP) M.mem_mirror_corners_iff hf
    hclass (fun _ _ => Iff.rfl)
    (M.degree_spanned_mirrorLeftLink hD' ((mirrorThree_inSummand_iff M).1 (.inr hJ)) hS) hu

include hκ' hk'

/-- A local surface across the slide, upside down, is a unit times the formal link of the
projection after the slide. -/
theorem exists_unit_ofSurface_mirrorRightLink
    (hkk : ∀ P, IsOuterPoint (ofMirrorThree M).sides P →
      k' ((ofMirrorThree M).slide P) = k P)
    {A : Finset (Fin D'.numCrossings)} {J : Finset (Fin D.numCrossings)}
    (hAJ : (ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position ∨
      (ofMirrorThree M).IsStraight J ∧ (A = J.image (ofMirrorThree M).position ∨
        A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position))
    {f : DisorientedSurface (disorientedSmoothing D J) (disorientedSmoothing D' A)}
    (hf : IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
      (ofMirrorThree M).slideOuter J A f)
    (hu : f.reverse.IsUndotted) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hu = (u : R) •
      κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  obtain ⟨i, hP, S, hS, hclass⟩ : ∃ i, IsFramedPair D D' J A M.mirrorThreeFrame
      (UnorientedVirtualTangleDiagram.Triangle.Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition M.mirrorSlideEquiv ∧
      ∃ S, M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)) = some S ∧
        circleJoins J A (mirrorLink S) = circleJoins J A M.mirrorSlideLink := by
    rcases hAJ with ⟨hJ, rfl⟩ | ⟨hJ, hA⟩
    · exact (M.exists_isFramedPair_mirror_of_inIsotopyLayer hJ).imp fun i hi =>
        ⟨hi, M.exists_rightLink_circleJoins_mirror_of_inIsotopyLayer hJ⟩
    · rcases hA with rfl | rfl
      · exact ⟨1, (M.isFramedPair_mirror_of_isStraight hJ).2.1,
          M.exists_rightLink_circleJoins_mirror_of_isStraight hJ (.inl rfl)⟩
      · exact ⟨2, (M.isFramedPair_mirror_of_isStraight hJ).2.2,
          M.exists_rightLink_circleJoins_mirror_of_isStraight hJ (.inr rfl)⟩
  have hsum : M.InSummand (Jᶜ : Finset (Fin D.numCrossings)) :=
    (mirrorThree_inSummand_iff M).1 (hAJ.elim (fun h => .inl h.1) fun h => .inr h.1)
  refine Eq.mpr (congrArg (fun l => ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse
    hu = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J l)) hS) ?_
  refine exists_unit_entry_mirrorEntry κ' κ _ _ S ?_
  exact hP.exists_unit_ofSurface_reverse_eq_entry (finCongr M.numFreeCircles_eq) hω hκ hκ' hk hk'
    (fun P hj => (congrArg k' (M.mirror_slide_eq P).symm).trans
      (hkk P ((M.isOuterPoint_mirror_oldSides_iff P).2 hj)))
    (M.mirror_slideOuter_iff hP) M.mem_mirror_corners_iff hf hclass (fun _ _ => Iff.rfl)
    (M.degree_spanned_mirrorRightLink hsum hS) hu

end mirrorThree

end Canon.ClarkMorrisonWalker

end
