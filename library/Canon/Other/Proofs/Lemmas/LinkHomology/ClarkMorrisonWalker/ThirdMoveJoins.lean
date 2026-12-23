import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleJoins

/-!
# The formal links of a third move join what the seamed surfaces join

The links of the inclusions of the common retract, before and after the slide, join the same
circles as the outer points do going across, and so as the surfaces with local seams.

## Main results

* `LinkHomology.ReidemeisterThreeData.exists_leftLink_circleJoins`;
* `LinkHomology.ReidemeisterThreeData.exists_rightLink_circleJoins_of_isStraight`,
  `exists_rightLink_circleJoins_of_inIsotopyLayer`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

open LinkHomology.ReidemeisterThreeData (modelSlot)

/-- The slot that a slot of the model stands for. -/
def unmodelSlot (x : Slot) : Slot := if x.1 = 1 then (1, x.2 - 1) else x

theorem modelSlot_unmodelSlot : ∀ x, modelSlot (unmodelSlot x) = x := by decide

/-- Where a map of the slots of the model takes a slot of the triangle after the slide. -/
def slidSlotMap (χ : Slot → Slot) (x : Slot) : Slot := slide (unmodelSlot (χ (modelSlot x)))

/-- The slots not on a small circle of the second state. -/
def offRing (π : Pair) (x : Slot) : Bool := decide (IsOut (exit π.upper x))

/-- The local steps that the correction before the slide and the link out of the straight state
into the changed one need. -/
theorem reaches_retract_bigon :
    (∀ x, offRing (Pair.ofMove 0) x = true →
      reaches ((Pair.ofMove 0).circleSteps ++ (Pair.ofMove 0).acrossSteps) (false, x) (true, x)
        = true) ∧
    (∀ y, IsOut y → reaches ((Pair.ofMove 0).circleSteps ++
      (((List.finRange 3).product (List.finRange 4)).filter (offRing (Pair.ofMove 0))).map
        fun x => ((false, x), (true, x))) (false, y) (true, (Pair.ofMove 0).across y) = true) ∧
    (∀ x, reaches ((Pair.ofMove 2).circleSteps ++ (Pair.ofMove 2).acrossSteps) (false, x)
        (true, slidSlotMap LinkHomology.Triangle.bigon x) = true) ∧
    ∀ y, IsOut y → reaches ((Pair.ofMove 2).circleSteps ++
      (((List.finRange 3).product (List.finRange 4)).filter fun _ => true).map
        fun x => ((false, x), (true, slidSlotMap LinkHomology.Triangle.bigon x))) (false, y)
        (true, (Pair.ofMove 2).across y) = true := by
  decide +kernel

/-- The local steps that the link through the changed state needs. -/
theorem reaches_saddle :
    (∀ x, IsOut x → offRing (Pair.ofMove 1) x = true) ∧
    (∀ x, reaches ((Pair.ofMove 1).circleSteps ++ (Pair.ofMove 1).acrossSteps)
        (true, exit (Pair.ofMove 2).upper x)
        (true, exit (Pair.ofMove 2).upper (partner (Pair.ofMove 2).upper x)) = true ∧
      reaches ((Pair.ofMove 1).circleSteps ++ (Pair.ofMove 1).acrossSteps)
        (true, exit (Pair.ofMove 2).upper x)
        (true, exit (Pair.ofMove 2).upper (side x)) = true) ∧
    (∀ x, reaches ((Pair.ofMove 1).circleSteps ++ (Pair.ofMove 1).acrossSteps) (false, x)
        (true, exit (Pair.ofMove 2).upper (slidSlotMap LinkHomology.Triangle.bigon x)) = true ∧
      (offRing (Pair.ofMove 1) x = true →
        reaches ((Pair.ofMove 1).circleSteps ++ (Pair.ofMove 1).acrossSteps) (true, x)
          (true, exit (Pair.ofMove 2).upper x) = true)) ∧
    ∀ y, IsOut y → reaches ((Pair.ofMove 1).circleSteps ++
      ((((List.finRange 3).product (List.finRange 4)).product
        ((List.finRange 3).product (List.finRange 4))).filter fun x =>
          offRing (Pair.ofMove 1) x.2 && decide (exit (Pair.ofMove 2).upper
            (slidSlotMap LinkHomology.Triangle.bigon x.1) = exit (Pair.ofMove 2).upper x.2)).map
        fun x => ((false, x.1), (true, x.2))) (false, y) (true, (Pair.ofMove 1).across y) =
          true := by
  decide +kernel

/-- The local steps that the isotopy needs. -/
theorem reaches_isotopy : ∀ i : Fin 7, (Pair.ofMove i).lower 2 = true →
    (∀ x, reaches ((Pair.ofMove i).circleSteps ++ (Pair.ofMove i).acrossSteps) (false, x)
        (true, slidSlotMap LinkHomology.Triangle.isotopy x) = true) ∧
    ∀ y, IsOut y → reaches ((Pair.ofMove i).circleSteps ++
      (((List.finRange 3).product (List.finRange 4)).filter fun _ => true).map
        fun x => ((false, x), (true, slidSlotMap LinkHomology.Triangle.isotopy x))) (false, y)
        (true, (Pair.ofMove i).across y) = true := by
  decide +kernel

/-- The small circles of the changed state and of the slid straight one. -/
theorem ring_ofMove : ∀ i : Fin 2, let π := Pair.ofMove (Fin.castLE (by omega) i)
    let S := π.upper
    let x₀ := π.across (1, 0)
    ¬IsOut (exit S x₀) ∧
      (∀ x, ¬IsOut (exit S x) →
        ¬IsOut x ∧ ¬IsOut (exit S (side x)) ∧ ¬IsOut (exit S (partner S x))) ∧
      ∀ x, ¬IsOut (exit S x) →
        ∃ n : Fin 4, x = (step S)^[n.val] x₀ ∨ x = partner S ((step S)^[n.val] x₀) := by
  decide +kernel

end Canon.UnorientedVirtualTangleDiagram.Triangle

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle ClarkMorrisonWalker
open Sum

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {B : Finset (Fin D.numCrossings)}

/-- The links that outer points make across the slide. -/
abbrev slideLink : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop :=
  outerLink M.threeFrame M.corners₃ M.triangleBase M.slideEquiv (finCongr M.numFreeCircles_eq)

/-- The links that outer points make to themselves. -/
abbrev keepLink : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop :=
  outerLink M.threeFrame M.corners₃ M.triangleBase (Equiv.refl _) (Equiv.refl _)

theorem cornerSlot_eq_localSlot (x : Slot) :
    cornerSlot M.clockwise M.corners₃ M.triangleBase x = M.localSlot (modelSlot x) :=
  inl_injective (M.cornerPlace_eq x)

theorem slidPoint_localPoint_cornerSlot (χ : Slot → Slot) (x : Slot) :
    M.slidPoint (M.localPoint χ (inl (cornerSlot M.clockwise M.corners₃ M.triangleBase x))) =
      inl (cornerSlot M.clockwise M.slidCorners₃ M.slidBase (slidSlotMap χ x)) := by
  rw [M.cornerSlot_eq_localSlot, localPoint, Sum.map_inl,
    extendLocal_apply M.localSlot_injective, M.slidPoint_inl,
    show M.localSlot (χ (modelSlot x)) = cornerSlot M.clockwise M.corners₃ M.triangleBase
      (unmodelSlot (χ (modelSlot x))) by rw [M.cornerSlot_eq_localSlot, modelSlot_unmodelSlot]]
  exact congrArg inl (inl_injective (M.isTriangleMove.slide.map_corner _))

theorem slidPoint_eq_map (P : MarkedPoint D.toUnorientedDiagram) :
    M.slidPoint P = Sum.map M.slideEquiv (finCongr M.numFreeCircles_eq) P := by
  rcases P with x | k
  · exact M.slidPoint_inl x
  · rfl

theorem slidPoint_localPoint_of_not (χ : Slot → Slot) (P : MarkedPoint D.toUnorientedDiagram)
    (hP : ∀ x, P ≠ inl (cornerSlot M.clockwise M.corners₃ M.triangleBase x)) :
    M.slidPoint (M.localPoint χ P) =
      Sum.map M.slideEquiv (finCongr M.numFreeCircles_eq) P := by
  rw [M.slidPoint_eq_map]
  rcases P with z | k
  · refine congrArg (Sum.map _ _) (congrArg inl (extendLocal_of_not _ fun l hl => ?_))
    exact hP (unmodelSlot l) (congrArg inl (hl.symm.trans
      (by rw [M.cornerSlot_eq_localSlot, modelSlot_unmodelSlot])))
  · rfl

theorem localSlot_b_t :
    (M.crossingB, M.t) = cornerSlot M.clockwise M.corners₃ M.triangleBase (1, 0) := by
  rw [M.cornerSlot_eq_localSlot]
  exact M.localSlot_eq.2.2.2.2.2.1.symm

/-- The correction in the inclusion before the slide joins what outer points join. -/
theorem exists_leftLink_circleJoins
    (h : (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B) :
    ∃ R, M.leftLink B ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B) = some R ∧
      circleJoins B ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B) R =
        circleJoins B ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B) M.keepLink := by
  set A := (ClarkMorrisonWalker.Triangle.ofThree M).toggle B
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 h
  have hA : A = insert M.crossingB (B.erase M.crossingA) := three_toggle_eq M h
  have hne : A ≠ B := fun e => hb (e ▸ hA ▸ Finset.mem_insert_self _ _)
  refine ⟨_, by rw [leftLink, if_neg hne, if_pos ⟨hc, hA⟩], ?_⟩
  have hP := (isFramedPair_of_isStraight h).1
  obtain ⟨hinto, hback, -, -⟩ := reaches_retract_bigon
  refine hP.circleJoins_eq_of_keep (Equiv.refl _) id (offRing (Pair.ofMove 0)) (f := id)
    (fun _ => rfl) (fun P _ => by cases P <;> rfl) (fun P Q => and_congr_right fun _ => ?_)
    hinto hback
  obtain ⟨h₁, h₂, h₃⟩ := ring_ofMove 0
  rw [ne_eq, M.localSlot_b_t]
  refine (not_congr (hP.upper.markedCircle_eq_ring_iff rfl h₁ h₂ h₃ P)).trans ?_
  exact not_exists.trans (forall_congr' fun x => not_and.trans
    (forall_congr' fun _ => Decidable.not_not.trans decide_eq_true_iff.symm))

/-- Out of a straight state the links after the slide join what outer points join. -/
theorem exists_rightLink_circleJoins_of_isStraight
    (h : (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B) :
    (∃ R, M.rightLink B (((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image
        (finCongr M.numCrossings_eq)) = some R ∧
      circleJoins B (((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image
        (finCongr M.numCrossings_eq)) R =
        circleJoins B (((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image
          (finCongr M.numCrossings_eq)) M.slideLink) ∧
    ∃ R, M.rightLink B (B.image (finCongr M.numCrossings_eq)) = some R ∧
      circleJoins B (B.image (finCongr M.numCrossings_eq)) R =
        circleJoins B (B.image (finCongr M.numCrossings_eq)) M.slideLink := by
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 h
  have hA : ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image M.samePlace =
      insert (M.samePlace M.crossingB) ((B.image M.samePlace).erase (M.samePlace M.crossingA)) := by
    rw [three_toggle_eq M h, Finset.image_insert, Finset.image_erase M.samePlace_injective]
  have hne : B.image M.samePlace ≠
      insert (M.samePlace M.crossingB) ((B.image M.samePlace).erase (M.samePlace M.crossingA)) :=
    fun e => hb ((M.samePlace_injective.mem_finset_image).1 (e ▸ Finset.mem_insert_self _ _))
  obtain ⟨-, hP₁, hP₂⟩ := isFramedPair_of_isStraight h
  obtain ⟨-, -, hinto, hback⟩ := reaches_retract_bigon
  refine ⟨⟨_, by rw [rightLink, if_neg hc]; exact if_pos hA, ?_⟩,
    ⟨_, by rw [rightLink, if_neg hc]; exact (if_neg hne).trans (if_pos rfl), ?_⟩⟩
  · refine hP₂.circleJoins_eq_of_keep (finCongr M.numFreeCircles_eq) _ (fun _ => true)
      (f := M.bigonPoint) (fun x => ?_) (fun P hP => ?_) (fun P Q => by simp)
      (fun x _ => hinto x) hback
    · rw [M.bigonPoint_eq]
      exact M.slidPoint_localPoint_cornerSlot _ x
    · rw [M.bigonPoint_eq]
      exact M.slidPoint_localPoint_of_not _ P hP
  · obtain ⟨hout, hstep, hinto', hback'⟩ := reaches_saddle
    refine hP₁.circleJoins_eq_of_resolved (finCongr M.numFreeCircles_eq) hP₂.upper (fun c hc' => ?_)
      (slidSlotMap Triangle.bigon) (offRing (Pair.ofMove 1)) (f := M.bigonPoint)
      (fun x => ?_) (fun P hP => ?_) (fun P Q => ?_) hout hstep hinto' hback'
    · have hv := hP₁.forall_ne_symm hc'
      have h₁ := hP₁.isDisorientedAt_iff _ hv
      have h₂ := hP₂.isDisorientedAt_iff _ hv
      simp only [Equiv.apply_symm_apply] at h₁ h₂
      have := h₂.trans h₁.symm
      simp only [IsDisorientedAt] at this
      exact decide_eq_decide.1
        ((by decide : ∀ a b p : Bool, (a = p ↔ b = p) → a = b) _ _ _ this)
    · rw [M.bigonPoint_eq]
      exact M.slidPoint_localPoint_cornerSlot _ x
    · rw [M.bigonPoint_eq]
      exact M.slidPoint_localPoint_of_not _ P hP
    · obtain ⟨h₁, h₂, h₃⟩ := ring_ofMove 1
      refine and_congr (by rw [show ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image
        (finCongr M.numCrossings_eq) = _ from hA]) ?_
      rw [ne_eq, M.slidPoint_inl, M.localSlot_b_t,
        show M.slideEquiv (cornerSlot M.clockwise M.corners₃ M.triangleBase (1, 0)) =
          cornerSlot M.clockwise M.slidCorners₃ M.slidBase ((Pair.ofMove 1).across (1, 0)) from
          hP₁.map_corner (1, 0)]
      refine (not_congr (hP₁.upper.markedCircle_eq_ring_iff rfl h₁ h₂ h₃ Q)).trans ?_
      exact not_exists.trans (forall_congr' fun x => not_and.trans
        (forall_congr' fun _ => Decidable.not_not.trans decide_eq_true_iff.symm))

/-- In the layer of the isotopy the links after the slide join what outer points join. -/
theorem exists_rightLink_circleJoins_of_inIsotopyLayer
    (h : (ClarkMorrisonWalker.Triangle.ofThree M).InIsotopyLayer B) :
    ∃ R, M.rightLink B (B.image (finCongr M.numCrossings_eq)) = some R ∧
      circleJoins B (B.image (finCongr M.numCrossings_eq)) R =
        circleJoins B (B.image (finCongr M.numCrossings_eq)) M.slideLink := by
  obtain ⟨i, hP⟩ := exists_isFramedPair_of_inIsotopyLayer h
  have hc : M.crossingC ∈ B := of_decide_eq_true h
  have hlow : (Pair.ofMove i).lower 2 = true :=
    ((hP.lower.state_eq 2).trans (M.cornerState_iff B 2).symm).2
      (by simp [cornerState, corners, hc])
  obtain ⟨hinto, hback⟩ := reaches_isotopy i hlow
  refine ⟨_, by rw [rightLink, if_pos hc]; exact if_pos rfl, ?_⟩
  refine hP.circleJoins_eq_of_keep (finCongr M.numFreeCircles_eq) _ (fun _ => true)
    (f := M.isotopyPoint) (fun x => ?_) (fun P hP => ?_) (fun P Q => by simp)
    (fun x _ => hinto x) hback
  · rw [M.isotopyPoint_eq]
    exact M.slidPoint_localPoint_cornerSlot _ x
  · rw [M.isotopyPoint_eq]
    exact M.slidPoint_localPoint_of_not _ P hP

end Canon.LinkHomology.ReidemeisterThreeData
