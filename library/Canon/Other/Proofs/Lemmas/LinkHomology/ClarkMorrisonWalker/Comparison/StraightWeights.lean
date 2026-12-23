import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StraightRows
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TriangleCover
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams

/-!
# The weights of the capped surfaces of a straight third move

At canonical colours that agree across the slide, the saddles from the oriented state into the
normal one and back close one seam at the first corner, and the saddles into the normal state
followed by the normal component and a saddle close one at the position of the second. The two
seams have opposite signs.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.HasWeight.stack_crossings_of_forall`,
  `ClarkMorrisonWalker.DisorientedSurface.HasWeight.stack_crossings_single`;
* `ClarkMorrisonWalker.hasWeight_straight_back`, `ClarkMorrisonWalker.hasWeight_straight_slide`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle
open ClarkMorrisonWalker.Triangle (ofThree)
open Sum DisorientedSurface

namespace DisorientedSurface.HasWeight

variable {D D' D'' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {B'' : Finset (Fin D''.numCrossings)}
  [IsEmpty (StateMark D B)] {τ : Fin D'.numCrossings ≃ Fin D''.numCrossings}
  {join' : EndPoint D' D'' → EndPoint D' D'' → Prop}
  {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
  {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
  {cU : (disorientedSmoothing D'' B'').Circle ⊕ StateMark D'' B'' × Bool → Bool}
  {s t : ℂ} {d e : ℤ} (hcap : f.IsCapped) (hf : f.HasWeight cS cT s d)
  (hg : (stateSurface (isSeamPairing_crossingMate τ B' B'') join').HasWeight cT cU t e)
  (hsp : (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).Spans)

include hcap hf hg hsp

/-- If every crossing keeps its marks the signs multiply. -/
theorem stack_crossings_of_forall
    (hkeep : ∀ x, IsDisorientedAt D' B' x → IsDisorientedAt D'' B'' (τ x)) :
    (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).HasWeight cS cU
      (s * t) (d + e) := by
  have h := hf.stack_crossings hcap hg hsp
  rwa [Finset.filter_eq_empty_iff.2 (fun r _ e => e.2 (hkeep _ r.1.2)), Finset.prod_empty,
    mul_one] at h

/-- If one crossing loses its marks, the seam closed there gives one more sign. -/
theorem stack_crossings_single {c : Fin D'.numCrossings} (hc : IsDisorientedAt D' B' c)
    (hgone : ¬IsDisorientedAt D'' B'' (τ c))
    (hkeep : ∀ x, IsDisorientedAt D' B' x → x ≠ c → IsDisorientedAt D'' B'' (τ x)) :
    (f.stack (stateSurface (isSeamPairing_crossingMate τ B' B'') join')).HasWeight cS cU
      (s * t * fringeSign (cT (inr ((⟨c, hc⟩, true), true)))) (d + e) := by
  have h := hf.stack_crossings hcap hg hsp
  rwa [Finset.prod_eq_single_of_mem (⟨c, hc⟩, true)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hgone⟩)] at h
  rintro ⟨⟨x, hx⟩, b⟩ hr hne
  obtain ⟨-, rfl, hx'⟩ := Finset.mem_filter.1 hr
  by_contra
  exact hx' (hkeep x hx fun e => hne (by subst e; rfl))

end DisorientedSurface.HasWeight

variable {D D' : LinkDiagram} {M : ReidemeisterThreeData D D'} {k : PointColouring D}
  (hc : D.isPositive M.crossingC = true) (hA : D.isPositive M.crossingA = false)
  {O : Finset (Fin D.numCrossings)} (hO : ∀ x, ¬IsDisorientedAt D O x)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)

include hc hA hO

/-- The normal state and its image read as the last pair of the layer. -/
theorem isFramedPair_normal_straight :
    IsFramedPair D D' (insert M.crossingC (O.erase M.crossingA))
      ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position) M.threeFrame
      (Pair.ofMove 6) M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase
      (finCongr M.numCrossings_eq) M.slideEquiv := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, -, -⟩ := straight_isStraight hc hA hO
  exact M.isFramedPair_slide rfl
    (by simp [ReidemeisterThreeData.cornerState, Pair.ofMove, hac, hbc, hBO])
    (by simp [ReidemeisterThreeData.slidCornerState, Pair.ofMove, hac, hbc, hBO])
    fun _ _ => Iff.rfl

/-- The seams of the normal component keep the marks. -/
theorem isDisorientedAt_seamPosition_straight (x : Fin D.numCrossings) :
    IsDisorientedAt D' ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position)
        ((ofThree M).seamPosition x) ↔
      IsDisorientedAt D (insert M.crossingC (O.erase M.crossingA)) x := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨-, hN'⟩ := straight_disoriented hc hA hO
  obtain ⟨-, hN'', -⟩ := straight_disoriented_image hc hA hO
  have e : (ofThree M).seamPosition = ((Equiv.swap M.crossingA M.crossingC).trans
      (Equiv.swap M.crossingA M.crossingB)).trans (ofThree M).position :=
    if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from hc)
  rw [e, Equiv.trans_apply, hN', hN'', Equiv.trans_apply, Equiv.swap_apply_def,
    Equiv.swap_apply_def]
  split_ifs <;> simp_all [hac.symm, hbc.symm, hab.symm]

include hk

/-- **Saddles into the normal state and back** close a seam at the first corner. -/
theorem hasWeight_straight_back :
    (((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O (insert M.crossingC O))
        (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingC O)
        (insert M.crossingC (O.erase M.crossingA))) (samePoint D))).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _)
        (insert M.crossingC (O.erase M.crossingA)) (insert M.crossingC O))
        (samePoint D))).HasWeight (stateColour k O) (stateColour k (insert M.crossingC O))
      (fringeSign (k (inl (M.crossingA, 1)))) (-6) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hS, hN⟩ := straight_disoriented hc hA hO
  have : IsEmpty (StateMark D O) := ⟨fun m => hO _ m.1.2⟩
  have w₁ := hasWeight_saddle hk (B := O) (C := insert M.crossingC O) (c := M.crossingC) fun x => by
    simp [hO x, hS]
  have hd : ∀ x, (IsDisorientedAt D (insert M.crossingC O) x ↔
      IsDisorientedAt D (insert M.crossingC (O.erase M.crossingA)) x) ↔ x ≠ M.crossingA :=
    fun x => by
      rw [hS, hN]
      by_cases e : x = M.crossingA <;> simp [e, hac]
  have w₂ := hasWeight_saddle hk hd
  have w₃ := hasWeight_saddle hk fun x => iff_comm.trans (hd x)
  have sp₁ := (spansFromBelow_saddle (D := D) (B := O) (C := insert M.crossingC O)).stack
    (spansFromBelow_saddle (C := insert M.crossingC (O.erase M.crossingA)))
  have h := (w₁.stack_crossings_of_forall isCapped_crossingMate w₂ sp₁.spans
    fun x hx => (hN x).2 (.inr ((hS x).1 hx))).stack_crossings_single
      isCapped_crossingMate.stack w₃ (sp₁.stack spansFromBelow_saddle).spans
      ((hN _).2 (.inl rfl)) (fun e => hac ((hS _).1 e))
      fun x hx hne => (hS x).2 (((hN x).1 hx).resolve_left hne)
  rw [stateColour_eq hk.toIsColoured (liesOn_markSlot _)] at h
  simp only [one_mul, Int.reduceAdd, markSlot, hA, Bool.false_eq_true, if_false, cond_true] at h
  exact h

variable {k' : PointColouring D'}
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
  (hkk : ∀ P, IsJoinedPoint false M.threeFrame M.corners₃ M.triangleBase P →
    k' (Sum.map M.slideEquiv (finCongr M.numFreeCircles_eq) P) = k P)

include hk' hkk

omit hO in
omit hc hA hO in
/-- At the position of the second corner the colour is opposite to that at the first. -/
theorem colour_slid_straight {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {i : Fin 7}
    (hP : IsFramedPair D D' B B' M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase
      M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq) M.slideEquiv) :
    k' (inl ((ofThree M).position M.crossingB, (1 : Fin 4))) =
      !k (inl (M.crossingA, (1 : Fin 4))) := by
  obtain ⟨x, hx⟩ := exists_cornerSlot_eq M.threeFrame.clockwise M.corners₃ M.triangleBase
    (z := (M.crossingA, (1 : Fin 4))) (k := 0) rfl
  have h0 : x.1 = 0 := M.corner_injective (congrArg Prod.fst hx)
  have e := hP.colour_cornerSlot_eq _ hk hk' hkk x
  rw [hx] at e
  have hx' : cornerSlot M.threeFrame.clockwise M.slidCorners₃ M.slidBase x =
      ((ofThree M).position M.crossingB, (1 : Fin 4) + 2) := by
    refine Prod.ext ?_ ?_
    · show M.slidCorners₃ x.1 = _
      rw [h0, M.slidCorners₃_apply]
      rfl
    · have hx₂ : M.triangleBase x.1 + orientSlot M.threeFrame.clockwise x.2 = 1 :=
        congrArg Prod.snd hx
      show _ = (1 : Fin 4) + 2
      rw [← hx₂]
      show M.triangleBase x.1 + 2 + _ = M.triangleBase x.1 + _ + 2
      exact add_right_comm _ _ _
  rw [hx', colour_add_two hk' ((ofThree M).position M.crossingB, 1)] at e
  rw [← e, Bool.not_not]

/-- **Saddles into the normal state, the normal component and a saddle** close a seam at the
position of the second corner, of the opposite sign. -/
theorem hasWeight_straight_slide
    (hsp : (stateSurface (isSeamPairing_crossingMate (ofThree M).seamPosition
      (insert M.crossingC (O.erase M.crossingA))
      ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position))
      (ofThree M).slideOuter).SpansFromBelow)
    (hN₀ : (stateSurface (isSeamPairing_crossingMate (ofThree M).seamPosition
      (insert M.crossingC (O.erase M.crossingA))
      ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position))
      (ofThree M).slideOuter).HasWeight
        (stateColour k (insert M.crossingC (O.erase M.crossingA)))
        (stateColour k' ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position))
        1 0) :
    ((((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O (insert M.crossingC O))
        (samePoint D)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingC O)
        (insert M.crossingC (O.erase M.crossingA))) (samePoint D))).stack
      (stateSurface (isSeamPairing_crossingMate (ofThree M).seamPosition
        (insert M.crossingC (O.erase M.crossingA))
        ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position))
        (ofThree M).slideOuter)).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _)
        ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position)
        ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
          (ofThree M).position)) (samePoint D'))).HasWeight (stateColour k O)
      (stateColour k' ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
        (ofThree M).position))
      (-fringeSign (k (inl (M.crossingA, 1)))) (-6) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hS, hN⟩ := straight_disoriented hc hA hO
  obtain ⟨-, hN', hS₂⟩ := straight_disoriented_image hc hA hO
  have hB : D'.isPositive ((ofThree M).position M.crossingB) = false :=
    (M.isPositive_position 1).trans hA
  have : IsEmpty (StateMark D O) := ⟨fun m => hO _ m.1.2⟩
  set p := (ofThree M).position
  have w₁ := hasWeight_saddle hk (B := O) (C := insert M.crossingC O) (c := M.crossingC) fun x => by
    simp [hO x, hS]
  have w₂ := hasWeight_saddle hk (B := insert M.crossingC O)
    (C := insert M.crossingC (O.erase M.crossingA)) (c := M.crossingA) fun x => by
      rw [hS, hN]
      by_cases e : x = M.crossingA <;> simp [e, hac]
  have w₄ := hasWeight_saddle hk'
    (B := (insert M.crossingC (O.erase M.crossingA)).image p)
    (C := (insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image p)
    (c := p M.crossingB) fun y => by
      obtain ⟨x, rfl⟩ := p.surjective y
      rw [hN', hS₂, p.injective.ne_iff]
      by_cases e : x = M.crossingB <;> simp [e, hbc]
  have sp₁ := (spansFromBelow_saddle (D := D) (B := O) (C := insert M.crossingC O)).stack
    (spansFromBelow_saddle (C := insert M.crossingC (O.erase M.crossingA)))
  have h := ((w₁.stack_crossings_of_forall isCapped_crossingMate w₂ sp₁.spans
    fun x hx => (hN x).2 (.inr ((hS x).1 hx))).stack_crossings_of_forall
      isCapped_crossingMate.stack hN₀ (sp₁.stack hsp).spans
      fun x hx => (isDisorientedAt_seamPosition_straight hc hA hO x).2 hx).stack_crossings_single
    isCapped_crossingMate.stack.stack w₄ ((sp₁.stack hsp).stack spansFromBelow_saddle).spans
    ((hN' _).2 (.inl rfl)) (fun e => hbc ((hS₂ _).1 e)) fun y hy hne => by
      obtain ⟨x, rfl⟩ := p.surjective y
      exact (hS₂ x).2 (((hN' x).1 hy).resolve_left fun e => hne (congrArg p e))
  rw [stateColour_eq hk'.toIsColoured (liesOn_markSlot _)] at h
  simp only [one_mul, mul_one, Int.reduceAdd, markSlot, hB, Bool.false_eq_true, if_false,
    cond_true] at h
  rw [show k' (inl (p M.crossingB, 1)) = _ from
    colour_slid_straight hk hk' hkk (isFramedPair_normal_straight hc hA hO)] at h
  refine (congrArg (fun v => HasWeight _ _ _ v _) ?_).mp h
  unfold fringeSign
  cases k (inl (M.crossingA, (1 : Fin 4))) <;> simp

end Canon.ClarkMorrisonWalker

end
