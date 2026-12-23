import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CyclicRows
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerCaps

/-!
# The normal component of a cyclic third move at the inner colours

In the normal state of a cyclic third move the marks are at two corners of the triangle, before
and after the slide, and its seams are caps between them. The strands of the sides run round the
triangle, so the inner colours colour both ends. Their true regions are four discs, one at each
seam, each closed up by an interval along the sides.

## Main results

* `ClarkMorrisonWalker.cyclic_forward_eq`;
* `ClarkMorrisonWalker.hasWeight_normal_cyclic`, `ClarkMorrisonWalker.spansFromBelow_normal_cyclic`;
* `ClarkMorrisonWalker.mate_normal_cyclic`, `ClarkMorrisonWalker.mate_normal_cyclic_image`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation DisorientedSurface
open Triangle (ofThree)

variable {D D' : LinkDiagram} {M : ReidemeisterThreeData D D'}
  (hc : D.isPositive M.crossingC = true) (hA : D.isPositive M.crossingA = true)
  {E : Finset (Fin D.numCrossings)} (hE : ∀ x, IsDisorientedAt D E x ↔ x = M.crossingB)

include hc hA hE

/-- The normal state and its image read as the last pair of the layer. -/
theorem isFramedPair_normal_cyclic :
    IsFramedPair D D' (insert M.crossingC E) ((insert M.crossingC E).image (ofThree M).position)
      M.threeFrame (Pair.ofMove 6) M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase
      (finCongr M.numCrossings_eq) M.slideEquiv := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  exact M.isFramedPair_slide rfl
    (by simp [ReidemeisterThreeData.cornerState, Pair.ofMove, hac, hbc, hAE, hBE])
    (by simp [ReidemeisterThreeData.slidCornerState, Pair.ofMove, hac, hbc, hAE, hBE])
    fun _ _ => Iff.rfl

/-- The strands of the sides run round the triangle. -/
theorem cyclic_forward_eq (k : Fin 3) : M.threeFrame.forward k = M.threeFrame.forward 0 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hP := isFramedPair_normal_cyclic hc hA hE
  have hN := (cyclic_disoriented hc hA hE).2.2.1
  refine (by decide +kernel : ∀ F : Frame, ¬F.IsDisoriented (Pair.ofMove 6) false 0 →
    F.IsDisoriented (Pair.ofMove 6) false 1 → F.IsDisoriented (Pair.ofMove 6) false 2 →
      ∀ k, F.forward k = F.forward 0) _ (fun e => ?_) ?_ ?_ k
  · exact ((hN _).1 ((hP.lower.isDisorientedAt_iff 0).2 e)).elim hab hac
  · exact (hP.lower.isDisorientedAt_iff 1).1 ((hN _).2 (.inl rfl))
  · exact (hP.lower.isDisorientedAt_iff 2).1 ((hN _).2 (.inr rfl))

omit hE in
/-- The seams before the slide are caps between the second and the third corner. -/
theorem normalMate_cyclic_inl {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {k : Fin 3} (hk : k ≠ 0)
    (h : IsDisorientedAt D B (M.corners₃ k)) (h' : IsDisorientedAt D B (M.corners₃ (-k)))
    (t : Bool) :
    (ofThree M).normalMate B B' (inl (⟨_, h⟩, t)) = inl (⟨_, h'⟩, !t) := by
  rw [Triangle.normalMate, if_pos (show (ofThree M).IsCyclic from ⟨hc, hA⟩)]
  have hsw : Equiv.swap (ofThree M).b (ofThree M).c (M.corners₃ k) = M.corners₃ (-k) := by
    fin_cases k
    exacts [absurd rfl hk, Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _]
  show (if _ then _ else _) = _
  rw [if_pos (by fin_cases k; exacts [absurd rfl hk, .inr (.inl rfl), .inr (.inr rfl)]),
    dif_pos (by rwa [hsw])]
  simp [hsw]

omit hc hA hE in
/-- The second and the third corner after the slide are the positions of the first and the third. -/
theorem slidCorners₃_one_two :
    M.slidCorners₃ 1 = (ofThree M).position M.crossingA ∧
      M.slidCorners₃ 2 = (ofThree M).position M.crossingC :=
  ⟨(M.slidCorners₃_apply 1).trans (by rw [Equiv.swap_apply_right]; rfl),
    (M.slidCorners₃_apply 2).trans
      (by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl)⟩

omit hE in
/-- The seams after the slide are caps between the second and the third corner. -/
theorem normalMate_cyclic_inr {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {k : Fin 3} (hk : k ≠ 0)
    (h : IsDisorientedAt D' B' (M.slidCorners₃ k))
    (h' : IsDisorientedAt D' B' (M.slidCorners₃ (-k))) (t : Bool) :
    (ofThree M).normalMate B B' (inr (⟨_, h⟩, t)) = inr (⟨_, h'⟩, !t) := by
  rw [Triangle.normalMate, if_pos (show (ofThree M).IsCyclic from ⟨hc, hA⟩)]
  have h₁ : M.slidCorners₃ 1 = (ofThree M).position (ofThree M).a := slidCorners₃_one_two.1
  have h₂ : M.slidCorners₃ 2 = (ofThree M).position (ofThree M).c := slidCorners₃_one_two.2
  have hsw : Equiv.swap ((ofThree M).position (ofThree M).a)
      ((ofThree M).position (ofThree M).c) (M.slidCorners₃ k) = M.slidCorners₃ (-k) := by
    rw [← h₁, ← h₂]
    fin_cases k
    exacts [absurd rfl hk, Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _]
  show (if _ then _ else _) = _
  rw [if_pos (by fin_cases k; exacts [absurd rfl hk, .inl h₁, .inr (.inr h₂)]),
    dif_pos (by rwa [hsw])]
  simp [hsw]

omit hE in
/-- The seam at the sink or the source of the second corner ends at the other mark of the third. -/
theorem mate_normal_cyclic (hB : IsDisorientedAt D (insert M.crossingC E) M.crossingB)
    (hC : IsDisorientedAt D (insert M.crossingC E) M.crossingC) (t : Bool) :
    (stateSurface ((ofThree M).isSeamPairing_normalMate (insert M.crossingC E)
        ((insert M.crossingC E).image (ofThree M).position)) (ofThree M).slideOuter).mate
        (inl (⟨M.crossingB, hB⟩, t)) =
      inl (⟨M.crossingC, hC⟩, !t) :=
  (mate_stateSurface _ _ _).trans (normalMate_cyclic_inl hc hA (k := 1) (by decide) hB hC t)

omit hE in
/-- The seam at the position of the first corner ends at that of the third. -/
theorem mate_normal_cyclic_image
    (hA' : IsDisorientedAt D' ((insert M.crossingC E).image (ofThree M).position)
      ((ofThree M).position M.crossingA))
    (hC' : IsDisorientedAt D' ((insert M.crossingC E).image (ofThree M).position)
      ((ofThree M).position M.crossingC)) (t : Bool) :
    (stateSurface ((ofThree M).isSeamPairing_normalMate (insert M.crossingC E)
        ((insert M.crossingC E).image (ofThree M).position)) (ofThree M).slideOuter).mate
        (inr (⟨(ofThree M).position M.crossingA, hA'⟩, t)) =
      inr (⟨(ofThree M).position M.crossingC, hC'⟩, !t) := by
  obtain ⟨h₁, h₂⟩ := slidCorners₃_one_two (M := M)
  revert hA' hC'
  rw [← h₁, ← h₂]
  exact fun hA' hC' => (mate_stateSurface _ _ _).trans
    (normalMate_cyclic_inr hc hA (k := 1) (by decide) hA' hC' t)

/-- The normal component is spanned from below. -/
theorem spansFromBelow_normal_cyclic :
    (stateSurface ((ofThree M).isSeamPairing_normalMate (insert M.crossingC E)
      ((insert M.crossingC E).image (ofThree M).position))
      (ofThree M).slideOuter).SpansFromBelow :=
  (isFramedPair_normal_cyclic hc hA hE).spansFromBelow _
    (M.slideOuter_iff (isFramedPair_normal_cyclic hc hA hE)) rfl (by decide) _

/-- **The normal component at the inner colours has true degree eight**: a disc of degree two at
each of the four seams. -/
theorem hasWeight_normal_cyclic :
    (stateSurface ((ofThree M).isSeamPairing_normalMate (insert M.crossingC E)
        ((insert M.crossingC E).image (ofThree M).position))
        (ofThree M).slideOuter).HasWeight
      (stateColour (innerColour M.threeFrame M.corners₃ M.triangleBase) (insert M.crossingC E))
      (stateColour (innerColour M.threeFrame M.slidCorners₃ M.slidBase)
        ((insert M.crossingC E).image (ofThree M).position)) 1 8 := by
  have hP := isFramedPair_normal_cyclic hc hA hE
  have hN := (cyclic_disoriented hc hA hE).2.2.1
  have hN' := (cyclic_disoriented_image hc hA hE).2.1
  refine hasWeight_stateSurface_innerCaps (j := 0) _ hP.lower hP.upper (cyclic_forward_eq hc hA hE)
    (by decide) (fun x hx => ?_) (fun x hx => ?_) (fun k hk h h' t => ?_) (fun k hk h h' t => ?_)
    fun z z' h => ?_
  · rcases (hN x).1 hx with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
  · obtain ⟨x, rfl⟩ := (ofThree M).position.surjective x
    rcases (hN' x).1 hx with rfl | rfl
    exacts [⟨1, slidCorners₃_one_two.1⟩, ⟨2, slidCorners₃_one_two.2⟩]
  · revert h'
    rw [show -(0 : Fin 3) - k = -k by simp]
    exact fun h' => normalMate_cyclic_inl hc hA hk h h' t
  · revert h'
    rw [show -(0 : Fin 3) - k = -k by simp]
    exact fun h' => normalMate_cyclic_inr hc hA hk h h' t
  · obtain ⟨P, hP', rfl, rfl⟩ := (M.slideOuter_iff hP z z').1 h
    exact ⟨innerColour_of_isJoinedPoint hP', hP.innerColour_map _ hP'⟩

end Canon.ClarkMorrisonWalker

end
