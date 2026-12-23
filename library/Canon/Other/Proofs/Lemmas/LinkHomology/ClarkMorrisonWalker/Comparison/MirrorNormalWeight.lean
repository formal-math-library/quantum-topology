import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerCaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorCyclicColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorStraightSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams

/-!
# The normal component of a cyclic move in the second configuration at the inner colours

The normalised component at the normal state of such a move, upside down, leads from the slid
diagram up to the first. Its seams are caps between two corners at both ends and the strands of
the sides run round the triangle, so at the inner colours it has true degree eight.

## Main results

* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.forward_eq`;
* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.hasWeight_normal`, `spansFromBelow_normal`;
* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.mate_normal_lower`, `mate_normal_upper`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.MirrorThird.IsCyclicStates

open BarNatan LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Sum DisorientedSurface
open Triangle (ofMirrorThree)

variable {D D' : LinkDiagram} {M : ReidemeisterThreeData D.mirror D'.mirror}
  {K W C N S O T : Finset (Fin D.numCrossings)} (hs : IsCyclicStates M K W C N S O T)

include hs

/-- The normal state and its image read as the first pair of the layer. -/
theorem isFramedPair_normal :
    IsFramedPair D D' N (N.image (ofMirrorThree M).position) M.mirrorThreeFrame (Pair.ofMove 3)
      M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃ M.mirrorSlidBase
      (ofMirrorThree M).position M.mirrorSlideEquiv := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  have hb : M.mirrorCorners₃ 0 ∈ N := by
    rw [hs.eqN, hs.eqW]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ha : M.mirrorCorners₃ 1 ∈ N := by
    rw [hs.eqN]
    exact Finset.mem_insert_self _ _
  have hc : M.mirrorCorners₃ 2 ∉ N := by
    show (ofMirrorThree M).c ∉ N
    simp [hs.eqN, hs.eqW, hac.symm, hbc.symm, hs.notMem.2.2]
  exact M.isFramedPair_mirror_slide rfl
    (by simp [ReidemeisterThreeData.mirrorCornerState, Pair.ofMove, ha, hb, hc])
    (by simp [ReidemeisterThreeData.mirrorSlidCornerState, Pair.ofMove, ha, hb, hc])
    fun _ _ => Iff.rfl

/-- The strands of the sides run round the triangle. -/
theorem forward_eq (k : Fin 3) : M.mirrorThreeFrame.forward k = M.mirrorThreeFrame.forward 0 := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  have hP := hs.isFramedPair_normal
  have hN := hs.disoriented.2.2.1
  refine (by decide +kernel : ∀ F : Frame, F.IsDisoriented (Pair.ofMove 3) false 0 →
    ¬F.IsDisoriented (Pair.ofMove 3) false 1 → F.IsDisoriented (Pair.ofMove 3) false 2 →
      ∀ k, F.forward k = F.forward 0) _ ?_ (fun e => ?_) ?_ k
  · exact (hP.lower.isDisorientedAt_iff 0).1 ((hN _).2 (.inl rfl))
  · exact ((hN _).1 ((hP.lower.isDisorientedAt_iff 1).2 e)).elim hab hac
  · exact (hP.lower.isDisorientedAt_iff 2).1 ((hN _).2 (.inr rfl))

/-- The seams are caps between the two disoriented corners before the slide. -/
theorem normalMate_inl {k : Fin 3} (hk : k ≠ 1)
    (h : IsDisorientedAt D N (M.mirrorCorners₃ k))
    (h' : IsDisorientedAt D N (M.mirrorCorners₃ (-1 - k))) (t : Bool) :
    (ofMirrorThree M).normalMate N (N.image (ofMirrorThree M).position) (inl (⟨_, h⟩, t)) =
      inl (⟨_, h'⟩, !t) := by
  rw [Triangle.normalMate, if_pos (show (ofMirrorThree M).IsCyclic from ⟨hs.negC, hs.negA⟩)]
  have hsw : Equiv.swap (ofMirrorThree M).b (ofMirrorThree M).c (M.mirrorCorners₃ k) =
      M.mirrorCorners₃ (-1 - k) := by
    fin_cases k
    exacts [Equiv.swap_apply_left _ _, absurd rfl hk, Equiv.swap_apply_right _ _]
  show (if _ then _ else _) = _
  rw [if_pos (by fin_cases k; exacts [.inr (.inl rfl), absurd rfl hk, .inr (.inr rfl)]),
    dif_pos (by rwa [hsw])]
  simp [hsw]

omit hs in
/-- The first and the last corner after the slide are the positions of the first and the last. -/
theorem mirrorSlidCorners₃_zero_two :
    M.mirrorSlidCorners₃ 0 = (ofMirrorThree M).position (ofMirrorThree M).a ∧
      M.mirrorSlidCorners₃ 2 = (ofMirrorThree M).position (ofMirrorThree M).c :=
  ⟨(M.mirrorSlidCorners₃_apply 0).trans (by rw [Equiv.swap_apply_left]; rfl),
    (M.mirrorSlidCorners₃_apply 2).trans
      (by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl)⟩

/-- The seams are caps between the two disoriented corners after the slide. -/
theorem normalMate_inr {k : Fin 3} (hk : k ≠ 1)
    (h : IsDisorientedAt D' (N.image (ofMirrorThree M).position) (M.mirrorSlidCorners₃ k))
    (h' : IsDisorientedAt D' (N.image (ofMirrorThree M).position)
      (M.mirrorSlidCorners₃ (-1 - k))) (t : Bool) :
    (ofMirrorThree M).normalMate N (N.image (ofMirrorThree M).position) (inr (⟨_, h⟩, t)) =
      inr (⟨_, h'⟩, !t) := by
  rw [Triangle.normalMate, if_pos (show (ofMirrorThree M).IsCyclic from ⟨hs.negC, hs.negA⟩)]
  obtain ⟨h₁, h₂⟩ := mirrorSlidCorners₃_zero_two (M := M)
  have hsw : Equiv.swap ((ofMirrorThree M).position (ofMirrorThree M).a)
      ((ofMirrorThree M).position (ofMirrorThree M).c) (M.mirrorSlidCorners₃ k) =
      M.mirrorSlidCorners₃ (-1 - k) := by
    rw [← h₁, ← h₂]
    fin_cases k
    exacts [Equiv.swap_apply_left _ _, absurd rfl hk, Equiv.swap_apply_right _ _]
  show (if _ then _ else _) = _
  rw [if_pos (by fin_cases k; exacts [.inl h₁, absurd rfl hk, .inr (.inr h₂)]),
    dif_pos (by rwa [hsw])]
  simp [hsw]

/-- **The normal component upside down has true degree eight at the inner colours.** -/
theorem hasWeight_normal :
    (stateSurface ((ofMirrorThree M).isSeamPairing_normalMate N
        (N.image (ofMirrorThree M).position)).swap
      fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap).HasWeight
      (stateColour (innerColour M.mirrorThreeFrame M.mirrorSlidCorners₃ M.mirrorSlidBase)
        (N.image (ofMirrorThree M).position))
      (stateColour (innerColour M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase) N) 1 8 := by
  have hP := hs.isFramedPair_normal
  have hN := hs.disoriented.2.2.1
  have hN' := hs.disoriented_image.2.1
  refine hasWeight_stateSurface_innerCaps (j := 1) _ hP.upper hP.lower hs.forward_eq (by decide)
    (fun x hx => ?_) (fun x hx => ?_)
    (fun k hk h h' t => congrArg Sum.swap (hs.normalMate_inr hk h h' t))
    (fun k hk h h' t => congrArg Sum.swap (hs.normalMate_inl hk h h' t))
    fun z z' h => ?_
  · obtain ⟨x, rfl⟩ := (ofMirrorThree M).position.surjective x
    rcases (hN' x).1 hx with rfl | rfl
    exacts [⟨0, mirrorSlidCorners₃_zero_two.1⟩, ⟨2, mirrorSlidCorners₃_zero_two.2⟩]
  · rcases (hN x).1 hx with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  · obtain ⟨P, hP', e, e'⟩ := (M.mirror_slideOuter_iff hP _ _).1 h
    obtain rfl := Sum.swap_leftInverse.injective (e.trans (Sum.swap_inr).symm)
    obtain rfl := Sum.swap_leftInverse.injective (e'.trans (Sum.swap_inl).symm)
    exact ⟨hP.innerColour_map _ hP', innerColour_of_isJoinedPoint hP'⟩

/-- The normal component upside down is spanned from below. -/
theorem spansFromBelow_normal :
    (stateSurface ((ofMirrorThree M).isSeamPairing_normalMate N
        (N.image (ofMirrorThree M).position)).swap
      fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap).SpansFromBelow :=
  hs.isFramedPair_normal.spansFromBelow_swap _
    (M.mirror_slideOuter_iff hs.isFramedPair_normal) (by decide) _

/-- The seam at the position of the last corner ends at that of the first. -/
theorem mate_normal_lower
    (h₁ : IsDisorientedAt D' (N.image (ofMirrorThree M).position)
      ((ofMirrorThree M).position (ofMirrorThree M).c))
    (h₂ : IsDisorientedAt D' (N.image (ofMirrorThree M).position)
      ((ofMirrorThree M).position (ofMirrorThree M).a)) (t : Bool) :
    (stateSurface ((ofMirrorThree M).isSeamPairing_normalMate N
        (N.image (ofMirrorThree M).position)).swap
      fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap).mate
        (inl (⟨(ofMirrorThree M).position (ofMirrorThree M).c, h₁⟩, t)) =
      inl (⟨(ofMirrorThree M).position (ofMirrorThree M).a, h₂⟩, !t) := by
  obtain ⟨e₀, e₂⟩ := mirrorSlidCorners₃_zero_two (M := M)
  revert h₁ h₂
  rw [← e₀, ← e₂]
  exact fun h₁ h₂ => (mate_stateSurface _ _ _).trans
    (congrArg Sum.swap (hs.normalMate_inr (k := 2) (by decide) h₁ h₂ t))

/-- The seam at the last corner ends at the second. -/
theorem mate_normal_upper (h₁ : IsDisorientedAt D N (ofMirrorThree M).c)
    (h₂ : IsDisorientedAt D N (ofMirrorThree M).b) (t : Bool) :
    (stateSurface ((ofMirrorThree M).isSeamPairing_normalMate N
        (N.image (ofMirrorThree M).position)).swap
      fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap).mate
        (inr (⟨(ofMirrorThree M).c, h₁⟩, t)) =
      inr (⟨(ofMirrorThree M).b, h₂⟩, !t) :=
  (mate_stateSurface _ _ _).trans
    (congrArg Sum.swap (hs.normalMate_inl (k := 2) (by decide) h₁ h₂ t))

end Canon.ClarkMorrisonWalker.MirrorThird.IsCyclicStates

end
