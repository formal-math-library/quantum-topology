import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorMoveFrame
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveSeams

/-!
# The local surfaces of a third move in the second configuration

If the mirror images of two diagrams differ by a third move, then the switched triangle and the
slid one are read by one frame, with the corners `b`, `a`, `c` run in the other sense. So the
entries of the inclusions of the common summand have surfaces with local seams.

## Main results

* `LinkHomology.ReidemeisterThreeData.isFramedPair_mirror_of_isStraight`,
  `exists_isFramedPair_mirror_of_inIsotopyLayer`;
* `LinkHomology.ReidemeisterThreeData.isMinimalSeamSurface_mirror_retract`,
  `isMinimalSeamSurface_mirror_slide`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open LinkHomology

/-- A map of the slots that commutes with the edges keeps the slots of sides. -/
theorem isSideSlot_map_iff {D D' : LinkDiagram}
    (e : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4)
    (he : ∀ x, D'.edge (e x) = e (D.edge x)) (l : List (Fin D.numCrossings × Fin 4))
    (z : Fin D.numCrossings × Fin 4) : IsSideSlot (l.map e) (e z) ↔ IsSideSlot l z := by
  simp [IsSideSlot, he]

end Canon.ClarkMorrisonWalker

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle ClarkMorrisonWalker
open Sum

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)

/-- The corners `b`, `a`, `c`, as crossings of the diagram. -/
abbrev mirrorCorners₃ : Fin 3 ↪ Fin D.numCrossings := M.mirrorCornerEmb

/-- The corners of the slid switched triangle, as crossings of the slid diagram. -/
abbrev mirrorSlidCorners₃ : Fin 3 ↪ Fin D'.numCrossings := M.mirrorSlidCornerEmb

/-- The frame of the switched triangle. -/
abbrev mirrorThreeFrame : Frame :=
  triangleFrame D (!M.clockwise) M.mirrorCorners₃ M.mirrorBase

/-- The slide of the slots of the switched diagrams. -/
def mirrorSlideEquiv : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
  (D.rotateSlots (mirrorShift D)).symm.trans (M.slideEquiv.trans (D'.rotateSlots (mirrorShift D')))

/-- The crossing in the place of a crossing after the slide of the switched diagrams. -/
abbrev mirrorPosition : Fin D.numCrossings ≃ Fin D'.numCrossings := finCongr M.numCrossings_eq

theorem mirror_cornerSlot (x : Slot) :
    cornerSlot (!M.clockwise) M.mirrorCorners₃ M.mirrorBase x =
      D.rotateSlots (mirrorShift D)
        (cornerSlot M.clockwise M.corners₃ M.triangleBase (reverse x)) :=
  inl_injective (M.mirror_cornerPlace x)

theorem edge_mirrorCornerSlot (x : Slot) (hx : ¬IsOut x) :
    D.edge (cornerSlot (!M.clockwise) M.mirrorCorners₃ M.mirrorBase x) =
      cornerSlot (!M.clockwise) M.mirrorCorners₃ M.mirrorBase (side x) :=
  inl_injective (M.isTriangleMove_mirror.slide.frame.edge_side x hx)

theorem edge_mirrorSlidCornerSlot (x : Slot) (hx : ¬IsOut x) :
    D'.edge (cornerSlot (!M.clockwise) M.mirrorSlidCorners₃ M.mirrorSlidBase x) =
      cornerSlot (!M.clockwise) M.mirrorSlidCorners₃ M.mirrorSlidBase (side x) :=
  inl_injective (M.isTriangleMove_mirror.slide.frame'.edge_side x hx)

theorem isPositive_mirrorSlidCorners₃ (k : Fin 3) :
    D'.isPositive (M.mirrorSlidCorners₃ k) = D.isPositive (M.mirrorCorners₃ k) :=
  Bool.not_inj (M.isPositive_slidCorners₃ (Equiv.swap 0 1 k))

theorem mirrorSlidBase_eq (k : Fin 3) : M.mirrorSlidBase k = M.mirrorBase k + 2 := by
  have h : mirrorShift D' (M.mirrorSlidCorners₃ k) = mirrorShift D (M.mirrorCorners₃ k) := by
    rw [mirrorShift, mirrorShift, M.isPositive_mirrorSlidCorners₃]
  exact (congrArg (M.slidBase (Equiv.swap 0 1 k) + ·) h).trans (add_right_comm _ _ _)

theorem mirrorBase_parity :
    (M.mirrorBase 0 : ℕ) % 2 = 0 ∧ (M.mirrorBase 1 : ℕ) % 2 = 1 ∧ (M.mirrorBase 2 : ℕ) % 2 = 1 :=
  ⟨M.isTriangleMove_mirror.first.1, M.isTriangleMove_mirror.second.1, M.mirrorBase_two⟩

/-- How a state reads at the switched triangle. -/
def mirrorCornerState (B : Finset (Fin D.numCrossings)) : Fin 3 → Bool :=
  corners (!decide (M.mirrorCorners₃ 2 ∈ B))
    (decide (M.mirrorCorners₃ 0 ∈ B), decide (M.mirrorCorners₃ 1 ∈ B))

/-- How the image of a state reads at the slid switched triangle. -/
def mirrorSlidCornerState (C : Finset (Fin D.numCrossings)) : Fin 3 → Bool :=
  corners (!decide (M.mirrorCorners₃ 2 ∈ C))
    (decide (M.mirrorCorners₃ 1 ∈ C), decide (M.mirrorCorners₃ 0 ∈ C))

theorem mirrorCornerState_iff (B : Finset (Fin D.numCrossings)) (k : Fin 3) :
    M.mirrorCornerState B k = true ↔
      (M.mirrorCorners₃ k ∈ B ↔ (M.mirrorBase k : ℕ) % 2 = 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := M.mirrorBase_parity
  fin_cases k <;> simp [mirrorCornerState, h₀, h₁, h₂]

theorem mirrorSlidCorners₃_apply (k : Fin 3) :
    M.mirrorSlidCorners₃ k = M.mirrorPosition (M.mirrorCorners₃ (Equiv.swap 0 1 k)) :=
  M.slidCorners₃_apply (Equiv.swap 0 1 k) |>.trans rfl

theorem mirrorSlidCornerState_iff (C : Finset (Fin D.numCrossings)) (k : Fin 3) :
    M.mirrorSlidCornerState C k = true ↔
      (M.mirrorSlidCorners₃ k ∈ C.image M.mirrorPosition ↔
        (M.mirrorSlidBase k : ℕ) % 2 = 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := M.mirrorBase_parity
  have h : ∀ b : Fin 4, ((b + 2 : Fin 4) : ℕ) % 2 = (b : ℕ) % 2 := by decide
  rw [M.mirrorSlidCorners₃_apply, M.mirrorPosition.injective.mem_finset_image,
    M.mirrorSlidBase_eq, h]
  fin_cases k <;>
    simp [mirrorSlidCornerState, h₀, h₁, h₂, Equiv.swap_apply_def]

theorem exists_mirrorSlidCorners₃_eq_iff (c : Fin D.numCrossings) :
    (∃ k, M.mirrorSlidCorners₃ k = M.mirrorPosition c) ↔ ∃ k, M.mirrorCorners₃ k = c := by
  simp only [M.mirrorSlidCorners₃_apply, M.mirrorPosition.injective.eq_iff]
  exact (Equiv.swap (0 : Fin 3) 1).exists_congr_left.trans (by simp)

theorem isPositive_mirror_of_forall_ne {c : Fin D.numCrossings}
    (hc : ∀ k, M.mirrorCorners₃ k ≠ c) :
    D'.isPositive (M.mirrorPosition c) = D.isPositive c :=
  Bool.not_inj (M.isPositive_of_forall_ne fun k h => hc (Equiv.swap 0 1 k)
    ((congrArg M.corner (Equiv.swap_apply_self 0 1 k)).trans h))

theorem mirrorSlideEquiv_of_not {c : Fin D.numCrossings} (r : Fin 4)
    (hc : ∀ k, M.mirrorCorners₃ k ≠ c) : M.mirrorSlideEquiv (c, r) = (M.mirrorPosition c, r) := by
  have hne : ∀ j, M.corner j ≠ c := fun j h =>
    hc (Equiv.swap 0 1 j) ((congrArg M.corner (Equiv.swap_apply_self 0 1 j)).trans h)
  exact inl_injective (M.isTriangleMove_mirror.slide.map_outer (inl (⟨c, hne⟩, r)))

variable {B A C : Finset (Fin D.numCrossings)} {i : Fin 7}

/-- The switched triangle in two states that agree off it. -/
theorem isFramedPair_mirror_retract (hi : (Pair.ofMove i).slid = false)
    (hB : (Pair.ofMove i).lower = M.mirrorCornerState B)
    (hA : (Pair.ofMove i).upper = M.mirrorCornerState A)
    (hout : ∀ c, (∀ k, M.mirrorCorners₃ k ≠ c) → (c ∈ A ↔ c ∈ B)) :
    IsFramedPair D D B A M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorCorners₃ M.mirrorBase (Equiv.refl _) (Equiv.refl _) where
  lower := isFramedEnd_triangleFrame (by simp) M.edge_mirrorCornerSlot fun k => by
    rw [Pair.state, hB]; exact M.mirrorCornerState_iff B k
  upper := isFramedEnd_triangleFrame (by simp [hi]) M.edge_mirrorCornerSlot fun k => by
    rw [Pair.state, hA]; exact M.mirrorCornerState_iff A k
  corner_iff _ := Iff.rfl
  map_edge _ := rfl
  map_corner x := by simp [Pair.across, hi]
  map_outer _ _ _ := rfl
  isPositive_eq _ _ := rfl
  isDisorientedAt_iff c hc := by simp [IsDisorientedAt, hout c hc]

/-- The switched triangle and the slid one in states that agree off them. -/
theorem isFramedPair_mirror_slide (hi : (Pair.ofMove i).slid = true)
    (hB : (Pair.ofMove i).lower = M.mirrorCornerState B)
    (hC : (Pair.ofMove i).upper = M.mirrorSlidCornerState C)
    (hout : ∀ c, (∀ k, M.mirrorCorners₃ k ≠ c) → (c ∈ C ↔ c ∈ B)) :
    IsFramedPair D D' B (C.image M.mirrorPosition) M.mirrorThreeFrame (Pair.ofMove i)
      M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition
      M.mirrorSlideEquiv where
  lower := isFramedEnd_triangleFrame (by simp) M.edge_mirrorCornerSlot fun k => by
    rw [Pair.state, hB]; exact M.mirrorCornerState_iff B k
  upper := isFramedEnd_slid hi M.mirrorSlidBase_eq M.isPositive_mirrorSlidCorners₃
    M.edge_mirrorCornerSlot M.edge_mirrorSlidCornerSlot fun k => by
      rw [hC]; exact M.mirrorSlidCornerState_iff C k
  corner_iff := M.exists_mirrorSlidCorners₃_eq_iff
  map_edge x := inl_injective (M.isTriangleMove_mirror.slide.map_edge (inl x))
  map_corner x := by
    rw [Pair.across, if_pos hi]
    exact inl_injective (M.isTriangleMove_mirror.slide.map_corner x)
  map_outer _ r hc := M.mirrorSlideEquiv_of_not r hc
  isPositive_eq _ hc := M.isPositive_mirror_of_forall_ne hc
  isDisorientedAt_iff c hc := by
    simp only [IsDisorientedAt, M.isPositive_mirror_of_forall_ne hc,
      M.mirrorPosition.injective.mem_finset_image, hout c hc]

/-- The sides of the switched triangle, as slots. -/
theorem isSideSlot_mirror_oldSides_iff (z : Fin D.numCrossings × Fin 4) :
    IsSideSlot (ReidemeisterMove.mirrorThree M).oldSides z ↔
      ∃ x, ¬IsOut x ∧ cornerSlot (!M.clockwise) M.mirrorCorners₃ M.mirrorBase x = z := by
  obtain ⟨z, rfl⟩ := (D.rotateSlots (mirrorShift D)).surjective z
  refine ((isSideSlot_map_iff (D := D.mirror) (D' := D) (D.rotateSlots (mirrorShift D))
    (fun x => inl_injective (edge_mirrorPlace D (inl x))) _ z).trans
    (M.isSideSlot_oldSides_iff z)).trans ?_
  simp only [mirror_cornerSlot, (D.rotateSlots (mirrorShift D)).injective.eq_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨reverse x, mt (isOut_reverse x).1 hx,
      congrArg _ ((by decide : ∀ x, reverse (reverse x) = x) x)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨reverse x, mt (isOut_reverse x).1 hx, rfl⟩

theorem isOuterPoint_mirror_oldSides_iff (P : MarkedPoint D.toUnorientedDiagram) :
    IsOuterPoint (ReidemeisterMove.mirrorThree M).oldSides P ↔
      IsJoinedPoint false M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase P := by
  rcases P with z | k
  · simp only [IsOuterPoint, M.isSideSlot_mirror_oldSides_iff, IsJoinedPoint, Bool.false_eq_true,
      false_or, not_exists, not_and, ne_eq, Sum.inl.injEq]
    exact forall₂_congr fun x _ => not_congr eq_comm
  · simp [IsOuterPoint, IsJoinedPoint]

theorem mem_mirror_corners_iff (c : Fin D.numCrossings) :
    c ∈ (ClarkMorrisonWalker.Triangle.ofMirrorThree M).corners ↔
      ∃ k, M.mirrorCorners₃ k = c :=
  (M.mem_corners_iff c).trans
    ((Equiv.swap (0 : Fin 3) 1).exists_congr_left.trans (by simp; rfl))

theorem mirror_keepOuter_iff
    (hP : IsFramedPair D D B A M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorCorners₃ M.mirrorBase (Equiv.refl _) (Equiv.refl _)) (z z' : EndPoint D D) :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).keepOuter z z' ↔
      hP.joinedPoints (Equiv.refl _) false z z' := by
  simp [ClarkMorrisonWalker.Triangle.keepOuter, IsFramedPair.joinedPoints,
    ← M.isOuterPoint_mirror_oldSides_iff, ClarkMorrisonWalker.Triangle.ofMirrorThree,
    ClarkMorrisonWalker.Triangle.sides]

/-- The switched slide carries slots and free circles along. -/
theorem mirror_slide_eq (P : MarkedPoint D.toUnorientedDiagram) :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).slide P =
      Sum.map M.mirrorSlideEquiv (finCongr M.numFreeCircles_eq) P := by
  rcases P with x | k
  · exact congrArg (mirrorPoint D') (M.slidPoint_inl _)
  · rfl

theorem mirror_slideOuter_iff {B' : Finset (Fin D'.numCrossings)}
    (hP : IsFramedPair D D' B B' M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition M.mirrorSlideEquiv)
    (z z' : EndPoint D D') :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).slideOuter z z' ↔
      hP.joinedPoints (finCongr M.numFreeCircles_eq) false z z' := by
  simp only [ClarkMorrisonWalker.Triangle.slideOuter, M.mirror_slide_eq]
  simp [IsFramedPair.joinedPoints, ← M.isOuterPoint_mirror_oldSides_iff,
    ClarkMorrisonWalker.Triangle.ofMirrorThree, ClarkMorrisonWalker.Triangle.sides]
  rfl

/-- The seams of a pair of states of the switched triangle make an allowed surface. -/
theorem isMinimalSeamSurface_mirror_retract
    (hP : IsFramedPair D D B A M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorCorners₃ M.mirrorBase (Equiv.refl _) (Equiv.refl _)) :
    IsMinimalSeamSurface id (ClarkMorrisonWalker.Triangle.ofMirrorThree M).corners
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).keepOuter B A
      (stateSurface (hP.isSeamPairing_liftMate (M.mirrorThreeFrame.isMarkPairing_mate i))
        (ClarkMorrisonWalker.Triangle.ofMirrorThree M).keepOuter) :=
  hP.isMinimalSeamSurface (Equiv.refl _) (M.mirror_keepOuter_iff hP) M.mem_mirror_corners_iff

/-- The seams of a pair of states of the two switched triangles make an allowed surface. -/
theorem isMinimalSeamSurface_mirror_slide {B' : Finset (Fin D'.numCrossings)}
    (hP : IsFramedPair D D' B B' M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition M.mirrorSlideEquiv) :
    IsMinimalSeamSurface (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).corners
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).slideOuter B B'
      (stateSurface (hP.isSeamPairing_liftMate (M.mirrorThreeFrame.isMarkPairing_mate i))
        (ClarkMorrisonWalker.Triangle.ofMirrorThree M).slideOuter) :=
  hP.isMinimalSeamSurface (finCongr M.numFreeCircles_eq) (M.mirror_slideOuter_iff hP)
    M.mem_mirror_corners_iff

theorem mirror_isStraight_iff (B : Finset (Fin D.numCrossings)) :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight B ↔
      M.mirrorCornerState B = corners false (true, false) := by
  have h : ∀ a b c : Bool, corners (!c) (b, a) = corners false (true, false) ↔
      c = true ∧ a = false ∧ b = true := by decide
  rw [mirrorCornerState, h]
  rfl

variable {M}

/-- The straight entries of the inclusions read as pairs of local states of a move. -/
theorem isFramedPair_mirror_of_isStraight
    (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight B) :
    IsFramedPair D D B ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle B)
        M.mirrorThreeFrame (Pair.ofMove 0) M.mirrorCorners₃ M.mirrorBase M.mirrorCorners₃
        M.mirrorBase (Equiv.refl _) (Equiv.refl _) ∧
      IsFramedPair D D' B (B.image M.mirrorPosition) M.mirrorThreeFrame (Pair.ofMove 1)
        M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition
        M.mirrorSlideEquiv ∧
      IsFramedPair D D' B
        (((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle B).image M.mirrorPosition)
        M.mirrorThreeFrame (Pair.ofMove 2) M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃
        M.mirrorSlidBase M.mirrorPosition M.mirrorSlideEquiv := by
  have hB := (M.mirror_isStraight_iff B).1 h
  obtain ⟨hc, ha, hb⟩ := h
  replace hc : M.mirrorCorners₃ 2 ∈ B := of_decide_eq_true hc
  replace ha : M.mirrorCorners₃ 1 ∉ B := of_decide_eq_false ha
  replace hb : M.mirrorCorners₃ 0 ∈ B := of_decide_eq_true hb
  set A := (ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle B
  have hmem : ∀ x, x ∈ A ↔ ¬((x ∈ B) ↔
      (x = M.mirrorCorners₃ 1 ∨ x = M.mirrorCorners₃ 0)) := fun x => by
    show x ∈ symmDiff B {M.mirrorCorners₃ 1, M.mirrorCorners₃ 0} ↔ _
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hA : M.mirrorCorners₃ 1 ∈ A ∧ M.mirrorCorners₃ 0 ∉ A ∧ M.mirrorCorners₃ 2 ∈ A := by
    simp [hmem, ha, hb, hc]
  have hout : ∀ c, (∀ k, M.mirrorCorners₃ k ≠ c) → (c ∈ A ↔ c ∈ B) := fun c hk => by
    rw [hmem]
    simp [(hk 1).symm, (hk 0).symm]
  refine ⟨M.isFramedPair_mirror_retract rfl hB.symm ?_ hout,
    M.isFramedPair_mirror_slide rfl hB.symm ?_ fun _ _ => Iff.rfl,
    M.isFramedPair_mirror_slide rfl hB.symm ?_ hout⟩
  · simp [mirrorCornerState, Pair.ofMove, hA.1, hA.2.1, hA.2.2]
  · simp [mirrorSlidCornerState, Pair.ofMove, ha, hb, hc]
  · simp [mirrorSlidCornerState, Pair.ofMove, hA.1, hA.2.1, hA.2.2]

/-- A state of the isotopy layer and its image read as one of the pairs of the layer. -/
theorem exists_isFramedPair_mirror_of_inIsotopyLayer
    (h : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InIsotopyLayer B) :
    ∃ i, IsFramedPair D D' B (B.image M.mirrorPosition) M.mirrorThreeFrame (Pair.ofMove i)
      M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition
      M.mirrorSlideEquiv := by
  replace h : M.mirrorCorners₃ 2 ∉ B := of_decide_eq_false h
  have key : ∀ a b : Bool, ∃ i : Fin 7, (Pair.ofMove i).slid = true ∧
      (Pair.ofMove i).lower = corners true (b, a) ∧
      (Pair.ofMove i).upper = corners true (a, b) := by decide
  obtain ⟨i, hi, hlo, hup⟩ := key (decide (M.mirrorCorners₃ 1 ∈ B))
      (decide (M.mirrorCorners₃ 0 ∈ B))
  refine ⟨i, M.isFramedPair_mirror_slide hi (hlo.trans ?_) (hup.trans ?_) fun _ _ => Iff.rfl⟩ <;>
    simp [mirrorCornerState, mirrorSlidCornerState, h]

end Canon.LinkHomology.ReidemeisterThreeData
