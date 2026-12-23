import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveFrame
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleParts
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleSeams

/-!
# The local surfaces of a third move in the first configuration

The triangle of a third move and the slid one are read by one frame. So the step of the retract
from a straight state and the components from states of the common summand to the slid diagram
have surfaces with local seams.

## Main results

* `LinkHomology.ReidemeisterThreeData.isFramedPair_retract`, `isFramedPair_slide`;
* `LinkHomology.ReidemeisterThreeData.isMinimalSeamSurface_retract`, `isMinimalSeamSurface_slide`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle ClarkMorrisonWalker
open Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The corners, as crossings of the diagram. -/
abbrev corners₃ : Fin 3 ↪ Fin D.numCrossings := M.cornerEmb

/-- The corners of the slid triangle, as crossings of the slid diagram. -/
abbrev slidCorners₃ : Fin 3 ↪ Fin D'.numCrossings := M.slidCornerEmb

/-- The frame of the triangle of the move. -/
abbrev threeFrame : Frame := triangleFrame D M.clockwise M.corners₃ M.triangleBase

/-- How a state reads at the triangle. -/
def cornerState (B : Finset (Fin D.numCrossings)) : Fin 3 → Bool :=
  corners (decide (M.crossingC ∈ B)) (decide (M.crossingA ∈ B), decide (M.crossingB ∈ B))

/-- How the image of a state reads at the slid triangle. -/
def slidCornerState (C : Finset (Fin D.numCrossings)) : Fin 3 → Bool :=
  corners (decide (M.crossingC ∈ C)) (decide (M.crossingB ∈ C), decide (M.crossingA ∈ C))

theorem triangleBase_parity :
    (M.triangleBase 0 : ℕ) % 2 = 0 ∧ (M.triangleBase 1 : ℕ) % 2 = 1 ∧
      (M.triangleBase 2 : ℕ) % 2 = 0 :=
  ⟨M.isTriangleMove.first.1, M.isTriangleMove.second.1, M.triangleBase_two⟩

theorem cornerState_iff (B : Finset (Fin D.numCrossings)) (k : Fin 3) :
    M.cornerState B k = true ↔ (M.corners₃ k ∈ B ↔ (M.triangleBase k : ℕ) % 2 = 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := M.triangleBase_parity
  have hk : ∀ j, M.corners₃ j = M.corner j := fun _ => rfl
  fin_cases k <;>
    simp [cornerState, hk, h₀, h₁, h₂, corner, crossingA, crossingB, crossingC] <;>
    first | exact decide_eq_true_iff | exact decide_eq_false_iff_not

theorem slidCorners₃_apply (k : Fin 3) :
    M.slidCorners₃ k = finCongr M.numCrossings_eq (M.corner (Equiv.swap 0 1 k)) :=
  congrArg (finCongr M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 k)

theorem slidCornerState_iff (C : Finset (Fin D.numCrossings)) (k : Fin 3) :
    M.slidCornerState C k = true ↔
      (M.slidCorners₃ k ∈ C.image (finCongr M.numCrossings_eq) ↔
        (M.slidBase k : ℕ) % 2 = 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := M.triangleBase_parity
  have h : ∀ b : Fin 4, ((b + 2 : Fin 4) : ℕ) % 2 = (b : ℕ) % 2 := by decide
  rw [M.slidCorners₃_apply, (finCongr M.numCrossings_eq).injective.mem_finset_image]
  fin_cases k <;>
    simp [slidCornerState, slidBase, h, h₀, h₁, h₂, corner, crossingA, crossingB, crossingC,
      Equiv.swap_apply_def] <;>
    first | exact decide_eq_true_iff | exact decide_eq_false_iff_not

theorem edge_cornerSlot (x : Slot) (hx : ¬IsOut x) :
    D.edge (cornerSlot M.clockwise M.corners₃ M.triangleBase x) =
      cornerSlot M.clockwise M.corners₃ M.triangleBase (side x) :=
  inl_injective (M.isTriangleMove.slide.frame.edge_side x hx)

theorem edge_slidCornerSlot (x : Slot) (hx : ¬IsOut x) :
    D'.edge (cornerSlot M.clockwise M.slidCorners₃ M.slidBase x) =
      cornerSlot M.clockwise M.slidCorners₃ M.slidBase (side x) :=
  inl_injective (M.isTriangleMove.slide.frame'.edge_side x hx)

theorem isPositive_slidCorners₃ (k : Fin 3) :
    D'.isPositive (M.slidCorners₃ k) = D.isPositive (M.corners₃ k) :=
  M.isPositive_eq (M.corners₃ k)

theorem exists_slidCorners₃_eq_iff (c : Fin D.numCrossings) :
    (∃ k, M.slidCorners₃ k = finCongr M.numCrossings_eq c) ↔ ∃ k, M.corners₃ k = c := by
  simp only [slidCorners₃_apply, (finCongr M.numCrossings_eq).injective.eq_iff]
  exact (Equiv.swap (0 : Fin 3) 1).exists_congr_left.trans (by simp; rfl)

theorem isPositive_of_forall_ne {c : Fin D.numCrossings} (hc : ∀ k, M.corners₃ k ≠ c) :
    D'.isPositive (finCongr M.numCrossings_eq c) = D.isPositive c := by
  have h := M.isPositive_eq c
  rwa [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1) c = c from
    Equiv.swap_apply_of_ne_of_ne (fun h => hc 0 h.symm) (fun h => hc 1 h.symm)] at h

variable {B A C : Finset (Fin D.numCrossings)} {i : Fin 7}

/-- The triangle in two states that agree off it. -/
theorem isFramedPair_retract (hi : (Pair.ofMove i).slid = false)
    (hB : (Pair.ofMove i).lower = M.cornerState B) (hA : (Pair.ofMove i).upper = M.cornerState A)
    (hout : ∀ c, (∀ k, M.corners₃ k ≠ c) → (c ∈ A ↔ c ∈ B)) :
    IsFramedPair D D B A M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase M.corners₃
      M.triangleBase (Equiv.refl _) (Equiv.refl _) where
  lower := isFramedEnd_triangleFrame (by simp) M.edge_cornerSlot fun k => by
    rw [Pair.state, hB]; exact M.cornerState_iff B k
  upper := isFramedEnd_triangleFrame (by simp [hi]) M.edge_cornerSlot fun k => by
    rw [Pair.state, hA]; exact M.cornerState_iff A k
  corner_iff _ := Iff.rfl
  map_edge _ := rfl
  map_corner x := by simp [Pair.across, hi]
  map_outer _ _ _ := rfl
  isPositive_eq _ _ := rfl
  isDisorientedAt_iff c hc := by simp [IsDisorientedAt, hout c hc]

/-- The triangle and the slid one in states that agree off them. -/
theorem isFramedPair_slide (hi : (Pair.ofMove i).slid = true)
    (hB : (Pair.ofMove i).lower = M.cornerState B)
    (hC : (Pair.ofMove i).upper = M.slidCornerState C)
    (hout : ∀ c, (∀ k, M.corners₃ k ≠ c) → (c ∈ C ↔ c ∈ B)) :
    IsFramedPair D D' B (C.image (finCongr M.numCrossings_eq)) M.threeFrame (Pair.ofMove i)
      M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq)
      M.slideEquiv where
  lower := isFramedEnd_triangleFrame (by simp) M.edge_cornerSlot fun k => by
    rw [Pair.state, hB]; exact M.cornerState_iff B k
  upper := isFramedEnd_slid hi (fun _ => rfl) M.isPositive_slidCorners₃ M.edge_cornerSlot
    M.edge_slidCornerSlot fun k => by
      rw [hC]; exact M.slidCornerState_iff C k
  corner_iff := M.exists_slidCorners₃_eq_iff
  map_edge x := (M.edge_slideEquiv x).symm
  map_corner x := by
    rw [Pair.across, if_pos hi]
    exact inl_injective (M.isTriangleMove.slide.map_corner x)
  map_outer c r hc := M.slideEquiv_of_not (x := (c, r)) hc
  isPositive_eq c hc := M.isPositive_of_forall_ne hc
  isDisorientedAt_iff c hc := by
    simp only [IsDisorientedAt, M.isPositive_of_forall_ne hc,
      (finCongr M.numCrossings_eq).injective.mem_finset_image, hout c hc]

/-- The sides of the triangle, as slots. -/
theorem isSideSlot_oldSides_iff (z : Fin D.numCrossings × Fin 4) :
    IsSideSlot (ReidemeisterMove.three M).oldSides z ↔
      ∃ x, ¬IsOut x ∧ cornerSlot M.clockwise M.corners₃ M.triangleBase x = z := by
  have hlist : (ReidemeisterMove.three M).oldSides = (List.finRange 3).map fun k =>
      cornerSlot M.clockwise M.corners₃ M.triangleBase (k, 1) := by
    have h : ∀ s t u : Fin 4,
        let ε := decide ((s : ℕ) % 2 = 0)
        let b : Fin 3 → Fin 4 :=
          if (s : ℕ) % 2 = 0 then ![s, t + 3, u + 3] else ![s + 3, t, u]
        b 0 + orientSlot ε 1 = s ∧ b 1 + orientSlot ε 1 = t + cornerTurn s ∧
          b 2 + orientSlot ε 1 = u + cornerTurn s := by decide
    obtain ⟨h₀, h₁, h₂⟩ := h M.s M.t M.u
    show _ = [cornerSlot M.clockwise M.corners₃ M.triangleBase (0, 1),
      cornerSlot M.clockwise M.corners₃ M.triangleBase (1, 1),
      cornerSlot M.clockwise M.corners₃ M.triangleBase (2, 1)]
    rw [show cornerSlot M.clockwise M.corners₃ M.triangleBase (0, 1) = (M.crossingA, M.s) from
        Prod.ext rfl h₀,
      show cornerSlot M.clockwise M.corners₃ M.triangleBase (1, 1) =
        (M.crossingB, M.t + cornerTurn M.s) from Prod.ext rfl h₁,
      show cornerSlot M.clockwise M.corners₃ M.triangleBase (2, 1) =
        (M.crossingC, M.u + cornerTurn M.s) from Prod.ext rfl h₂]
    rfl
  have hin : ∀ k : Fin 3, ¬IsOut (k, (1 : Fin 4)) := by decide
  simp only [IsSideSlot, hlist, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
    · exact ⟨(k, 1), hin k, rfl⟩
    · refine ⟨side (k, 1), mt isOut_side.1 (hin k), ?_⟩
      rw [← M.edge_cornerSlot _ (hin k), hk, D.edge_edge]
  · rintro ⟨x, hx, rfl⟩
    rcases (by revert hx; revert x; decide : x.2 = 1 ∨ (side x).2 = 1) with h | h
    · exact .inl ⟨x.1, by rw [← h]⟩
    · refine .inr ⟨(side x).1, ?_⟩
      rw [M.edge_cornerSlot x hx, ← h]

theorem isOuterPoint_oldSides_iff (P : MarkedPoint D.toUnorientedDiagram) :
    IsOuterPoint (ReidemeisterMove.three M).oldSides P ↔
      IsJoinedPoint false M.threeFrame M.corners₃ M.triangleBase P := by
  rcases P with z | k
  · simp only [IsOuterPoint, M.isSideSlot_oldSides_iff, IsJoinedPoint, Bool.false_eq_true,
      false_or, not_exists, not_and, ne_eq, Sum.inl.injEq]
    exact forall₂_congr fun x _ => not_congr eq_comm
  · simp [IsOuterPoint, IsJoinedPoint]

theorem mem_corners_iff (c : Fin D.numCrossings) :
    c ∈ (ClarkMorrisonWalker.Triangle.ofThree M).corners ↔ ∃ k, M.corners₃ k = c := by
  simp [ClarkMorrisonWalker.Triangle.corners, ClarkMorrisonWalker.Triangle.ofThree,
    ClarkMorrisonWalker.Triangle.a, ClarkMorrisonWalker.Triangle.b,
    ClarkMorrisonWalker.Triangle.c, Fin.exists_fin_succ, corners₃, cornerEmb, crossingA, crossingB,
    crossingC, eq_comm]
  rfl

theorem keepOuter_iff
    (hP : IsFramedPair D D B A M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase M.corners₃
      M.triangleBase (Equiv.refl _) (Equiv.refl _)) (z z' : EndPoint D D) :
    (ClarkMorrisonWalker.Triangle.ofThree M).keepOuter z z' ↔
      hP.joinedPoints (Equiv.refl _) false z z' := by
  simp [ClarkMorrisonWalker.Triangle.keepOuter, IsFramedPair.joinedPoints,
    ← M.isOuterPoint_oldSides_iff, ClarkMorrisonWalker.Triangle.ofThree,
    ClarkMorrisonWalker.Triangle.sides]

theorem slideOuter_iff {B' : Finset (Fin D'.numCrossings)}
    (hP : IsFramedPair D D' B B' M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase
      M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq) M.slideEquiv) (z : EndPoint D D')
    (z' : EndPoint D D') :
    (ClarkMorrisonWalker.Triangle.ofThree M).slideOuter z z' ↔
      hP.joinedPoints (finCongr M.numFreeCircles_eq) false z z' := by
  have hslide : ∀ P, M.slidPoint P =
      Sum.map M.slideEquiv (finCongr M.numFreeCircles_eq) P := by
    rintro (x | k)
    · exact M.slidPoint_inl x
    · rfl
  simp [ClarkMorrisonWalker.Triangle.slideOuter, IsFramedPair.joinedPoints,
    ← M.isOuterPoint_oldSides_iff, ClarkMorrisonWalker.Triangle.ofThree,
    ClarkMorrisonWalker.Triangle.sides, ClarkMorrisonWalker.Triangle.slide, hslide]

/-- The seams of a pair of states of the triangle make an allowed surface. -/
theorem isMinimalSeamSurface_retract
    (hP : IsFramedPair D D B A M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase M.corners₃
      M.triangleBase (Equiv.refl _) (Equiv.refl _)) :
    IsMinimalSeamSurface id (ClarkMorrisonWalker.Triangle.ofThree M).corners
      (ClarkMorrisonWalker.Triangle.ofThree M).keepOuter B A
      (stateSurface (hP.isSeamPairing_liftMate (M.threeFrame.isMarkPairing_mate i))
        (ClarkMorrisonWalker.Triangle.ofThree M).keepOuter) :=
  hP.isMinimalSeamSurface (Equiv.refl _) (M.keepOuter_iff hP) M.mem_corners_iff

/-- The seams of a pair of states of the two triangles make an allowed surface. -/
theorem isMinimalSeamSurface_slide {B' : Finset (Fin D'.numCrossings)}
    (hP : IsFramedPair D D' B B' M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase
      M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq) M.slideEquiv) :
    IsMinimalSeamSurface (ClarkMorrisonWalker.Triangle.ofThree M).position
      (ClarkMorrisonWalker.Triangle.ofThree M).corners
      (ClarkMorrisonWalker.Triangle.ofThree M).slideOuter B B'
      (stateSurface (hP.isSeamPairing_liftMate (M.threeFrame.isMarkPairing_mate i))
        (ClarkMorrisonWalker.Triangle.ofThree M).slideOuter) :=
  hP.isMinimalSeamSurface (finCongr M.numFreeCircles_eq) (M.slideOuter_iff hP) M.mem_corners_iff

theorem isStraight_iff (B : Finset (Fin D.numCrossings)) :
    (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B ↔
      M.cornerState B = corners false (true, false) := by
  have h : ∀ a b c : Bool, corners c (a, b) = corners false (true, false) ↔
      c = false ∧ a = true ∧ b = false := by decide
  rw [cornerState, h]
  rfl

variable {M}

/-- The straight entries of the inclusions read as pairs of local states of a move. -/
theorem isFramedPair_of_isStraight (h : (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B) :
    IsFramedPair D D B ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B) M.threeFrame
        (Pair.ofMove 0) M.corners₃ M.triangleBase M.corners₃ M.triangleBase (Equiv.refl _)
        (Equiv.refl _) ∧
      IsFramedPair D D' B (B.image (finCongr M.numCrossings_eq)) M.threeFrame (Pair.ofMove 1)
        M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq)
        M.slideEquiv ∧
      IsFramedPair D D' B
        (((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image (finCongr M.numCrossings_eq))
        M.threeFrame (Pair.ofMove 2) M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase
        (finCongr M.numCrossings_eq) M.slideEquiv := by
  have hB := (M.isStraight_iff B).1 h
  obtain ⟨hc, ha, hb⟩ := h
  replace hc : M.crossingC ∉ B := of_decide_eq_false hc
  replace ha : M.crossingA ∈ B := of_decide_eq_true ha
  replace hb : M.crossingB ∉ B := of_decide_eq_false hb
  have hne := M.crossing_ne
  set A := (ClarkMorrisonWalker.Triangle.ofThree M).toggle B
  have hmem : ∀ x, x ∈ A ↔ ¬((x ∈ B) ↔ (x = M.crossingA ∨ x = M.crossingB)) := fun x => by
    simp only [A, ClarkMorrisonWalker.Triangle.toggle, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton, ClarkMorrisonWalker.Triangle.ofThree,
      ClarkMorrisonWalker.Triangle.a, ClarkMorrisonWalker.Triangle.b]
    tauto
  have hA : M.crossingA ∉ A ∧ M.crossingB ∈ A ∧ M.crossingC ∉ A := by
    simp [hmem, ha, hb, hc, hne.1, hne.2.1.symm, hne.2.2.symm]
  have hout : ∀ c, (∀ k, M.corners₃ k ≠ c) → (c ∈ A ↔ c ∈ B) := fun c hk => by
    rw [hmem]
    have h₀ : c ≠ M.crossingA := fun e => hk 0 e.symm
    have h₁ : c ≠ M.crossingB := fun e => hk 1 e.symm
    simp [h₀, h₁]
  refine ⟨M.isFramedPair_retract rfl hB.symm ?_ hout,
    M.isFramedPair_slide rfl hB.symm ?_ fun _ _ => Iff.rfl,
    M.isFramedPair_slide rfl hB.symm ?_ hout⟩
  · simp [cornerState, Pair.ofMove, hA.1, hA.2.1, hA.2.2]
  · simp [slidCornerState, Pair.ofMove, ha, hb, hc]
  · simp [slidCornerState, Pair.ofMove, hA.1, hA.2.1, hA.2.2]

/-- A state of the isotopy layer and its image read as one of the pairs of the layer. -/
theorem exists_isFramedPair_of_inIsotopyLayer
    (h : (ClarkMorrisonWalker.Triangle.ofThree M).InIsotopyLayer B) :
    ∃ i, IsFramedPair D D' B (B.image (finCongr M.numCrossings_eq)) M.threeFrame (Pair.ofMove i)
      M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq)
      M.slideEquiv := by
  replace h : M.crossingC ∈ B := of_decide_eq_true h
  have key : ∀ a b : Bool, ∃ i : Fin 7, (Pair.ofMove i).slid = true ∧
      (Pair.ofMove i).lower = corners true (a, b) ∧
      (Pair.ofMove i).upper = corners true (b, a) := by decide
  obtain ⟨i, hi, hlo, hup⟩ := key (decide (M.crossingA ∈ B)) (decide (M.crossingB ∈ B))
  refine ⟨i, M.isFramedPair_slide hi (hlo.trans ?_) (hup.trans ?_) fun _ _ => Iff.rfl⟩ <;>
    simp [cornerState, slidCornerState, h]

end Canon.LinkHomology.ReidemeisterThreeData
