import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Composition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.TriangleColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove

/-!
# Values in the rows of the two inclusions of a third move

A map of a third move carries the one inclusion to the other, so at each state of the common
retract its values are tied to those of the links. Where the small circle appears, colouring all
slots of the triangle alike gives a colouring of the eight states at the triangle.

## Main definitions

* `ReidemeisterThreeData.fillTriangle`: the sides recoloured like the ends.

## Main results

* `ReidemeisterThreeData.sum_leftLink_comp_chainEntry`,
  `ReidemeisterThreeData.sum_leftLink_comp_edgeEntry`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

open scoped Classical in
/-- The value of a map of the move after a row of the inclusion is that of the row of the other
inclusion. -/
theorem sum_leftLink_comp_chainEntry
    {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.three M).IsFormalMoveMap ℤ hD hD' φ) {r : ℤ}
    {S : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} (hS : M.InSummand S.1)
    (l : PointColouring D) (k' : PointColouring D') :
    ∑ A : (ofLinkDiagram D).Layer r, ∑ m ∈ Finset.univ.filter (IsColoured D A.1),
        colourEntry l m (linkEntry ℤ hD hD S.1 A.1 (M.leftLink S.1 A.1)) *
          colourEntry m k' (chainEntry ℤ hD hD' φ r A B') =
      colourEntry l k' (linkEntry ℤ hD hD' S.1 B'.1 (M.rightLink S.1 B'.1)) := by
  have h := congrArg (colourEntry l k') (hφ r S B' hS)
  rw [map_sum] at h
  exact (Finset.sum_congr rfl fun A _ => (colourEntry_comp l k' _ _).symm).trans h

/-- No row of the inclusion reaches the state at which `a` and `b` alone have the `1`-smoothing. -/
theorem leftLink_eq_none {S U : Finset (Fin D.numCrossings)} (hS : M.InSummand S)
    (ha : M.crossingA ∈ U) (hb : M.crossingB ∈ U) (hc : M.crossingC ∉ U) :
    M.leftLink S U = none := by
  rw [leftLink, if_neg, if_neg]
  · rintro ⟨-, rfl⟩
    simp [M.crossing_ne.1] at ha
  · rintro rfl
    exact hS.elim hc fun h => h.2 hb

variable (hD hD') in
open scoped Classical in
include hD' in
/-- The rows of the inclusion commute with the edges into such a state. -/
theorem sum_leftLink_comp_edgeEntry {S U : Finset (Fin D.numCrossings)} (hS : M.InSummand S)
    (ha : M.crossingA ∈ U) (hb : M.crossingB ∈ U) (hc : M.crossingC ∉ U) :
    ∑ A, linkEntry ℤ hD hD S A (M.leftLink S A) ≫ edgeEntry ℤ hD A U = 0 := by
  obtain ⟨Z, dZ, R, R', -, -, row, span⟩ := M.exists_retraction_pair ℤ hD hD'
  obtain ⟨u, hl, -⟩ := row S hS
  have h0 : ∀ z, R.g z U = 0 := fun z => by
    obtain ⟨c, hc', -⟩ := span z
    refine (hc' U).trans (Finset.sum_eq_zero fun X hX => ?_)
    rw [M.leftLink_eq_none (Finset.mem_filter.1 hX).2 ha hb hc]
    exact Limits.comp_zero
  simp only [hl, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  refine (Preadditive.comp_sum _ _ _).symm.trans ?_
  refine (congrArg (u z ≫ ·) ((Mat_.comp_apply R.g (edgeMatrix ℤ hD) z U).symm.trans
    ((congrFun (congrFun R.comm_g z) U).symm.trans ?_))).trans Limits.comp_zero
  exact (Mat_.comp_apply dZ R.g z U).trans (Finset.sum_eq_zero fun w _ =>
    (congrArg (dZ z w ≫ ·) (h0 w)).trans Limits.comp_zero)

/-- The row goes to its own state, and to that of the small circle. -/
theorem leftLink_eq_none_of_ne {S A : Finset (Fin D.numCrossings)} (h : A ≠ S)
    (h' : A ≠ insert M.crossingB (S.erase M.crossingA)) : M.leftLink S A = none := by
  rw [leftLink, if_neg h, if_neg fun e => h' e.2]

theorem colourEntry_leftLink_of_ne {S A : Finset (Fin D.numCrossings)} (h : A ≠ S)
    (h' : A ≠ insert M.crossingB (S.erase M.crossingA)) (l m : PointColouring D) :
    colourEntry l m (linkEntry ℤ hD hD S A (M.leftLink S A)) = 0 := by
  rw [M.leftLink_eq_none_of_ne h h']
  exact map_zero _

theorem colourEntry_leftLink_self_eq_zero {S : Finset (Fin D.numCrossings)}
    {l m : PointColouring D} (hl : IsColoured D S l) (hm : IsColoured D S m) (hne : l ≠ m) :
    colourEntry l m (linkEntry ℤ hD hD S S (M.leftLink S S)) = 0 := by
  rw [leftLink, if_pos rfl]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  exact colourEntry_pointSurface_eq_zero hl hm ∅ (p := p) (q := p) (R := Eq) rfl hp

theorem isUnit_colourEntry_leftLink_self {S : Finset (Fin D.numCrossings)}
    {l : PointColouring D} (hl : IsColoured D S l) :
    IsUnit (colourEntry l l (linkEntry ℤ hD hD S S (M.leftLink S S))) := by
  rw [leftLink, if_pos rfl]
  exact isUnit_colourEntry_pointSurface (R := Eq) hl hl ∅ fun p q e => congrArg l e

/-- The link to the small circle keeps the colours off it. -/
theorem eq_of_colourEntry_leftLink {S A : Finset (Fin D.numCrossings)}
    (hc : M.crossingC ∉ S) (hA : A = insert M.crossingB (S.erase M.crossingA)) (hne : A ≠ S)
    {l m : PointColouring D} (hl : IsColoured D S l) (hm : IsColoured D A m)
    (h : colourEntry l m (linkEntry ℤ hD hD S A (M.leftLink S A)) ≠ 0)
    {p : MarkedPoint D.toUnorientedDiagram} (hp : ¬ M.IsSidePoint p) : l p = m p := by
  by_contra hlm
  refine h ?_
  rw [leftLink, if_neg hne, if_pos ⟨hc, hA⟩]
  refine colourEntry_pointSurface_eq_zero hl hm ∅ (p := p) (q := p) ⟨rfl, fun e => hp ?_⟩ hlm
  rw [← M.localSlot_eq.2.2.2.2.2.1] at e
  refine (M.markedCircle_sides ?_ p).1 e
  subst hA
  simp [M.cornerBits_eq, M.crossing_ne.1, M.crossing_ne.2.2.symm, hc]

theorem isUnit_colourEntry_leftLink {S A : Finset (Fin D.numCrossings)}
    (hc : M.crossingC ∉ S) (hA : A = insert M.crossingB (S.erase M.crossingA)) (hne : A ≠ S)
    {l m : PointColouring D} (hl : IsColoured D S l) (hm : IsColoured D A m)
    (h : ∀ p, ¬ M.IsSidePoint p → l p = m p) :
    IsUnit (colourEntry l m (linkEntry ℤ hD hD S A (M.leftLink S A))) := by
  rw [leftLink, if_neg hne, if_pos ⟨hc, hA⟩]
  refine isUnit_colourEntry_pointSurface hl hm ∅ ?_
  rintro p q ⟨rfl, hq⟩
  refine h q fun hs => hq ?_
  rw [← M.localSlot_eq.2.2.2.2.2.1]
  refine (M.markedCircle_sides ?_ q).2 hs
  subst hA
  simp [M.cornerBits_eq, M.crossing_ne.1, M.crossing_ne.2.2.symm, hc]

open Classical in
/-- The sides of the triangle recoloured like the end `(0, 3)`. -/
def fillTriangle (k : PointColouring D) : PointColouring D := fun p =>
  if M.IsSidePoint p then k (inl (M.localSlot (0, 3))) else k p

variable {B : Finset (Fin D.numCrossings)} {k : PointColouring D}

theorem fillTriangle_of_not {p : MarkedPoint D.toUnorientedDiagram} (hp : ¬ M.IsSidePoint p) :
    M.fillTriangle k p = k p :=
  if_neg hp

/-- Where the three ends have one colour the filled colouring is constant at the triangle. -/
theorem fillTriangle_localSlot (hk : IsCanonicalColour D B k)
    (hy : k (inl (M.localSlot (1, 0))) = k (inl (M.localSlot (0, 3))))
    (hz : k (inl (M.localSlot (2, 3))) = k (inl (M.localSlot (0, 3)))) (l : Fin 3 × Fin 4) :
    M.fillTriangle k (inl (M.localSlot l)) = k (inl (M.localSlot (0, 3))) := by
  by_cases hs : M.IsSidePoint (inl (M.localSlot l))
  · exact if_pos hs
  refine (if_neg hs).trans ((M.colour_localSlot hk l).trans ?_)
  rw [M.isSidePoint_inl_iff, not_not] at hs
  show Triangle.strandColour _ _ _ l = _
  rw [hy, hz]
  generalize k (inl (M.localSlot (0, 3))) = x
  revert l x
  decide

/-- Such a colouring colours all states that agree with the given one outside the triangle. -/
theorem isColoured_fillTriangle (hk : IsCanonicalColour D B k)
    (hy : k (inl (M.localSlot (1, 0))) = k (inl (M.localSlot (0, 3))))
    (hz : k (inl (M.localSlot (2, 3))) = k (inl (M.localSlot (0, 3))))
    {S : Finset (Fin D.numCrossings)} (hS : ∀ c, (∀ j, M.corner j ≠ c) → (c ∈ S ↔ c ∈ B)) :
    IsColoured D S (M.fillTriangle k) where
  edge x := by
    by_cases hx : M.IsSidePoint (inl x)
    · obtain ⟨l, hl, e⟩ := hx
      obtain rfl := inl_injective e
      rw [M.side_localSlot l hl]
      exact (M.fillTriangle_localSlot hk hy hz _).trans (M.fillTriangle_localSlot hk hy hz _).symm
    · have hx' : ¬ M.IsSidePoint (inl (D.edge x)) := by
        rintro ⟨l, hl, e⟩
        refine hx ⟨Triangle.side l, Triangle.side_side l hl, congrArg inl ?_⟩
        rw [← M.side_localSlot l hl, ← inl_injective e, D.edge_edge]
      rw [M.fillTriangle_of_not hx, M.fillTriangle_of_not hx']
      exact hk.edge x
  smoothPartner x := by
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [(M.isLocalPicture S).partner]
      exact (M.fillTriangle_localSlot hk hy hz _).trans (M.fillTriangle_localSlot hk hy hz _).symm
    · have hc : ∀ j, M.corner j ≠ x.1 := not_exists.1 ((M.corner_or_not x).not.1 hx)
      rw [D.toUnorientedDiagram.smoothPartner_of_iff (B' := B) (hS _ hc),
        M.fillTriangle_of_not (M.not_isSidePoint_of_not hc),
        M.fillTriangle_of_not (M.not_isSidePoint_of_not (x := D.smoothPartner B x) hc)]
      exact hk.smoothPartner x

end Canon.LinkHomology.ReidemeisterThreeData
