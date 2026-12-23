import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveSteps

/-!
# Third moves between coloured diagrams

Let comparisons of two diagrams forget marks by surfaces coloured by canonical colourings that a
third move keeps. Then every disoriented map of the move is a lift up to a unit of a formal one,
and one exists that has degree zero and an inverse of degree zero.

## Main results

* `ClarkMorrisonWalker.exists_isLiftUpToUnit_three`,
  `ClarkMorrisonWalker.exists_isLiftUpToUnit_mirrorThree`;
* `ClarkMorrisonWalker.mirrorThree_projections`;
* `ClarkMorrisonWalker.exists_moveMap_three_of_isColouredAt`,
  `ClarkMorrisonWalker.exists_moveMap_mirrorThree_of_isColouredAt`.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.ReidemeisterThreeData

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle ClarkMorrisonWalker

variable {D D' : LinkDiagram}

/-- The points at no side of the triangle are those that are not side points. -/
theorem isOuterPoint_iff_not_isSidePoint (M : ReidemeisterThreeData D D')
    (P : MarkedPoint D.toUnorientedDiagram) :
    IsOuterPoint (ReidemeisterMove.three M).oldSides P ↔ ¬M.IsSidePoint P := by
  have hout : ∀ x : Slot, ¬UnorientedVirtualTangleDiagram.Triangle.IsOut x ↔
      LinkHomology.Triangle.side (modelSlot x) ≠ modelSlot x := by decide
  rcases P with z | j
  · refine not_congr ((M.isSideSlot_oldSides_iff z).trans ⟨?_, ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨modelSlot x, (hout x).1 hx, congrArg Sum.inl (M.cornerSlot_eq_localSlot x)⟩
    · rintro ⟨l, hl, e⟩
      refine ⟨unmodelSlot l, (hout _).2 (by rwa [modelSlot_unmodelSlot]), ?_⟩
      rw [M.cornerSlot_eq_localSlot, modelSlot_unmodelSlot]
      exact (Sum.inl_injective e).symm
  · exact iff_of_true trivial fun ⟨_, _, e⟩ => Sum.inr_ne_inl e

/-- The points at no side of the switched triangle are those that are not side points in the
mirror. -/
theorem isOuterPoint_mirror_iff_not_isSidePoint (M : ReidemeisterThreeData D.mirror D'.mirror)
    (P : MarkedPoint D.mirror.toUnorientedDiagram) :
    IsOuterPoint (ReidemeisterMove.mirrorThree M).oldSides (mirrorPoint D P) ↔
      ¬M.IsSidePoint P := by
  refine Iff.trans ?_ (M.isOuterPoint_iff_not_isSidePoint P)
  rcases P with z | j
  · refine not_congr (Iff.trans ?_ (isSideSlot_map_iff (D := D.mirror) (D' := D)
      (D.rotateSlots (mirrorShift D))
      (fun x => Sum.inl_injective (edge_mirrorPlace D (Sum.inl x)))
      (ReidemeisterMove.three M).oldSides z))
    simp only [ReidemeisterMove.oldSides]
    rfl
  · exact Iff.rfl

end Canon.LinkHomology.ReidemeisterThreeData

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'}
  (hω : (ω : R) ^ 2 = -1) (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')

include hω hκ hκ' hk hk'

/-- A third move in the first configuration that keeps the colours has only maps that are lifts up
to units of formal ones. -/
theorem exists_isLiftUpToUnit_three (M : ReidemeisterThreeData D D')
    (hkeep : (ReidemeisterMove.three M).KeepsColours k k')
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.three M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ :=
  FormalComparison.exists_isLiftUpToUnit_three_of_localSurfaces M κ κ'
    (fun _ hB _ hf hu => exists_unit_ofSurface_leftLink hω hκ hk M hD' hB hf hu)
    (fun _ _ hBB _ hf hu => exists_unit_ofSurface_rightLink hω hκ hκ' hk hk' M
      (fun P hP => hkeep P ((M.isOuterPoint_iff_not_isSidePoint P).1 hP)) hBB hf hu) hφ

/-- A third move in the first configuration that keeps the colours has a map of degree zero with
an inverse of degree zero. -/
theorem exists_moveMap_three_of_isColouredAt (M : ReidemeisterThreeData D D')
    (hkeep : (ReidemeisterMove.three M).KeepsColours k k') :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.three M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      ∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.three M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0 := by
  obtain ⟨φ, hφ, hd, hψ, -⟩ := exists_moveMap_three_of_localEntries κ κ' (h := h) (h' := h') M hω
    (fun _ _ _ hx => plainFunctor_map_mem_ofEulerChar hx)
    (fun _ hB _ hf hu => exists_unit_ofSurface_leftLink hω hκ hk M hD' hB hf hu)
    (fun _ _ hBB _ hf hu => exists_unit_ofSurface_rightLink hω hκ hκ' hk hk' M
      (fun P hP => hkeep P ((M.isOuterPoint_iff_not_isSidePoint P).1 hP)) hBB hf hu)
  exact ⟨φ, hφ, hd, hψ⟩

omit hω hκ hκ' hk hk' in
/-- Colours kept off the switched triangle agree at the points joined across. -/
private theorem colour_slide_ofMirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k')
    (P : MarkedPoint D.toUnorientedDiagram) (hP : IsOuterPoint (ofMirrorThree M).sides P) :
    k' ((ofMirrorThree M).slide P) = k P := by
  obtain ⟨P, rfl⟩ := mirrorPoint_surjective D P
  have hrot : Sum.map (D.rotateSlots fun c => if D.isPositive c then 3 else 1).symm id
      (mirrorPoint D P) = P := by
    rcases P with z | j
    · exact congrArg Sum.inl (Equiv.symm_apply_apply _ z)
    · rfl
  exact (congrArg (fun p => k' (mirrorPoint D' (M.slidPoint p))) hrot).trans
    (hkeep P ((M.isOuterPoint_mirror_iff_not_isSidePoint P).1 hP))

/-- Between coloured comparisons the allowed projections of a third move in the second
configuration that are chain maps are the formal one before the slide and one unit times it
after. -/
theorem mirrorThree_projections (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k') :
    (∀ g : ∀ A J, StateHom (D := D) (D' := D) R ω A J,
      (∀ A J, (ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsRetractEntry R J A) (g A J)) →
      (∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
        ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
          g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) →
      ∀ A J, (ofMirrorThree M).InSummand J →
        g A J = κ.entry κ (mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings))))) ∧
    ∀ g' : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J A) (g' A J)) →
      (∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' A C ≫ g' C J =
        ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand, g' A J₁ ≫
          ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
            (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
              (Cᶜ : Finset (Fin D.numCrossings))))) →
      ∃ u : Rˣ, ∀ A J, (ofMirrorThree M).InSummand J →
        g' A J = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))) :=
  FormalComparison.mirrorThree_projections_of_localSurfaces M κ κ'
    (fun _ hJ _ hf hu => exists_unit_ofSurface_mirrorLeftLink hω hκ hk M hD' hJ hf hu)
    (fun _ _ hAJ _ hf hu => exists_unit_ofSurface_mirrorRightLink hω hκ hκ' hk hk' M
      (colour_slide_ofMirrorThree M hkeep) hAJ hf hu)

/-- A third move in the second configuration that keeps the colours has only maps that are lifts
up to units of formal ones. -/
theorem exists_isLiftUpToUnit_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k')
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ :=
  FormalComparison.exists_isLiftUpToUnit_mirrorThree_of_localSurfaces M κ κ'
    (fun _ hJ _ hf hu => exists_unit_ofSurface_mirrorLeftLink hω hκ hk M hD' hJ hf hu)
    (fun _ _ hAJ _ hf hu => exists_unit_ofSurface_mirrorRightLink hω hκ hκ' hk hk' M
      (colour_slide_ofMirrorThree M hkeep) hAJ hf hu) hφ

/-- A third move in the second configuration that keeps the colours has a map of degree zero with
an inverse of degree zero. -/
theorem exists_moveMap_mirrorThree_of_isColouredAt
    (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k') :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      ∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.mirrorThree M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0 := by
  obtain ⟨φ, hφ, hd, hψ, -⟩ := exists_moveMap_mirrorThree_of_localEntries κ κ' (h := h) (h' := h')
    M hω (fun _ _ _ hx => plainFunctor_map_mem_ofEulerChar hx)
    (fun _ hJ _ hf hu => exists_unit_ofSurface_mirrorLeftLink hω hκ hk M hD' hJ hf hu)
    (fun _ _ hAJ _ hf hu => exists_unit_ofSurface_mirrorRightLink hω hκ hκ' hk hk' M
      (colour_slide_ofMirrorThree M hkeep) hAJ hf hu)
  exact ⟨φ, hφ, hd, hψ⟩

end Canon.ClarkMorrisonWalker

end
