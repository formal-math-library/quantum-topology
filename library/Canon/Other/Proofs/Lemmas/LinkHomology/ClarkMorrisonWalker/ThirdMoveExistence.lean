import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SlideUnits

/-!
# Maps of third moves exist

If under a comparison that forgets no value the formal entry between two states of a third move
is a unit times each local surface there, the move has a disoriented map with a homotopy inverse,
both of degree zero: the frame gives local surfaces, the normalised one among them, and one unit
serves all normalised components.

## Main results

* `Canon.ClarkMorrisonWalker.exists_moveMap_three_of_localEntries`,
  `Canon.ClarkMorrisonWalker.exists_moveMap_mirrorThree_of_localEntries`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G] {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- A local surface carries no dots. -/
theorem IsMinimalSeamSurface.isUndotted {e : Fin D.numCrossings → Fin D'.numCrossings}
    {K : Set (Fin D.numCrossings)} {join : EndPoint D D' → EndPoint D D' → Prop}
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface e K join B B' f) : f.IsUndotted ∧ f.reverse.IsUndotted := by
  obtain ⟨mate, hm, -, -, -, rfl, -⟩ := hf
  refine ⟨DisorientedSurface.isUndotted_ofLinks _ _, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact DisorientedSurface.isUndotted_ofLinks _ _ q hq

/-- Being a unit times a morphism goes both ways. -/
private theorem exists_unit_smul {X Y : UndottedDisorientedCob R ω} {x y : X ⟶ Y}
    (h : ∃ u : Rˣ, x = (u : R) • y) : ∃ u : Rˣ, y = (u : R) • x :=
  h.elim fun u hu => ⟨u⁻¹, by rw [hu, smul_smul, Units.inv_mul, one_smul]⟩

/-- A map of a third move in the first configuration with a homotopy inverse, both of degree zero,
a unit away from the lift of a formal one, if formal entries are units times local surfaces. -/
theorem exists_moveMap_three_of_localEntries (M : ReidemeisterThreeData D D')
    (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R 0 X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hleft : ∀ B, (ofThree M).IsStraight B →
      ∀ (f : DisorientedSurface (disorientedSmoothing D B)
        (disorientedSmoothing D ((ofThree M).toggle B))),
      IsMinimalSeamSurface id (ofThree M).corners (ofThree M).keepOuter B ((ofThree M).toggle B) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) •
        κ.entry κ (linkEntry R hD hD B ((ofThree M).toggle B)
          (M.leftLink B ((ofThree M).toggle B))))
    (hright : ∀ B B', (ofThree M).InIsotopyLayer B ∧ B' = B.image (ofThree M).position ∨
      (ofThree M).IsStraight B ∧ (B' = B.image (ofThree M).position ∨
        B' = ((ofThree M).toggle B).image (ofThree M).position) →
      ∀ (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')),
      IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B B' f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) •
        κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B'))) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.three M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.three M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  refine exists_isDisorientedMoveMap_three M κ κ' hω hG (fun B hB => ?_) (fun B B' hBB' => ?_)
    (exists_unit_slideEntry_three κ κ' M (fun B => eulerChar_normal_three M) fun B hB => ?_)
  · have hloc := M.isMinimalSeamSurface_retract
        (ReidemeisterThreeData.isFramedPair_of_isStraight hB).1
    obtain ⟨u, hu⟩ := exists_unit_smul (hleft B hB _ hloc hloc.isUndotted.1)
    exact ⟨u, _, ⟨u.isUnit, hloc⟩, hloc.isUndotted.1, hu⟩
  · obtain ⟨f, hloc⟩ : ∃ f, IsMinimalSeamSurface (ofThree M).position (ofThree M).corners
        (ofThree M).slideOuter B B' f := by
      rcases hBB' with ⟨hB, rfl | rfl⟩ | ⟨hB, -, rfl⟩
      · exact ⟨_, M.isMinimalSeamSurface_slide
          (ReidemeisterThreeData.isFramedPair_of_isStraight hB).2.1⟩
      · exact ⟨_, M.isMinimalSeamSurface_slide
          (ReidemeisterThreeData.isFramedPair_of_isStraight hB).2.2⟩
      · exact ⟨_, M.isMinimalSeamSurface_slide
          (ReidemeisterThreeData.exists_isFramedPair_of_inIsotopyLayer hB).choose_spec⟩
    obtain ⟨u, hu⟩ := exists_unit_smul
      (hright B B' (hBB'.symm.imp (fun h => ⟨h.1, h.2.2⟩) id) f hloc hloc.isUndotted.1)
    exact ⟨u, f, ⟨u.isUnit, hloc⟩, hloc.isUndotted.1, hu⟩
  · exact exists_unit_smul (hright B _ (.inl ⟨hB.1, rfl⟩) _ (isMinimalSeamSurface_normal_three M hB)
      (DisorientedSurface.isUndotted_ofLinks _ _))

/-- A map of a third move in the second configuration with a homotopy inverse, both of degree
zero, if formal entries are units times local surfaces upside down. -/
theorem exists_moveMap_mirrorThree_of_localEntries (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R 0 X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hleft : ∀ J, (ofMirrorThree M).IsStraight J →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J)
        (disorientedSmoothing D ((ofMirrorThree M).toggle J))),
      IsMinimalSeamSurface id (ofMirrorThree M).corners (ofMirrorThree M).keepOuter J
        ((ofMirrorThree M).toggle J) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ.entry κ (mirrorEntry R hD hD ((ofMirrorThree M).toggle J) J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
            (((ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)))))
    (hright : ∀ A J, (ofMirrorThree M).InIsotopyLayer J ∧
        A = J.image (ofMirrorThree M).position ∨
      (ofMirrorThree M).IsStraight J ∧ (A = J.image (ofMirrorThree M).position ∨
        A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J) (disorientedSmoothing D' A)),
      IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
        (ofMirrorThree M).slideOuter J A f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))))) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.mirrorThree M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  refine exists_isDisorientedMoveMap_mirrorThree M κ κ' hω hG (fun J hJ => ?_) (fun J B' hJB' => ?_)
    (exists_unit_slideEntry_mirrorThree κ κ' M (fun J => eulerChar_normal_mirrorThree M)
      fun J hJ => ?_)
  · have hloc := M.isMinimalSeamSurface_mirror_retract
      (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).1
    obtain ⟨u, hu⟩ := exists_unit_smul (hleft J hJ _ hloc hloc.isUndotted.2)
    exact ⟨u, _, ⟨u.isUnit, hloc⟩, hloc.isUndotted.2, hu⟩
  · obtain ⟨f, hloc⟩ : ∃ f, IsMinimalSeamSurface (ofMirrorThree M).position
        (ofMirrorThree M).corners (ofMirrorThree M).slideOuter J B' f := by
      rcases hJB' with ⟨hJ, rfl | rfl⟩ | ⟨hJ, -, rfl⟩
      · exact ⟨_, M.isMinimalSeamSurface_mirror_slide
          (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).2.1⟩
      · exact ⟨_, M.isMinimalSeamSurface_mirror_slide
          (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).2.2⟩
      · exact ⟨_, M.isMinimalSeamSurface_mirror_slide
          (ReidemeisterThreeData.exists_isFramedPair_mirror_of_inIsotopyLayer hJ).choose_spec⟩
    obtain ⟨u, hu⟩ := exists_unit_smul
      (hright B' J (hJB'.symm.imp (fun h => ⟨h.1, h.2.2⟩) id) f hloc hloc.isUndotted.2)
    exact ⟨u, f, ⟨u.isUnit, hloc⟩, hloc.isUndotted.2, hu⟩
  · have hloc := isMinimalSeamSurface_normal_mirrorThree M hJ
    obtain ⟨u, hu⟩ :=
      exists_unit_smul (hright _ J (.inl ⟨hJ.1, rfl⟩) _ hloc hloc.isUndotted.2)
    exact ⟨u, hloc.isUndotted.2, hu⟩

end Canon.ClarkMorrisonWalker
