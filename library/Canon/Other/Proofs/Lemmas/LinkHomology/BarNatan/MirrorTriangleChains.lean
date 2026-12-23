import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleChains

/-!
# The formal map of the other third move on Khovanov chains

A formal map of a third move in the second configuration is carried back by the inclusions of the
mirror images turned upside down, so the dual of the map it gives inverts `ρ₃` of the mirror
images, as asked of the map of such a move.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

namespace ReidemeisterThreeData

open scoped Classical in
/-- The links of the inclusion into the complex of the mirror image, none off the retract. -/
def summandLink {E : LinkDiagram} {α β : Type} (M : ReidemeisterThreeData D.mirror E)
    (l : Finset (Fin D.mirror.numCrossings) → α → Option (MarkedPoint D.mirror.toUnorientedDiagram →
      β → Prop)) (X : Finset (Fin D.mirror.numCrossings)) (Y : α) :
    Option (MarkedPoint D.mirror.toUnorientedDiagram → β → Prop) :=
  if M.InSummand X then l X Y else none

variable (M : ReidemeisterThreeData D.mirror D'.mirror)

include M in
theorem even_choose_two_mirror :
    Even (D.numCrossings.choose 2 + D'.numCrossings.choose 2) := by
  rw [show D'.numCrossings = D.numCrossings from M.numCrossings_eq.symm]
  exact ⟨_, rfl⟩

variable (hD hD') in
/-- The projection of the complex of `D` to the common retract. -/
def leftProjection (B J : Finset (Fin D.numCrossings)) : StateHom ℤ hD hD B J :=
  mirrorEntry ℤ hD hD B J (M.summandLink M.leftLink Jᶜ Bᶜ)

variable (hD hD') in
/-- The projection of the complex of `D'` to the common retract. -/
def rightProjection (B : Finset (Fin D'.numCrossings)) (J : Finset (Fin D.numCrossings)) :
    StateHom ℤ hD' hD B J :=
  mirrorEntry ℤ hD' hD B J (M.summandLink M.rightLink Jᶜ Bᶜ)

theorem entryChains_leftProjection :
    entryChains R (M.leftProjection hD) =
      mirrorAdjoint (entryChains R (M.leftEntry (isPlanar_ofLinkDiagram_mirror hD))) := by
  refine (entryChains_mirrorEntry (hDm := isPlanar_ofLinkDiagram_mirror hD)
    (hDm' := isPlanar_ofLinkDiagram_mirror hD) R (M.summandLink M.leftLink)).trans ?_
  rw [Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  congr 2
  funext X Y
  by_cases h : M.InSummand X <;> simp [summandLink, leftEntry, h, linkEntry]

theorem entryChains_rightProjection :
    entryChains R (M.rightProjection hD hD') =
      mirrorAdjoint (entryChains R (M.rightEntry (isPlanar_ofLinkDiagram_mirror hD)
        (isPlanar_ofLinkDiagram_mirror hD'))) := by
  refine (entryChains_mirrorEntry (hDm := isPlanar_ofLinkDiagram_mirror hD)
    (hDm' := isPlanar_ofLinkDiagram_mirror hD') R (M.summandLink M.rightLink)).trans ?_
  rw [Even.neg_one_pow M.even_choose_two_mirror, one_smul]
  congr 2
  funext X Y
  by_cases h : M.InSummand X <;> simp [summandLink, rightEntry, h, linkEntry]

/-- The dual of a formal map of the move inverts `ρ₃` of the mirror images. -/
theorem mirrorDual_formalChains_of_isFormalMoveMap
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.mirrorThree M).IsFormalMoveMap ℤ hD hD' φ)
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    {v' : KhovanovGenerator D.mirror.toUnorientedDiagram → R}
    {w' : KhovanovGenerator D'.mirror.toUnorientedDiagram → R} (h : M.Corresponds R v' w') :
    mirrorDual R D' (formalChains R φ v) ⬝ᵥ w' = mirrorDual R D v ⬝ᵥ v' := by
  classical
  obtain ⟨u, rfl, rfl⟩ := M.exists_entryChains_of_corresponds
    (hD := isPlanar_ofLinkDiagram_mirror hD) (hD' := isPlanar_ofLinkDiagram_mirror hD') h
  have key : entryChains R (M.rightProjection hD hD') ∘ₗ formalChains R φ =
      entryChains R (M.leftProjection hD) := by
    refine entryChains_comp_formalChains R φ fun r B J => ?_
    simp only [rightProjection, leftProjection, summandLink]
    split_ifs with hJ
    · exact hφ r B J hJ
    · simp [mirrorEntry, linkEntry]
  rw [← mirrorAdjoint_pairing, ← mirrorAdjoint_pairing, ← M.entryChains_rightProjection (hD := hD)
      (hD' := hD'),
    ← M.entryChains_leftProjection (hD := hD), ← key, LinearMap.comp_apply]

/-- The dual of a formal inverse of the move carries `ρ₃` of the mirror images back. -/
theorem mirrorDual_formalChains_of_isFormalInverseMoveMap
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD' ψ)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R)
    {v' : KhovanovGenerator D.mirror.toUnorientedDiagram → R}
    {w' : KhovanovGenerator D'.mirror.toUnorientedDiagram → R} (h : M.Corresponds R v' w') :
    mirrorDual R D (formalChains R ψ w) ⬝ᵥ v' = mirrorDual R D' w ⬝ᵥ w' := by
  classical
  obtain ⟨u, rfl, rfl⟩ := M.exists_entryChains_of_corresponds
    (hD := isPlanar_ofLinkDiagram_mirror hD) (hD' := isPlanar_ofLinkDiagram_mirror hD') h
  have key : entryChains R (M.leftProjection hD) ∘ₗ formalChains R ψ =
      entryChains R (M.rightProjection hD hD') := by
    refine entryChains_comp_formalChains R ψ fun r B' J => ?_
    simp only [rightProjection, leftProjection, summandLink]
    split_ifs with hJ
    · exact hψ r B' J hJ
    · simp [mirrorEntry, linkEntry]
  rw [← mirrorAdjoint_pairing, ← mirrorAdjoint_pairing, ← M.entryChains_rightProjection (hD := hD)
      (hD' := hD'),
    ← M.entryChains_leftProjection (hD := hD), ← key, LinearMap.comp_apply]

end ReidemeisterThreeData

end Canon.LinkHomology

end
