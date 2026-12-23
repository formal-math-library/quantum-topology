import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Inverse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveRetract

/-!
# Values of the inverse of a third move at canonical colourings

Where a homotopy equivalence is carried back by a chain map up to homotopy, that map is its
homotopy inverse. So a map of the inverse of a third move has value zero unless the colours agree
off the sides of the triangle, and then a unit.

## Main results

* `ReidemeisterThreeData.colour_eq_of_inverse`, `ReidemeisterThreeData.isUnit_colourEntry_inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

/-- A left inverse up to homotopy of a homotopy equivalence is a right one. -/
theorem nonempty_homotopy_comp_of_homotopyEquiv {ι : Type*} {C : Type*} [Category C]
    [Preadditive C] {c : ComplexShape ι} {K L : HomologicalComplex C c} (e : HomotopyEquiv K L)
    {g : L ⟶ K} (h : Homotopy (e.hom ≫ g) (𝟙 K)) : Nonempty (Homotopy (g ≫ e.hom) (𝟙 L)) := by
  have h₁ : Homotopy g e.inv :=
    (Homotopy.ofEq (Category.id_comp g).symm).trans <|
      (e.homotopyInvHomId.symm.compRight g).trans <|
        (Homotopy.ofEq (Category.assoc _ _ _)).trans <|
          (h.compLeft e.inv).trans (Homotopy.ofEq (Category.comp_id _))
  exact ⟨(h₁.compRight e.hom).trans e.homotopyInvHomId⟩

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
  (hψ : (ReidemeisterMove.three M).IsFormalInverseMoveMap ℤ hD hD' ψ) {r : ℤ}
  {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
  {k' : PointColouring D'} (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include hψ hk hk'

theorem colour_eq_of_inverse (h : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) :
    M.AgreesOffTriangle k k' := by
  obtain ⟨e, -, -, -, -, -, hφ, -⟩ := M.exists_homotopyEquiv_carrying_inclusions ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  obtain ⟨h₂⟩ := nonempty_homotopy_comp_of_homotopyEquiv e h₁
  exact (colour_rel_of_inverse h₁ h₂
    (A := fun l l' => M.AgreesOffTriangle l l' ∧ ∃ S', IsCanonicalColour D' S' l')
    (fun hl hl' hne => ⟨M.colour_eq_of_chainEntry hφ hl hl' hne, _, hl'⟩)
    (fun hl hl' a => M.isUnit_colourEntry_chainEntry hφ hl hl' a.1)
    (fun hl hm a a' => a.1.eq_left a'.1 hl hm a.2.choose_spec) hk hk' h).1

theorem isUnit_colourEntry_inverse (a : M.AgreesOffTriangle k k') :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  obtain ⟨e, -, -, -, -, -, hφ, -⟩ := M.exists_homotopyEquiv_carrying_inclusions ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  exact LinkHomology.isUnit_colourEntry_inverse h₁
    (A := fun l l' => M.AgreesOffTriangle l l' ∧ ∃ S, IsCanonicalColour D S l)
    (fun hl hl' hne => ⟨M.colour_eq_of_chainEntry hφ hl hl' hne, _, hl⟩)
    (fun hm hl a a' => a.1.eq_right a'.1 a.2.choose_spec hm hl) hk hk' ⟨a, _, hk⟩

end ReidemeisterThreeData

end Canon.LinkHomology
