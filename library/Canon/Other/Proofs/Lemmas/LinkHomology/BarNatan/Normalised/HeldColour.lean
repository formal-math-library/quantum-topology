import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Determined
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StretchValue

/-!
# Held maps on a diagram

A link diagram cut along an outer picture with a given code in the first hole has the complex that
the outer picture holds. So a map over the disc gives one of brackets into that of a drawn diagram
cut along the same picture, whose class up to sign is the held map after one isomorphism. Between
canonical colourings it has value zero unless these agree outside the disc.

## Main definitions

* `OuterPicture.Section.heldMap`: the map of brackets;
* `OuterPicture.Section.AgreesOutside`: colourings of the two diagrams agree outside the disc;
* `LinkCobordism.IsSeenOutside`: colours outside a disc depend on the picture there only.

## Main results

* `OuterPicture.Section.toKobUpToSign_map_heldMap`;
* `OuterPicture.Section.agreesOutside_of_heldMap_ne_zero`.
-/

noncomputable section

namespace Canon.OuterPicture.Section

open CategoryTheory BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {X : DrawnDiagram}
  (S : P.Section c r ρ X) {W : VirtualTangleDiagram n} {hW : W.IsPlanar} {D : LinkDiagram}
  (cD : Cut P.code (P.pieces W) (ofLinkDiagram D)) (hD : (ofLinkDiagram D).IsPlanar)

/-- The map of brackets given by a map over the disc. -/
def heldMap (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    (ofLinkDiagram D).bracket ℤ hD ⟶ LinkCobordism.drawnBracket X :=
  cD.map S.cut.cut hD X.drawing.isPlanar_ofLinkDiagram (S.entries hW u)

/-- Its class up to sign is the held map after one isomorphism. -/
theorem toKobUpToSign_map_heldMap
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar) :
    (toKobUpToSign ℤ).map (S.heldMap cD hD u) =
      (toKobUpToSign ℤ).map (cD.iso (P.isPlanar_pieces hW) hD ℤ).inv ≫ S.held hW u :=
  (toKobUpToSign ℤ).map_comp _ _

/-- A colouring of the diagram with the given code in the disc and one of the drawn diagram agree
at the points outside the disc. -/
def AgreesOutside (hW : W.IsPlanar) (z : PointColouring D) (l : PointColouring X.diagram) : Prop :=
  ∀ s : P.code.FillSpot fun i => {_w : (P.pieces W i).Spot // i ≠ 0},
    z (cD.spotPoint (P.isPlanar_pieces hW) (cD.outsideSpot s)) =
      l (S.cut.cut.spotPoint S.isPlanar_tangle
        (Cut.outsideSpot' (i₀ := 0) S.tangle_eq S.cut.cut s))

/-- A value that is not zero makes colourings agree outside the disc. -/
theorem agreesOutside_of_heldMap_ne_zero
    {u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar}
    {C : (ofLinkDiagram D).Layer 0} {C' : (ofLinkDiagram X.diagram).Layer 0}
    {z : PointColouring D} {l : PointColouring X.diagram} (hz : IsColoured D C.1 z)
    (hl : IsColoured X.diagram C'.1 l)
    (h : colourEntry z l (chainEntry ℤ hD X.drawing.isPlanar_ofLinkDiagram
      (S.heldMap cD hD u) 0 C C') ≠ 0) : S.AgreesOutside cD hW z l :=
  Cut.agree_outside_of_ne_zero cD S.cut.cut (P.isPlanar_pieces hW) S.isPlanar_tangle S.tangle_eq
    u hz hl h

end Canon.OuterPicture.Section

namespace Canon.LinkCobordism

open BarNatan LinkHomology

/-- The colours outside a disc depend on the picture there only: along one outer picture two
drawn diagrams with links that agree outside the disc have them the same. -/
def IsSeenOutside (κ : ∀ X : DrawnDiagram, PointColouring X.diagram) : Prop :=
  ∀ {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {X X' : DrawnDiagram}
    (S : P.Section c r ρ X) (S' : P.Section c r ρ X'),
    X.link.AgreesOn X'.link (openRoundDisc c r)ᶜ →
    ∀ {W : VirtualTangleDiagram n}
      (s : P.code.FillSpot fun i => {_w : (P.pieces W i).Spot // i ≠ 0}),
      κ X (S.cut.cut.spotPoint S.isPlanar_tangle
          (Cut.outsideSpot' (i₀ := 0) S.tangle_eq S.cut.cut s)) =
        κ X' (S'.cut.cut.spotPoint S'.isPlanar_tangle
          (Cut.outsideSpot' (i₀ := 0) S'.tangle_eq S'.cut.cut s))

end Canon.LinkCobordism

end
