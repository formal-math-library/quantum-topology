import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColourMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColourIsotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColourMorse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StretchValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence

/-!
# Steps of movies keep the winding colour

Every step that a movie sweeps out keeps the winding colour of drawn diagrams at the points that it
carries along, so the pairing of each of its formal maps at the cycles of winding colours is a
unit.

## Main results

* `MovieStep.IsSweptOut.keepsColours_windingColour`;
* `MovieStep.IsSweptOut.isUnit_colourPairing`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology

open BarNatan LinkCobordism
open VirtualTangleDiagram (ofLinkDiagram)

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {step : MovieStep D D'}
  (h : step.IsSweptOut T a b V V') (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
  (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')

include h hab hsub hL hL'

/-- **A step of a movie keeps the winding colour.** -/
theorem MovieStep.IsSweptOut.keepsColours_windingColour :
    step.KeepsColours (windingColour ⟨L, D, V⟩) (windingColour ⟨L', D', V'⟩) := by
  have hκ := isCanonicalColour_windingColour
  have hout : IsKeptOutside windingColour := isKeptOutside_windingColour
  obtain ⟨χ, hχ⟩ := step.exists_isFormalStepMap ℤ V.isPlanar_ofLinkDiagram
    V'.isPlanar_ofLinkDiagram
  cases step with
  | relabel M =>
    exact IsPlanarIsotopyPiece.keepsColours (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hκ hout h hab
      hsub hL hL'
  | move m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.keepsColours (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hκ hout hχ ?_ hL hL'
    cases m with
    | one M => exact hloc.isWindowMap_one hab hsub hL' hm hχ
    | two M => exact hloc.isWindowMap_two hab hsub hL' hm hχ
    | three M => exact hloc.isWindowMap_three hab hsub hL' hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree hab hsub hL' hm hχ
  | unmove m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.keepsColours (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hκ hout hχ ?_ hL hL'
    cases m with
    | one M => exact hloc.isWindowMap_one_inverse hab hsub hL' hm hχ
    | two M => exact hloc.isWindowMap_two_inverse hab hsub hL' hm hχ
    | three M => exact hloc.isWindowMap_three_inverse hab hsub hL' hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree_inverse hab hsub hL' hm hχ
  | birth => exact IsCirclePiece.keepsColours_birth hout hab hsub h.2 hL hL'
  | death => exact IsCirclePiece.keepsColours_death hout hab hsub h.2 hL hL'
  | saddle _ band => exact IsSaddlePiece.keepsColours_saddle hout hab hsub h

/-- **At the cycles of winding colours every formal map of a step of a movie has a unit as
pairing.** -/
theorem MovieStep.IsSweptOut.isUnit_colourPairing {φ : _}
    (hφ : step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram φ) :
    IsUnit (colourPairing (colouringCycles isCanonicalColour_windingColour ⟨L, D, V⟩)
      (colouringCycles isCanonicalColour_windingColour ⟨L', D', V'⟩) φ) :=
  MovieStep.IsFormalStepMap.isUnit_colourPairing hφ (isCanonicalColour_windingColour ⟨L, D, V⟩)
    (isCanonicalColour_windingColour ⟨L', D', V'⟩) (h.keepsColours_windingColour hab hsub hL hL')

end Canon.LinkHomology

end
