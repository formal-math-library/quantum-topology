import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FirstMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepExistence

/-!
# The steps of movies have homogeneous maps

Drawn diagrams are coloured by their winding colours, which every move of a movie keeps. So each
move has a map of degree zero with a homotopy inverse of degree zero, and each step a map of its
degree.

## Main results

* `ClarkMorrisonWalker.exists_isDisorientedStepMap_of_isMovieStep`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology LinkCobordism
open VirtualTangleDiagram (ofLinkDiagram)

/-- A swept move between drawn diagrams keeps their winding colours. -/
theorem keepsColours_windingColour_of_isMovieStep {X Y : DrawnDiagram}
    {m : ReidemeisterMove X.diagram Y.diagram}
    (hm : (MovieStep.move m).IsMovieStep (X := X) (Y := Y) ∨
      (MovieStep.unmove m).IsMovieStep (X := Y) (Y := X)) :
    m.KeepsColours (windingColour X) (windingColour Y) := by
  rcases hm with ⟨_, _, T, a, b, hab, hsub, hL, hL', hsw⟩ |
    ⟨_, _, T, a, b, hab, hsub, hL, hL', hsw⟩
  · exact hsw.keepsColours_windingColour hab hsub hL hL'
  · exact hsw.keepsColours_windingColour hab hsub hL hL'

/-- **Every step of a movie has a map of its degree**. -/
theorem exists_isDisorientedStepMap_of_isMovieStep
    (X Y : DrawnDiagram) (h : IsSquareZero GaussianInt gaussianUnitI X.diagram)
    (h' : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
    (s : MovieStep X.diagram Y.diagram) (hs : s.IsMovieStep) :
    ∃ χ, s.IsDisorientedStepMap (h := h) (h' := h') χ ∧ IsHomogeneous χ s.degree := by
  refine exists_isDisorientedStepMap_isHomogeneous_degree (fun X Y h h' m hm => ?_) X Y h h' s hs
  have hkeep := keepsColours_windingColour_of_isMovieStep hm
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have hX := isCanonicalColour_windingColour X
  have hY := isCanonicalColour_windingColour Y
  obtain ⟨κ, hκ⟩ := exists_drawnComparison
  cases m with
  | one M =>
    obtain ⟨φ, hφ, hd, hψ, -⟩ := exists_moveMap_one_of_isColouredAt M (h := h) (h' := h') hω
      (hκ X).1 (hκ Y).1 hX hY hkeep
    exact ⟨φ, hφ, hd, hψ⟩
  | two M =>
    obtain ⟨φ, hφ, hd, hψ, -⟩ := exists_moveMap_two_of_isColouredAt M (h := h) (h' := h')
      (fun c hc => by simpa using hc) hω (hκ X).1 (hκ Y).1 hX hY hkeep
    exact ⟨φ, hφ, hd, hψ⟩
  | three M => exact exists_moveMap_three_of_isColouredAt hω (hκ X).1 (hκ Y).1 hX hY M hkeep
  | mirrorThree M =>
    exact exists_moveMap_mirrorThree_of_isColouredAt hω (hκ X).1 (hκ Y).1 hX hY M hkeep

end Canon.ClarkMorrisonWalker

end
