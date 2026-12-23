import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieDegrees
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep

/-!
# Every step of a movie has a homogeneous disoriented map

A relabelling, a birth, a death and a saddle have maps of the degree of the step, so only the
Reidemeister moves remain: a map of degree zero with a homotopy inverse of degree zero for each
move that a movie sweeps out, forwards or backwards, serves both.

## Main results

* `Canon.ClarkMorrisonWalker.exists_isDisorientedStepMap_isHomogeneous_degree`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- If every Reidemeister move of a movie has a map of degree zero with a homotopy inverse of
degree zero, every step of a movie has a map of the degree of the step. -/
theorem exists_isDisorientedStepMap_isHomogeneous_degree
    (hmove : ∀ (X Y : DrawnDiagram) (h : IsSquareZero R ω X.diagram)
      (h' : IsSquareZero R ω Y.diagram) (m : ReidemeisterMove X.diagram Y.diagram),
        (MovieStep.move m).IsMovieStep (X := X) (Y := Y) ∨
          (MovieStep.unmove m).IsMovieStep (X := Y) (Y := X) →
        ∃ φ : disorientedComplex X.diagram h ⟶ disorientedComplex Y.diagram h',
          m.IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
            ∃ ψ : disorientedComplex Y.diagram h' ⟶ disorientedComplex X.diagram h,
              m.IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0)
    (X Y : DrawnDiagram) (h : IsSquareZero R ω X.diagram) (h' : IsSquareZero R ω Y.diagram)
    (s : MovieStep X.diagram Y.diagram) (hs : s.IsMovieStep) :
    ∃ χ, s.IsDisorientedStepMap (h := h) (h' := h') χ ∧ IsHomogeneous χ s.degree := by
  obtain ⟨D, L, V⟩ := X
  obtain ⟨D', L', V'⟩ := Y
  cases s with
  | relabel M => exact MovieStep.exists_isDisorientedStepMap_relabel M h h'
  | move m =>
    obtain ⟨φ, hφ, hd, -⟩ := hmove ⟨_, _, V⟩ ⟨_, _, V'⟩ h h' m (.inl hs)
    exact ⟨φ, hφ, hd⟩
  | unmove m =>
    obtain ⟨-, -, -, ψ, hψ, hd⟩ := hmove ⟨_, _, V'⟩ ⟨_, _, V⟩ h' h m (.inr hs)
    exact ⟨ψ, hψ, hd⟩
  | birth => exact MovieStep.exists_isDisorientedStepMap_birth _ h h'
  | death => exact MovieStep.exists_isDisorientedStepMap_death _ h h'
  | saddle _ band => exact MovieStep.exists_isDisorientedStepMap_saddle band h h'

end Canon.ClarkMorrisonWalker
