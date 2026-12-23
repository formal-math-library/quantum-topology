import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieMatrices
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.IsotopyClasses

/-!
# Twin movies have one class

Two movies of isotopies between the same drawings, of cobordisms that need not be isotopic, whose
matrices are twins with nothing switched at the ends have one class under a movie functor: the
formal maps agree up to sign and normalised classes forget the sign.

## Main results

* `Canon.ClarkMorrisonWalker.IsMovieFunctor.cls_eq_of_twin`.
-/

noncomputable section

open Set

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology LinkCobordism UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {ω : GaussianIntˣ} {col : DrawnColouring}
  {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt ω} [G.Additive]
  {κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt ω X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- **Twin movies of isotopies have one class.** -/
theorem IsMovieFunctor.cls_eq_of_twin (hF : IsMovieFunctor hsq cls)
    (hcol : MultipliesAtColumns col)
    (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt ω X.diagram)
      (hY : IsSquareZero GaussianInt ω Y.diagram) (step : MovieStep X.diagram Y.diagram),
      step.IsMovieStep → ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
        step.IsDisorientedStepMap φ → ∃ n, IsNormalisedStep col X Y step n ∧
          (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
    (hmap : ∀ (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link)
      (J : Movie T 0 X.drawing 1 Y.drawing),
      ∃ φ, J.IsDisorientedMovieMap GaussianInt ω (hsq X) (hsq Y) φ)
    {X Y : DrawnDiagram} {S S' : CollaredCobordism X.link Y.link}
    {T T' : LinkCobordism X.link Y.link}
    (hS : S.toLinkCobordism.IsIsotopicRelBoundary T)
    (hS' : S'.toLinkCobordism.IsIsotopicRelBoundary T')
    {J : Movie T 0 X.drawing 1 Y.drawing} {J' : Movie T' 0 X.drawing 1 Y.drawing}
    (hJ : J.HasNoMorseStep) (hJ' : J'.HasNoMorseStep)
    {F F' : allStates ℤ X.drawing.isPlanar_ofLinkDiagram ⟶
      allStates ℤ Y.drawing.isPlanar_ofLinkDiagram}
    (hJF : J.HasMatrix F) (hJF' : J'.HasMatrix F')
    (htwin : Twin.IsTwinMap (Twin.refl X.diagram) (Twin.refl Y.diagram) ℤ F F')
    (hn : (ofLinkDiagram Y.diagram).numNegative = (ofLinkDiagram X.diagram).numNegative) :
    cls X Y S.toHom = cls X Y S'.toHom := by
  obtain ⟨φ₀, φ₀', hφ₀, hφ₀', hsign⟩ := Movie.exists_map_eq_of_twin hJF hJF' htwin hn
  exact hF.cls_eq_of_formalMaps hcol hstep hmap hS hS' J J' hJ hJ' hφ₀ hφ₀'
    (homotopic_of_toKobUpToSign_map_eq hsign)

end Canon.ClarkMorrisonWalker
