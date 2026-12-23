import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.IsotopyMovie
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor

/-!
# Classes of movies of isotopies from formal maps

Where the disoriented maps of steps are lifts of normalised formal classes, two morphisms between
drawn links with movies of isotopies whose formal maps over the integers agree up to homotopy and
sign have one class: the normalised class ignores the sign, so no unit is to be computed.

## Main results

* `Canon.ClarkMorrisonWalker.IsMovieFunctor.cls_eq_of_formalMaps`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan LinkCobordism

variable {ω : GaussianIntˣ} {col : DrawnColouring}
  {G : UndottedCob GaussianInt 0 ⥤ UndottedDisorientedCob GaussianInt ω} [G.Additive]
  {κ : ∀ X : DrawnDiagram, FormalComparison G X.drawing.isPlanar_ofLinkDiagram}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt ω X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- **Morphisms with movies of isotopies whose formal maps agree up to homotopy and sign have one
class.** -/
theorem IsMovieFunctor.cls_eq_of_formalMaps (hF : IsMovieFunctor hsq cls)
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
    {T T' : LinkCobordism X.link Y.link} (hS : S.toLinkCobordism.IsIsotopicRelBoundary T)
    (hS' : S'.toLinkCobordism.IsIsotopicRelBoundary T') (J : Movie T 0 X.drawing 1 Y.drawing)
    (J' : Movie T' 0 X.drawing 1 Y.drawing) (hJ : J.HasNoMorseStep) (hJ' : J'.HasNoMorseStep)
    {ψ ψ' : drawnBracket X ⟶ drawnBracket Y}
    (hψ : J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram ψ)
    (hψ' : J'.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
      ψ')
    (h : Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ'))) :
    cls X Y S.toHom = cls X Y S'.toHom := by
  obtain ⟨φ, hφ⟩ := hmap X Y T J
  obtain ⟨φ', hφ'⟩ := hmap X Y T' J'
  rw [hF.eq_of_isMovieClass X Y S T _ hS ⟨J, φ, hφ, rfl⟩,
    hF.eq_of_isMovieClass X Y S' T' _ hS' ⟨J', φ', hφ', rfl⟩]
  obtain ⟨n, hn, e⟩ := J.exists_isMovieValue_liftClass col κ hstep subset_rfl hφ
  obtain ⟨n', hn', e'⟩ := J'.exists_isMovieValue_liftClass col κ hstep subset_rfl hφ'
  rw [e, e', J.isMovieValue_eq_normalised hcol hJ subset_rfl hn hψ,
    J'.isMovieValue_eq_normalised hcol hJ' subset_rfl hn' hψ',
    VirtualTangleDiagram.normalised_congr h]

end Canon.ClarkMorrisonWalker

end
