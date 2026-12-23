import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnCycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.KhovanovAgreement
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue

/-!
# The clauses on homology over the Gaussian integers

From comparisons of drawn diagrams with formal brackets: disoriented homology is finite in
bidegrees with the unnormalised Jones polynomial as graded Euler characteristic, and, where maps
of steps are lifts of normalised classes at the winding cycles, it is Khovanov's with the maps of
isotopies agreeing up to sign.

## Main results

* `ClarkMorrisonWalker.finite_and_khEulerChar_eq`;
* `ClarkMorrisonWalker.exists_equiv_khovanovHomology_windingCycle`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan LinkCobordism

variable (κ : ∀ X : DrawnDiagram,
  FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram)

include κ

/-- Disoriented homology is nonzero in finitely many bidegrees, and its graded Euler
characteristic is the unnormalised Jones polynomial. -/
theorem finite_and_khEulerChar_eq (X : DrawnDiagram) :
    ({p : ℤ × ℤ | Nontrivial (KhHomology GaussianInt gaussianUnitI X.diagram p.1 p.2)}).Finite ∧
      khEulerChar GaussianInt gaussianUnitI X.diagram = X.diagram.unnormalizedJones :=
  have hinj := fun (C : Type) [Fintype C] [DecidableEq C] =>
    plainHom_injective (R := GaussianInt) (ω := gaussianUnitI) (S := DisorientedSmoothing.empty)
      (T := DisorientedSmoothing.ofCircles C)
  ⟨(κ X).finite_setOf_nontrivial_khHomology hinj X.drawing.isPlanar,
    (κ X).khEulerChar_eq_unnormalizedJones hinj X.drawing.isPlanar⟩

/-- **Disoriented homology is Khovanov's, isotopies agreeing up to sign**, where maps of steps
are lifts of normalised classes. -/
theorem exists_equiv_khovanovHomology_windingCycle
    (hstep : ∀ (X Y : DrawnDiagram) (hX : IsSquareZero GaussianInt gaussianUnitI X.diagram)
      (hY : IsSquareZero GaussianInt gaussianUnitI Y.diagram)
      (step : MovieStep X.diagram Y.diagram), step.IsMovieStep →
        ∀ φ : disorientedComplex X.diagram hX ⟶ disorientedComplex Y.diagram hY,
          step.IsDisorientedStepMap φ →
            ∃ n, IsNormalisedStep windingCycle X Y step n ∧
              (HomotopyCategory.quotient _ _).map φ = (κ X).liftClass (κ Y) n)
    (hsq : ∀ X : DrawnDiagram, IsSquareZero GaussianInt gaussianUnitI X.diagram) :
    ∃ e : ∀ (X : DrawnDiagram) r j,
        KhHomology GaussianInt gaussianUnitI X.diagram r j ≃ₗ[GaussianInt]
          khovanovHomology GaussianInt X.diagram r j,
      ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link), S.IsTrack →
        ∀ (J : S.Representation) θ', J.IsHomologyMap GaussianInt X.drawing Y.drawing θ' →
        ∀ T θ, S.IsIsotopicRelBoundary T →
          IsMovieHomologyMap (hsq X) (hsq Y) T (eulerCharacteristic S.carrier) θ →
            ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ r j x,
              θ' r j (e X r j x) =
                (ε : GaussianInt) • e Y r (j + eulerCharacteristic S.carrier) (θ r j _ x) :=
  exists_equiv_khovanovHomology _ (fun _ _ hX hY _ J => J.exists_isFormalMovieMap hX hY)
    toKobUpToSign_map_eq_of_isIsotopicRelBoundary (fun _ _ _ => plainHom_injective) κ hstep
    (fun _ _ _ ⟨_, _, _, _, _, hab, hsub, hX, hY, hswept⟩ _ hψ =>
      hswept.isUnit_colourPairing hab hsub hX hY hψ) hsq

end Canon.ClarkMorrisonWalker

end
