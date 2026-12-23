import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.HigherCat.ClassifyingGammaComplete
import Canon.Lemmas.HigherCat.TrivialFibrationAdjoints
import Canon.Lemmas.InfinityCat.Operators.SectionOperations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AdjointArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Links2.Proofs.HigherCat.HoPointsDiagram
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GammaFunctor
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Dualisable objects as arrows with a right adjoint

In the delooping of a symmetric monoidal infinity-category the arrows are the objects, and a
dualisable object is an arrow with a right adjoint.

## Main results

* `Supplements.hasRightAdjointArrow_gammaSections`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.SegalDiagram InfinityCat InfinityCat.Operators
open BraidedDualizability (hoPointsOf)
open BraidedDualizability.FramedPart (gammaFunctor gammaFunctor_naturality monoidalGammaFunctor)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)
open Published2.Links.HigherCat (hoDiagramHom hoDiagramHom_isEquivalence)

noncomputable section

namespace Supplements

/-- A map of diagrams over `Γ` that consists of equivalences keeps the Segal condition. -/
theorem segalDiagram_of_isEquivalence_app {P P' : SegalGamma ⥤ Cat.{u, u}} (α : P ⟶ P')
    (hα : ∀ m, (α.app m).toFunctor.IsEquivalence) (hP : SegalDiagram P) : SegalDiagram P' := by
  intro m
  have h₀ : (gammaSegal P m).IsEquivalence := hP m
  have := hα (m : SegalGamma)
  have := hα ((1 : ℕ) : SegalGamma)
  have h₁ : (Functor.pi fun _ : Fin m => gammaFunctor α 1).IsEquivalence :=
    (Equivalence.pi fun _ : Fin m => (gammaFunctor α 1).asEquivalence).isEquivalence_functor
  have e : gammaSegal P m ⋙ (Functor.pi fun _ : Fin m => gammaFunctor α 1) ≅
      gammaFunctor α m ⋙ gammaSegal P' m :=
    NatIso.pi' fun β => eqToIso (gammaFunctor_naturality α (SegalGamma.segalMorphism m β))
  have h₂ := @Functor.isEquivalence_of_iso _ _ _ _ _ _ e
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₀ h₁)
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (gammaFunctor α m) _ _ h₂

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)

include hq in
/-- The classifying diagrams of the sections are Segal spaces. -/
theorem isSegalSpace_sections (m : SegalGamma) :
    IsSegalSpace ((gammaSections q ⋙ classifyingFunctor).obj m) :=
  have := FurtherTheory.quasicategory_gammaSections hq.isCoCartesianFibration m
  (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).1

/-- The homotopy categories of the sections are those of their classifying diagrams. -/
def sectionPoints : gammaSections q ⋙ SSet.hoFunctor ⟶
    hoPointsOf (gammaSections q ⋙ classifyingFunctor) (isSegalSpace_sections hq) where
  app m := (pointsFunctor (isSegalSpace_sections hq m) (constantPoints _)).toCatHom
  naturality _ _ f := Cat.Hom.ext (hoFunctor_map_comp_pointsFunctor ((gammaSections q).map f)
    (classifyingFunctor.map ((gammaSections q).map f)) (constantPoints_naturality _))

/-- A section over the pointed maps out of `⟨1⟩`, in the homotopy category. -/
def sectionObject (σ : ((gammaSections q).obj ((1 : ℕ) : SegalGamma)) _⦋0⦌) :
    gammaLevel (sectionHo ⟨V, q, hq⟩) 1 :=
  SSet.Truncated.HomotopyCategory.mk σ

/-- A dualisable object has an exact pairing in the homotopy categories of the sections. -/
theorem exists_exactPairing_sections (σ : ((gammaSections q).obj ((1 : ℕ) : SegalGamma)) _⦋0⦌)
    (hσ : IsDualisable q ((gammaSections.toUnderlying q).app _ σ)) :
    letI := (segalDiagram_sectionHo ⟨V, q, hq⟩).monoidalCategory
    ∃ τ : gammaLevel (sectionHo ⟨V, q, hq⟩) 1, Nonempty (ExactPairing
      (sectionObject hq σ) τ) := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  let := (segalDiagram_sectionHo C).monoidalCategory
  let F := GammaOperations.toColours (isOperatorCategory_homotopyIndex C) (sectionColour C)
  obtain ⟨mon⟩ := (sectionOperations C).nonempty_monoidal (isOperatorCategory_homotopyIndex C)
    (segalDiagram_sectionHo C)
  have hF : F.IsEquivalence := isEquivalence_sectionColour C
  obtain ⟨y, hy⟩ := hσ
  obtain ⟨τ, hτ⟩ := HigherCat.TrivialFibration.exists_app_eq
    (FurtherTheory.rlp_gammaSectionsEval hq.isCoCartesianFibration ((1 : ℕ) : SegalGamma)) y
  subst hτ
  obtain ⟨p⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (F.obj (sectionObject hq σ)) (F.obj (sectionObject hq τ)) hy
  exact ⟨sectionObject hq τ, ⟨ExactPairing.ofFullyFaithful F _ _⟩⟩

include hq in
/-- **A dualisable object is an arrow with a right adjoint** in the delooping. -/
theorem hasRightAdjointArrow_gammaSections
    (σ : ((gammaSections q).obj ((1 : ℕ) : SegalGamma)) _⦋0⦌)
    (hσ : IsDualisable q ((gammaSections.toUnderlying q).app _ σ)) :
    HasRightAdjointArrow (Φ := SegalGamma.ofSimplex ⋙ gammaSections q) σ := by
  let hC := isSymmetricMonoidalComplete_gammaClassifyingDiagram hq
  let K := gammaSections q ⋙ classifyingFunctor
  have hK := isSegalSpace_sections hq
  have hP := segalDiagram_sectionHo ⟨V, q, hq⟩
  have hD := CobordismLow.DualLink.segalDiagram_hoDiagram hC.1
  have hQ : SegalDiagram (hoPointsOf K hK) :=
    segalDiagram_of_isEquivalence_app (hoDiagramHom K hK)
      (fun m => (hoDiagramHom_isEquivalence K hK m).1) hD
  let := hP.monoidalCategory
  let := hD.monoidalCategory
  let := hQ.monoidalCategory
  let α := gammaFunctor (sectionPoints hq) 1
  let β : gammaLevel (hoDiagram (gammaClassifyingDiagram q)) 1 ⥤ gammaLevel (hoPointsOf K hK) 1 :=
    gammaFunctor (hoDiagramHom K hK) 1
  have : α.Monoidal := monoidalGammaFunctor (sectionPoints hq) hP hQ
  have : β.Monoidal := monoidalGammaFunctor (hoDiagramHom K hK) hD hQ
  obtain ⟨hβ, hβ'⟩ := hoDiagramHom_isEquivalence K hK ((1 : ℕ) : SegalGamma)
  have : β.IsEquivalence := hβ
  obtain ⟨τ, ⟨p⟩⟩ := exists_exactPairing_sections hq σ hσ
  obtain ⟨X, hX⟩ := hβ'.2 (α.obj (sectionObject hq σ))
  obtain ⟨Y, hY⟩ := hβ'.2 (α.obj τ)
  have e : ExactPairing (β.obj X) (β.obj Y) := by
    have := Functor.Monoidal.mapExactPairing α (sectionObject hq σ) τ
    exact hX.symm ▸ hY.symm ▸ this
  obtain ⟨ω, η, ε, h, hω, -⟩ :=
    CobordismLurie.DualizablePart.exists_unitCounitCellOf_of_exactPairing
    hC (ExactPairing.ofFullyFaithful β X Y)
  have h' : UnitCounitCellOf (chains (SegalGamma.ofSimplex ⋙ gammaSections q)) _ _ _ :=
    h.map (CobordismLow.DualLink.barSpaceIso (gammaClassifyingDiagram q)).hom
  obtain ⟨h₁, h₂⟩ := isTwoMorphism_of_unitCounitCellOf (isSegalSpace_sections hq (0 : ℕ)) h'
  refine ⟨_, _, _, h', h₁, h₂, ?_⟩
  refine (π₀_mk_edgeOf_map (CobordismLow.DualLink.barSpaceIso (gammaClassifyingDiagram q)).hom
    ω 1 2).trans ((congrArg (SSet.mapπ₀ _) hω).trans ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk ?_)))
  exact (CobordismLow.DualLink.barSpaceIso_deloopingArrow _ X.as).trans (congrArg HoPoint.point hX)

end Supplements

end
