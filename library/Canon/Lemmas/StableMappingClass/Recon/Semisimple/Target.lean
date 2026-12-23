/-
Teleman's reconstruction on the Deligne–Mumford spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaFacts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero
import Canon.Lemmas.StableMappingClass.Recon.Detection.NodeEuler
import Canon.Lemmas.StableMappingClass.Recon.Detection.Semisimple
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarClass
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.ActionFamily
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.EdgeSeries
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.GluingLaws
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StableVariations

/-!
# Teleman's reconstruction on the Deligne–Mumford spaces

A semisimple theory on Deligne–Mumford data is an action on its part of degree zero.  The facts
about forgetting and base change, the calculus of gluing and freeness in large genus are
hypotheses.

## Main results

* `StableMappingClass.Recon.actionFamilies_actionFamily`: the actions.
* `StableMappingClass.Recon.exists_rMatrix_of_facts`: reconstruction.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F)

/-- **The actions of all `R`-matrices**, from the calculus of gluing. -/
theorem actionFamilies_actionFamily (hM : M.IsDeligneMumford) (hG : ForgetFacts M)
    (hB : GluingBaseChange M) (C : GluingCalculus M) : ActionFamilies f (actionFamily f) :=
  have hF := C.toPsiGluingFacts
  have H := intersectionFacts_of_isDeligneMumford hM
  have K := kappaFacts_of_isDeligneMumford hM hF hG hB
  have G := graphGlueFacts_of_isDeligneMumford hM
  { exists_action := fun R => exists_isTranslation_isRMatrixAction f R H K G hF
    isGluingFamily := fun R => isGluingFamily_actionFamily f R C H K
    degreePart_zero := fun R _ _ _ h v => degreePart_zero_actionFamily f R H K G hF hM h v
    forget := fun R g h v => pullback_forget_actionFamily f R H K G hF hM hG g h v
    dilaton := fun R => isPushforward_forget_actionFamily f R hM hF hG hB H K C
      (isVertexClass_vertexCoeff_vertexFamily f R H K hF)
      (edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm) }

/-- **Teleman's reconstruction**, given the facts about forgetting and base change, the calculus
of gluing and freeness in large genus. -/
theorem exists_rMatrix_of_facts
    (hG : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → ForgetFacts M)
    (hB : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → GluingBaseChange M)
    (hC : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → GluingCalculus M)
    (hfree : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → HasFreeClasses M) :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) := by
  refine ⟨exists_moduliIntersectionData_isDeligneMumford, fun M hM V _ _ _ F hs => ?_⟩
  have H := intersectionFacts_of_isDeligneMumford hM
  have hF := (hC M hM).toPsiGluingFacts
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hs
  refine exists_rMatrix_of_actionFamilies H
    (actionFamilies_actionFamily f hM (hG M hM) (hB M hM) (hC M hM))
    (hasStableVariations_of_facts hM H hF (hG M hM)
      (kappaFacts_of_isDeligneMumford hM hF (hG M hM) (hB M hM)) (hfree M hM)
      (isNodeDivisible_of_gluingCalculus hM (hC M hM)) f)
    (detectsTangentFamilies_of_hasStarEulerClasses f hM
      (hasStarEulerClasses_of_gluingCalculus hM (hC M hM) (hfree M hM)))
    (fun j g n h => isPushforward_kappaClass M h (exists_isPushforward_space hM h _ _ _))
    fun g h => ?_
  rw [kappaClass_zero_eq hM hF (hG M hM) (hB M hM) h, Nat.cast_zero, add_zero]

end StableMappingClass.Recon
