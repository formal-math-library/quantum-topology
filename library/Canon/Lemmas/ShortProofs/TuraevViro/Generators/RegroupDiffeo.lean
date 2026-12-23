/-
The value of the associator of the circle as a regrouping of the trees of pants.
-/
import Canon.Lemmas.BordismPresentation.Model.AssociatorUnique
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The associator as a regrouping

For the data of the circle the surface of the multiplication has a standard model, and its two
trees have models in which the value of the generator `α` is an isomorphism commuting with
complex conjugation, followed by the expansion of the regrouping of the circles.

## Main results

* `ShortProofs.TuraevViroExtended.exists_regroup_alpha`.
-/

open CategoryTheory Bicategory BordismB BordismPresentation BordismPresentation.Model
open TwoBordism (Class)
open Oriented Oriented.CobBicat

namespace ShortProofs.TuraevViroExtended

/-- In standard models of the trees of pants the value of `α` is a map of the plane commuting
with conjugation followed by the expansion of the regrouping. -/
theorem exists_regroup_alpha {I : BuildInput} {ι : BordismB.carrier I.mul → ℂ}
    {κ₀}
    (h : (BordismBicat.monoidalCells 1).IsCircleCells I.mul ι κ₀ I.assoc.hom I.leftUnit.hom
      I.rightUnit.hom I.braid.hom I.twist.hom) :
    ∃ (ιC : _) (ιL : _) (ιR : _)
      (P : CollarDiffeo (leftTree I.mul) (BordismB.readIn (rightTree I.mul)
        (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))
      (F : ℂ → ℂ), IsTreeModels I.mul ι ιC ιL ιR ∧
        (∀ z, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧ (∀ x, ιR (P x) = F (ιL x)) ∧
        dataHom₂ I.data RibbonGen₂.alpha = Class.ofDiffeo (P.trans (absorbDiffeo
          (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
          (rightTree I.mul)).symm) := by
  obtain ⟨⟨-, -, m₀, ι₀, hs, hmm, hιι⟩, -, σ, δ, hσ, -, hα, -⟩ := h
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hιι
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hs
  obtain ⟨P, F, -, hF, hP⟩ := exists_regroupDiffeo hM
  refine ⟨ιC, ιL, ιR, P, F, hM, hF, hP, (assocClass_eq_regroup hs hσ hM hF hP hα).trans ?_⟩
  rw [inUnit_eq_mapCyl]
  exact Class.vcomp_ofDiffeo P _

end ShortProofs.TuraevViroExtended
