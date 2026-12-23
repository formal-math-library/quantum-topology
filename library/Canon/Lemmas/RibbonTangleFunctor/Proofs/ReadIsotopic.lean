/-
Ribbon tangles are isotopic exactly when they are read as isotopic expressions.
-/
import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Determined
import Canon.Lemmas.RibbonTangleFunctor.Proofs.IsotopyPicture
import Canon.Lemmas.RibbonTangleFunctor.ReadAs
import Canon.Lemmas.RibbonTangleFunctor.RowChart

/-!
# Isotopic ribbon tangles and isotopic expressions

The moves of expressions in elementary graphs describe the isotopy of ribbon tangles.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsReadAs.isotopic_iff`
-/

open CategoryTheory MonoidalCategory RibbonDiagramB

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : FreeMonoidalCategory (V × Bool)} {K K' : RibbonTangle V} {E E' : RibbonDiagramB V X Y}

/-- **Ribbon tangles are isotopic exactly when they are read as isotopic expressions.** -/
theorem IsReadAs.isotopic_iff (h : IsReadAs K E) (h' : IsReadAs K' E') :
    K.Isotopic K' ↔ E.IsotopicB E' := by
  have hs := h.source_eq
  have ht := h.target_eq
  have hs' := h'.source_eq
  have ht' := h'.target_eq
  obtain ⟨D, D₁, hD, hD₁, h1⟩ := h
  obtain ⟨D', D₁', hD', hD₁', h2⟩ := h'
  rw [FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hD₁ hD₁']
  refine ⟨fun h => h1.symm.trans ((hD.isDeformableTo_of_isotopic hD' h).trans h2), fun h => ?_⟩
  obtain ⟨w, hw, hr⟩ := exists_isChart X Y
  rw [← hs, ← ht] at hw
  exact isotopic_of_isDeformableTo hw hr (hs.trans hs'.symm) (ht.trans ht'.symm) hD hD'
    (h1.trans (h.trans h2.symm))

end ComparisonTheorems.RibbonTangleFunctor

end
