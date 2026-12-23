import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.LineInvariance

/-!
# Crystals do not see a factor that is an affine line

## Main results

* `SatakeTheory.Transforms.isIso_lift_deRhamMap`: de Rham prestacks of products.
* `SatakeTheory.Transforms.IsProduct.full_and_faithful_pull`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (prod.lift prod.lift_fst prod.lift_snd sheafPullback toPoint)

namespace SatakeTheory.Transforms

/-- The de Rham prestack of a product of prestacks in groupoids is the product. -/
theorem isIso_lift_deRhamMap {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsProduct s t) : IsIso (prod.lift (deRhamMap s) (deRhamMap t)) := by
  let c := prod.lift (deRhamMap s) (deRhamMap t)
  have h' := isPullback_points_deRhamMap_toPoint h
  have hc : Prestack.Hom.points c = h'.isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans h'.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h'.isoPullback_hom_snd.symm)
  have : IsIso ((Over.forget _).map c.hom) := (congrArg IsIso hc).mpr h'.isoPullback.isIso_hom
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι _) c

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals do not see a factor that is an affine line.** -/
theorem IsProduct.full_and_faithful_pull {E X : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (schemePoints (affineLine k)).toBasedCategory}
    (h : IsProduct s t) : (Crystals.pull s).Full ∧ (Crystals.pull s).Faithful := by
  have := isIso_lift_deRhamMap h
  have h1 : (sheafPullback (toPoint (schemePoints (affineLine k)).deRham)).Full ∧
      (sheafPullback (toPoint (schemePoints (affineLine k)).deRham)).Faithful :=
    full_and_faithful_sheafPullback_toPoint_line
  obtain ⟨_, _⟩ := h1
  obtain ⟨_, _⟩ : (sheafPullback (deRhamMap s)).Full ∧ (sheafPullback (deRhamMap s)).Faithful := by
    rw [← prod.lift_fst (deRhamMap s) (deRhamMap t)]
    exact full_and_faithful_sheafPullback_comp _
      (LanglandsSpectral.full_and_faithful_sheafPullback_prodFst X.deRham _)
  exact ⟨LanglandsSpectral.full_colourPullback _, LanglandsSpectral.faithful_colourPullback _⟩

end SatakeTheory.Transforms

end
