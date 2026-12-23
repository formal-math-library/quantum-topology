import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalConnective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.TransportedTStructure
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalMapSpaces

/-!
# The t-structure of crystals

On a smooth separated scheme of finite type the connective crystals are the connective part of a
t-structure, whose other half consists of the crystals with values in negative degrees at the smooth
charts.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_crystals`: the statement.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- **The t-structure of crystals**, seen at the smooth charts. -/
theorem exists_tStructure_crystals (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)),
      ∀ F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌,
        (t.le 0 (hoObj F) ↔ ∀ n < 0, ChartsVanish F n) ∧
        (t.ge 1 (hoObj F) ↔ ∀ n, 0 ≤ n → ChartsVanish F n) := by
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨L, hloc, hL⟩ := exists_crystalLocalisation X (isEquivalence_toAnimated k)
  obtain ⟨E₀, hE, -⟩ := exists_isCrystalComparison X hL hloc
  let hC := isStableCategory_qcoh (schemePrestack X.obj).deRham
  let E : DerivedCategory (DModule X.obj) ⥤ StableHomotopy hC := E₀
  have : E.IsEquivalence := hE.isEquivalence
  have hs (K : DerivedCategory (DModule X.obj)) (n : ℤ) :
      Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧) :=
    let _ := suspensionHasShift hC
    ((isShift_iff (suspensionShiftIso hC) hC n _ _).1 (hE.isShift (Iso.refl (K⟦n⟧))
      (F := (E₀.obj K).as.as) (F' := (E₀.obj (K⟦n⟧)).as.as) (Iso.refl _) (Iso.refl _))).map Iso.symm
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence DerivedCategory.TStructure.t E hs
  refine ⟨t, fun F => ?_⟩
  let M : StableHomotopy hC := hoObj F
  let K := E.objPreimage M
  let e : E.obj K ≅ M := E.objObjPreimageIso M
  refine ⟨((t.le 0).prop_iff_of_iso e).symm.trans ((ht K 0).1.trans
      ⟨fun h n hn => ?_, fun h => ?_⟩), ((t.ge 1).prop_iff_of_iso e).symm.trans ((ht K 1).2.trans
        ⟨fun h n hn => ?_, fun h => ?_⟩)⟩
  · exact (hE.chartsVanish_iff e n).2 ((DerivedCategory.isLE_iff K 0).1 ⟨h⟩ (-n) (by omega))
  · refine ((DerivedCategory.isLE_iff K 0).2 fun i hi => ?_).le
    have h' := (hE.chartsVanish_iff e (-i)).1 (h _ (by omega))
    rwa [neg_neg] at h'
  · exact (hE.chartsVanish_iff e n).2 ((DerivedCategory.isGE_iff K 1).1 ⟨h⟩ (-n) (by omega))
  · refine ((DerivedCategory.isGE_iff K 1).2 fun i hi => ?_).ge
    have h' := (hE.chartsVanish_iff e (-i)).1 (h _ (by omega))
    rwa [neg_neg] at h'

end SatakeTheory.CoarseFunctor

end
