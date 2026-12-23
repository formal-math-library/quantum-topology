import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.MateWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Maps of families that keep colours

A map of families that takes modules with colours to sheaves on spectral spaces, and keeps the
colours and what is carried, is such a functor on homotopy categories.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_colouredFunctor`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat Limits SSet
  LanglandsSpectral SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X W)} {colours : A ⟶ representationFamily X W}

/-- **A map of families that keeps colours and what is carried.** -/
theorem nonempty_colouredFunctor (hQ : IsCoCartesianFibration Q)
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj Q)
    (hcc : ∀ e, IsCoCartesianEdge (plainProj Q) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X W)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W) (pullback.fst _ _ ≫ colours)) :
    Nonempty (ColouredFunctor (indexFunctor (representationFamily.proj X W))
      (indexFunctor (plainProj Q)) (mapHo (pullback.fst _ _ ≫ colours))
      (indexFunctor (spectralFamily.proj X W)) (mapHo (spectralFamily.keepColours X W))
      (mapHo (Φ ≫ pullback.fst _ _))) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hB := isCoCartesianFibration_spectralFamily X W
  have hq : IsCoCartesianFibration (plainProj Q) := .of_isPullback (.of_hasPullback _ _) hQ
  have := hR.1
  have := hB.1
  have := hq.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (spectralFamily.proj X W)
  have := quasicategory_of_innerFibration (plainProj Q)
  obtain ⟨H, H₀, H₁, hH, hi⟩ := hcol.exists_invertibleTransformation
  have h (x) : IsIso ((homotopyHo H H₀ H₁).app x) := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact (MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hi x
  have := NatIso.isIso_of_isIso_app (homotopyHo H H₀ H₁)
  refine ⟨keepsLifts_mapHo hq ?_ fun {e} he => ?_, eqToIso ((mapHo_comp _ _).symm.trans
    (congrArg mapHo (Category.assoc _ _ _))) ≪≫ asIso (homotopyHo H H₀ H₁), fun x => ?_⟩
  · rw [Category.assoc, pullback.condition, ← hΦ, Category.assoc]
  · exact hB.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) (hcc e he)
  · have hl := isHomLift_homotopyHo H₀ H₁ hH x
    rw [(@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hl).symm] at hl
    rw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, asIso_hom]
    infer_instance

end SatakeTheory.MainEquivalence
