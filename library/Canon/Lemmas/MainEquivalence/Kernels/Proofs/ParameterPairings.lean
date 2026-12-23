import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedIntegrals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Pairings with parameters

The pairing of crystals on a product with a fixed crystal on one factor commutes with base change of
the other factor.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.exists_pairing`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsSpectral
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T Y Z : ClassicalPrestack k}

/-- **Pairings commute with base change**, for functors of crystals. -/
theorem HasKernel.exists_pairing (hT : ∀ Z : ClassicalPrestack k,
      IsUniversallyLeftAdjointable (deRhamMap (prodSnd T Z))) {W : sheafColours T.deRham}
    {Ψ : sheafColours (T.prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd T Z))
      ((colourPullback (deRhamMap (prodFst T Z))).obj W) Ψ)
    {Φ : StableHomotopy (isStableCategory_qcoh (T.prod Z).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (hΦ : Nonempty (Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ))
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ∃ (Ψ' : sheafColours (T.prod Y).deRham ⥤ sheafColours Y.deRham)
      (Φ' : StableHomotopy (isStableCategory_qcoh (T.prod Y).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh Y.deRham)),
      HasKernel (𝟙 _) (deRhamMap (prodSnd T Y))
        ((colourPullback (deRhamMap (prodFst T Y))).obj W) Ψ' ∧
      Nonempty (toSheafColours _ ⋙ Ψ' ≅ Φ' ⋙ toSheafColours _) ∧
      Nonempty (Φ ⋙ hoPull (deRhamMap F) ≅
        hoPull (deRhamMap (prodLift (prodFst T Y) ((prodSnd T Y).comp F))) ⋙ Φ') := by
  obtain ⟨Ψ', hΨ'⟩ := exists_hasKernel (𝟙 _) (hT Y)
    ((colourPullback (deRhamMap (prodFst T Y))).obj W)
  obtain ⟨φ⟩ := hΦ
  let c : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ sheafColours Y.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let Φ' : StableHomotopy (isStableCategory_qcoh (T.prod Y).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh Y.deRham) := toSheafColours _ ⋙ Ψ' ⋙ c.inv
  let i : toSheafColours _ ⋙ Ψ' ≅ Φ' ⋙ toSheafColours _ :=
    Functor.isoWhiskerLeft (toSheafColours _ ⋙ Ψ') c.asEquivalence.counitIso.symm
  refine ⟨Ψ', Φ', hΨ', ⟨i⟩, ?_⟩
  let G := prodLift (prodFst T Y) ((prodSnd T Y).comp F)
  have w₁ : deRhamMap G ≫ deRhamMap (prodSnd T Z) = deRhamMap (prodSnd T Y) ≫ deRhamMap F :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  have w₂ : deRhamMap G ≫ deRhamMap (prodFst T Z) = deRhamMap (prodFst T Y) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  obtain ⟨j⟩ := hΨ.nonempty_iso_pullback hΨ' (hT Z) (leftFibrations_points_deRhamMap _
    (leftFibrations_prodSnd T Z)) (isPullback_points_deRhamMap (isPullback_prodSnd T F) w₁)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (eqToIso (colourPullback_obj_comp w₂ W))
  have h : Nonempty ((Φ ⋙ hoPull (deRhamMap F)) ⋙ c ≅ (hoPull (deRhamMap G) ⋙ Φ') ⋙ c) :=
    ⟨Functor.isoWhiskerLeft Φ (toSheafColoursIso (deRhamMap F)) ≪≫
      Functor.isoWhiskerRight φ (colourPullback (deRhamMap F)) ≪≫
      Functor.isoWhiskerLeft (toSheafColours _) j ≪≫
      Functor.isoWhiskerRight (toSheafColoursIso (deRhamMap G)).symm Ψ' ≪≫
      Functor.isoWhiskerLeft (hoPull (deRhamMap G)) i⟩
  exact ⟨Functor.fullyFaithfulCancelRight c h.some⟩

end SatakeTheory.MainEquivalence
