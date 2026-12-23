import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Underlying
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.UliftTensorColimits
import Canon.Lemmas.Supplements.PresentableMorita.Presentable

/-!
# Limits of presentable infinity-categories

The infinity-category of presentable infinity-categories has small limits, so every model of it has.

## Main result

* `Supplements.PrLModel.hasSmallLimits_underlying`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements

/-- An infinity-category has small limits if it does in a larger universe. -/
theorem hasSmallLimits_of_ulift {C : SSet.{u}} [Quasicategory C]
    (h : InfinityCat.HasSmallLimits.{w} (SSet.uliftFunctor.{v}.obj C)) :
    InfinityCat.HasSmallLimits.{w} C := by
  have := (Ulift.quasicategory_iff.{v} C).2 inferInstance
  refine FoundationalLemmas.SigmaInfinity.hasSmallLimits_of_isFinalCone fun K hK p =>
    FoundationalLemmas.SigmaInfinity.exists_isFinalCone_of_coconeSpace p ?_
  have key : HasColimitsOfShape (SSet.uliftFunctor.{v}.obj K.op) (SSet.uliftFunctor.{v}.obj C).op :=
    h.hasColimitsOfShape_op fun n => (Ulift.small_obj_iff K.op n).2 (small_map opObjEquiv)
  obtain ⟨c, x, hc, hx⟩ := hasColimitsOfShape_of_ulift.{v} (C := C.op) key (opFunctor.map p)
  obtain ⟨d, rfl, rfl⟩ := exists_coconeCylinder_eq c x hc hx.1
  exact ⟨d, hx.sset⟩

/-- **Presentable infinity-categories have small limits.** -/
theorem PrLModel.hasSmallLimits_underlying (S : PrLModel) :
    InfinityCat.HasSmallLimits.{0} (InfinityCat.underlying S.proj : SSet.{1}) := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (InfinityCat.underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  have := quasicategory_prL.{0, 1}
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor
    S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj
  have := hs.isCoCartesianFibration.1
  have := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{0}.isCoCartesianFibration.1
  have := FieldTheoryResults.SurfaceTFT.Unary.isIso_toUnderlying.{0, 1}
  have hF := hE.isEquivalence_fibreMap (NFin.pt 1)
  let φ : SSet.uliftFunctor.{2}.obj (InfinityCat.underlying S.proj : SSet.{1}) ≅
      (fibre (SSet.uliftFunctor.{2}.map S.proj ≫ NFin.ofULift) (NFin.pt 1) : SSet.{2}) :=
    fibreUliftIso S.proj NFin.uliftIso.{2, 1} (NFin.pt 1)
  have := (Ulift.quasicategory_iff.{2} (InfinityCat.underlying S.proj : SSet.{1})).2 inferInstance
  have := hF.1
  have := hF.2.1
  have key : IsEquivalence (φ.hom ≫ fibreMap S.toPrL hE.1 (NFin.pt 1) ≫
      inv FieldTheoryResults.SurfaceTFT.Unary.toUnderlying) :=
    (isEquivalence_of_isIso φ.hom).comp (hF.comp (isEquivalence_of_isIso _))
  refine hasSmallLimits_of_ulift.{0, 2}
    (FoundationalLemmas.SigmaInfinity.hasSmallLimits_of_isFinalCone fun L hL =>
      ComplementaryLemmas.CochainAlgebras.exists_isFinalCone_of_isEquivalence key fun d => ?_)
  obtain ⟨c, hc⟩ := nonempty_diagramLimit_prL L hL d
  exact ⟨_, _, ι₁_coneCylinder c, ι₀_coneCylinder c, (isLimitCone_iff_isFinalCone c).1 hc⟩

end Supplements

end
