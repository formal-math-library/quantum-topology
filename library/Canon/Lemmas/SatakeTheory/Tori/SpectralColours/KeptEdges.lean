import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic
import Canon.LanglandsStatement.LocalSystemFamily

/-!
# The colours of coCartesian edges of the spectral family

Where the spaces over the operations depend only on the output, keeping some colours of a family on
correspondences keeps coCartesian edges.  So do the colours of the sheaves on spectral spaces.

## Main results

* `SatakeTheory.isCoCartesianEdge_keep`
* `SatakeTheory.isCoCartesianEdge_spectralFamily_keepColours`
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {O O₁ : Type w} [Category.{0} O] [Category.{0} O₁] {Φ : O ⥤ O₁} {π : O ⥤ FinPtd.{w}}
  {π₁ : O₁ ⥤ FinPtd.{w}} {B E W W₁ : SSet.{w}} [Quasicategory B] {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **Keeping some colours keeps coCartesian edges** when the spaces depend only on the output. -/
theorem isCoCartesianEdge_keep (ι : PositionEmbedding Φ π π₁) (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hW₁ : leftFibrations (lift ω₁ β₁))
    (hO₁ : LiftsAlongOutputs ω₁ β₁) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁ ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β₁) {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω₁ β₁ p)
      ((correspondenceFamily.keep ι p α hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨σ, s, hs⟩ := e
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart σ
    (hs.restrict ω β p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let w : (correspondenceFamily ω β p) _⦋1⦌ := ⟨σ, F, hFp, fun x _ => hFM x⟩
  refine isCoCartesianEdge_app_of_same_source (b := nerveMap Φ)
    (correspondenceFamily.keep_proj ι p α hω hβ)
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart)
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW₁ hO₁ hp hpart) he (w := w)
    (isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := w) hFM))
    (congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)) rfl ?_
  exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW₁ hp hpart)
    (extendsFromEdge_of_coCartesian hW₁ hO₁ hp hpart
      (e := (correspondenceFamily.keep ι p α hω hβ).app _ w)
      fun x => hFM ((partPoints.keep ι α hω σ).app _ x))

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The colours of a coCartesian edge of the spectral family** form a coCartesian edge of
representations. -/
theorem isCoCartesianEdge_spectralFamily_keepColours (e : (spectralFamily X W) _⦋1⦌)
    (he : IsCoCartesianEdge (spectralFamily.proj X W) e) :
    IsCoCartesianEdge (representationFamily.proj X W)
      ((spectralFamily.keepColours X W).app _ e) :=
  have := quasicategory_dgAlgebra k
  isCoCartesianEdge_keep HeckeActionOperad.algebraEmbedding
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W)
    (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (LanglandsSpectral.liftsAlongOutputs_representationPoints X W)
    (isCoCartesianFibration_moduleFamilyProj k)
    (hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k))
    _ _ _ he

end SatakeTheory

end
