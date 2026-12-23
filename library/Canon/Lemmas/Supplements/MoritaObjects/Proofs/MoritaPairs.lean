import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Existence
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.Proofs.MoritaDuals
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetPoints
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.GoodTensorProducts

/-!
# The Morita categories of pointed spaces and of spaces

The composite algebras in pointed spaces map to those in spaces, and functorial completions turn
this map into a functor between the Morita categories.  Without the maps of bimodules that are not
invertible both are symmetric monoidal (∞,n)-categories with duals.

## Main results

* `Supplements.nonempty_moritaPair`: the Morita categories exist, with the functor.
* `Supplements.MoritaPair.isSymmetricMonoidalComplete_source`: duals for pointed spaces.
* `Supplements.MoritaPair.isSymmetricMonoidalComplete_target`: duals for spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.Rectification

/-- The composite algebras of a symmetric monoidal infinity-category with good relative tensor
products exist, and fold Segal spaces underlie them. -/
theorem HigherCat.exists_isAlgGamma {n : ℕ} (hn : 1 ≤ n) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal q)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) :
    ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1), IsAlgGamma q n Y ∧
      ∀ m, IsNFoldSegal ((underlyingSegal (n + 1)).obj (Y.obj m)) := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  have : SSet.InnerFibration (Limits.pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨MorphismProperty.of_isPullback sq hq.isCoCartesianFibration.1.mem⟩
  obtain ⟨Y, hY, sY, -⟩ := Bridge.exists_isAlgGamma_of_comparison hq
    (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n) ⟨_, sq⟩
    (fun _ D r hr => hgood D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq⟩ hr)) hn
  exact ⟨Y, hY, fun m =>
    isNFoldSegal_underlyingSegal _ _ (fun K => (sY m).kanComplex_obj 0 K.unop) (sY m)⟩

namespace Supplements

variable {n : ℕ} (hn : 1 ≤ n)

include hn

/-- **The Morita categories of pointed spaces and of spaces exist**, with the functor that forgets
the points. -/
theorem nonempty_moritaPair : Nonempty (MoritaPair n) := by
  have hP := SpacesTimes.isPointedObjects_memberProduct.{0}
  have hq := SpacesTimes.isSymmetricMonoidal_proj.{0}
  obtain ⟨Y', ⟨ι', h'⟩, sY'⟩ := exists_isAlgGamma hn hP.1 fun _ _ =>
    PointedTimes.hasGoodRelativeTensorProducts
  obtain ⟨Y, ⟨ι, h⟩, sY⟩ := exists_isAlgGamma hn hq fun _ _ =>
    SpacesTimes.hasGoodRelativeTensorProducts
  obtain ⟨F, hF⟩ := exists_forget hP hq hn (fun _ _ => SpacesTimes.hasGoodRelativeTensorProducts)
    (fun _ _ => PointedTimes.hasGoodRelativeTensorProducts) h h'
  obtain ⟨_, _, h₁⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{1}
  obtain ⟨L, η, hη⟩ := AdditionalLemmas.Completion.exists_functor_isCompletion h₁ (n + 1)
  exact ⟨{
    pointed := Y'
    plain := Y
    pointedι := ι'
    plainι := ι
    forget := F
    source := (Y' ⋙ underlyingSegal (n + 1)) ⋙ L
    target := (Y ⋙ underlyingSegal (n + 1)) ⋙ L
    functor := Functor.whiskerRight F (underlyingSegal (n + 1) ⋙ L)
    sourceCompletion := Functor.whiskerLeft (Y' ⋙ underlyingSegal (n + 1)) η
    targetCompletion := Functor.whiskerLeft (Y ⋙ underlyingSegal (n + 1)) η
    isEmbedding_pointedι := h'
    isEmbedding_plainι := h
    forget_ι := hF
    comp_functor := NatTrans.ext (funext fun k =>
      (η.naturality ((underlyingSegal (n + 1)).map (F.app k))).symm)
    isCompletion_source := fun k => hη _ (sY' k)
    isCompletion_target := fun k => hη _ (sY k) }⟩

namespace MoritaPair

variable (P : MoritaPair n)

/-- **The (∞,n)-category of algebras in pointed spaces** is symmetric monoidal and has duals. -/
theorem isSymmetricMonoidalComplete_source : IsSymmetricMonoidalComplete P.E ∧ HasDuals P.E :=
  IsMoritaGamma.isSymmetricMonoidalComplete_and_hasDuals hn
    ⟨SpacesTimes.isPointedObjects_memberProduct.1, fun _ _ =>
      PointedTimes.hasGoodRelativeTensorProducts, P.pointed, P.sourceCompletion,
      ⟨P.pointedι, P.isEmbedding_pointedι⟩, P.isCompletion_source⟩

/-- **The (∞,n)-category of algebras in spaces** is symmetric monoidal and has duals. -/
theorem isSymmetricMonoidalComplete_target : IsSymmetricMonoidalComplete P.D ∧ HasDuals P.D :=
  IsMoritaGamma.isSymmetricMonoidalComplete_and_hasDuals hn
    ⟨SpacesTimes.isSymmetricMonoidal_proj, fun _ _ =>
      SpacesTimes.hasGoodRelativeTensorProducts, P.plain, P.targetCompletion,
      ⟨P.plainι, P.isEmbedding_plainι⟩, P.isCompletion_target⟩

end MoritaPair

end Supplements
