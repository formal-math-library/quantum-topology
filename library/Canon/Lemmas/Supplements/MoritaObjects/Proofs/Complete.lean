import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.ComplementaryLemmas.InftyCat.HomSpaceTruncation
import Canon.Lemmas.HigherCat.Proofs.CompleteZigzag
import Canon.Lemmas.HigherCat.UnderlyingSegalZero
import Canon.Lemmas.InfinityCat.Proofs.SpacesTimesGamma
import Canon.Lemmas.InfinityCat.SpacesTimes.Proofs.PointedObjects
import Canon.Lemmas.Supplements.MoritaObjects.Basic
import Canon.Lemmas.PointedMorita.Proofs.CompleteCells

/-!
# The Morita category of pointed spaces needs no completion

The composite algebras in pointed spaces are complete.  So their completion has the same objects,
the algebras in pointed spaces.

## Main results

* `Supplements.MoritaPair.exists_presentation`: the pointed side of a `MoritaPair` presents the
  pointed Morita category of spaces.
* `Supplements.MoritaPair.isWeakEquivalence_foldCounit`
* `Supplements.MoritaPair.isWeakEquivalence_completion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace Supplements.MoritaPair

variable {n : ℕ} (P : MoritaPair n)

/-- Spaces under product, as constant rows, are compatible with small colimits. -/
theorem isCompatibleRows_spacesTimes {K : SSet.{u + 1}} (hK : ∀ d, Small.{u} (K.obj d)) :
    IsCompatibleRows K (constRows 0 SpacesTimes.proj.{u}) :=
  ⟨SpacesTimes.isCompatibleWithColimitsOfShape_proj hK, fun _ => ⟨𝟙 _,
    (Category.id_comp _).trans (Category.comp_id _).symm, fun _ _ hx => hx⟩⟩

/-- The composite algebras in pointed spaces and their completion present the pointed Morita
category of spaces under product, which has sifted colimits. -/
theorem exists_presentation : ∃ Q : PointedPresentation SpacesTimes.gamma.{0} n P.source,
    Q.algebras = P.pointed ∧ Q.HasSiftedColimits := by
  have h := SpacesTimes.isPointedObjects_memberProduct.{0}
  have hP {K : SSet.{1}} (hK : ∀ d, Small.{0} (K.obj d)) := isCompatibleRows_spacesTimes hK
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{1}
  have hA : IsAlgRows (constRows 0 PointedTimes.proj.{0}) n P.pointed :=
    (isAlgRows_constRows_zero_iff _ n _).2 ⟨P.pointedι, P.isEmbedding_pointedι⟩
  have hc := isCompatibleRows_pointed (π' := constRows 0 PointedTimes.proj.{0})
    (U := (Functor.const _).map PointedTimes.forget) hk₀ SpacesTimes.isRowPresentation_gamma.1
    (fun _ => h) (hP (small_nDelta 1))
  obtain ⟨ι, hι⟩ := id hA
  exact ⟨{
    rows := _
    pointedRows := _
    proj := constRows 0 SpacesTimes.proj
    pointedProj := constRows 0 PointedTimes.proj
    forget := (Functor.const _).map PointedTimes.forget
    algebras := P.pointed
    embedding := ι
    completion := P.sourceCompletion
    isRowPresentation := SpacesTimes.isRowPresentation_gamma
    isPointedMoritaRows := ⟨fun _ => h, fun D r ⟨t, sq⟩ =>
      hasGoodRelativeTensorProducts_of_isCompatible sq h.1 (fun _ he =>
        IsCoCartesianEdge.app_of_isPullback sq h.1.isCoCartesianFibration he) hc.1,
      P.pointed, P.sourceCompletion, hA, P.isCompletion_source⟩
    isAlgRowsEmbedding := hι
    isCompletion := P.isCompletion_source }, rfl, fun K hK _ => hP hK⟩

/-- The objects of the underlying fold Segal space are the algebras. -/
theorem isWeakEquivalence_foldCounit :
    IsWeakEquivalence (P.foldCounit.app (op (zeroIndex n))) := by
  obtain ⟨Q, hQ, -⟩ := P.exists_presentation
  have hk := Q.kanComplex_algebras (1 : ℕ)
  rw [hQ] at hk
  change IsWeakEquivalence (((underlyingSegalCounit (n + 1)).app (P.pointed.obj (1 : ℕ))).app
    (op ((appendZeroFunctor n 1).obj (zeroIndex n))))
  rw [ComplementaryLemmas.appendZeroFunctor_obj_zeroIndex]
  exact isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) _ hk

/-- **The algebras in pointed spaces are complete**: the Morita category has the same objects. -/
theorem isWeakEquivalence_completion (hn : 1 ≤ n) :
    IsWeakEquivalence (P.completion.app (op (zeroIndex n))) := by
  obtain ⟨Q, hQ, hS⟩ := P.exists_presentation
  have hc := PointedPresentation.isCompleteNFoldSegal_underlyingSegal_algebras hS hn
    SpacesTimes.isSymmetricMonoidalComplete_gamma (1 : ℕ)
  rw [hQ] at hc
  exact ((hc.isCompletion_iff _).1 (P.isCompletion_source _)).2 _

end Supplements.MoritaPair
