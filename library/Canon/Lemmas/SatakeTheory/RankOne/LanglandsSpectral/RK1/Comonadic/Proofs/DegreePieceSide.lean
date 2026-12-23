import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.AtlasSplitCounit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.SplitComonadTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmDescent

/-!
# The comonadic side of the D-modules on one degree of the Picard stack

Let a prestack `P` have the D-modules of `W × B𝔾ₘ`, as the part of one degree of the Picard stack
of a curve has those of the Jacobian times `B𝔾ₘ`, and let `l` be an equivalence from sheaves on
`U` to D-modules on `W`, as the transform of the universal extension.  Then pullback along the
atlas, followed by the inverse of `l`, is a colimit-preserving, conservative left adjoint from
`D(P)` to sheaves on `U` that preserves split totalisations, and its counit is split by the
desuspension: it is the comonadic side of one component of the Fourier transform.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.exists_splitComonadic_timesGm`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry SSet
open Simplicial InfinityCat InfinityFoundations DerivedGeometry ClassicalLanglands
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **The comonadic side of one component**: the functor `f'` from D-modules on `P`, those of
`W × B𝔾ₘ` by `G`, to sheaves on `U`, that corresponds to the atlas under `G` and `l`, with the
properties asked of it by `isEquivalence_of_derivedPoint`. -/
theorem exists_splitComonadic_timesGm (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [LocallyOfFiniteType W.hom]
    [IsSeparated W.hom]
    (hW : ∃ h : Quasicategory (QCoh (schemeTimesGm W).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh (schemeTimesGm W).deRham : SSet.{u + 1}) h)
    {P : ClassicalPrestack k} {G : P.toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory}
    (hG : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback G)) {U : Prestack k}
    {hE₀ : Quasicategory (QCoh P.deRham : SSet.{u + 1})}
    {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})}
    {hY₀ : Quasicategory (QCoh (schemePrestack W).deRham : SSet.{u + 1})}
    {l : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩} (hl : InfinityCat.IsEquivalence l.hom) :
    ∃ (f' : (⟨_, hE₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hC₀⟩)
      (g' : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE₀⟩) (adj₂ : Bicategory.Adjunction f' g'),
      AreNaturallyEquivalent (ClassicalPrestack.dmodPullback G ≫ f'.hom ≫ l.hom)
        (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) ∧
      SSet.PreservesSmallColimits.{u} f'.hom ∧ IsConservative f'.hom ∧
      (∀ V : CosimplicialObjectIn (QCoh P.deRham : SSet.{u + 1}), IsFSplit f'.hom V →
        HasPreservedTotalization f'.hom V) ∧
      (letI : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
        hoPreadditive (isStableCategory_qcoh U)
      ∃ (M' : ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
          ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory)
        (ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f'))
        (w' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0),
        M'.Full ∧ M'.Faithful ∧ M'.PreservesZeroMorphisms ∧
        (∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting) ∧
        ∀ x z, IsShift (QCoh U : SSet.{u + 1}) (-1) x z →
          Nonempty (M'.obj (Truncated.HomotopyCategory.mk x) ≅ Truncated.HomotopyCategory.mk z)) :=
          by
  obtain ⟨hD₀, hDp⟩ := hW
  let D : SSet.QCat.{u + 1} := ⟨_, hD₀⟩
  let E : SSet.QCat.{u + 1} := ⟨_, hE₀⟩
  let G₀ : D ⟶ E := ObjectProperty.homMk (ClassicalPrestack.dmodPullback G)
  obtain ⟨-, -, Ginv, h₁, h₂⟩ := hG
  let a : E ⟶ D := ObjectProperty.homMk Ginv
  have ha : InfinityCat.IsEquivalence a.hom := ⟨hE₀, hD₀, G₀.hom, h₂.symm, h₁.symm⟩
  obtain ⟨hcons, q, ⟨adj⟩, -⟩ := exists_comonadicAdjunction_schemeToTimesGm W hDp
    (hasSmallFillers_qcoh_deRham_schemePrestack W)
  obtain ⟨f', g', adj₂, hsq, hcol, hc, ht, hr⟩ := exists_splitComonadic_of_equivalences.{u}
    (isStableCategory_qcoh U) (isCocomplete_qcoh U)
    (isStableCategory_qcoh (schemePrestack W).deRham) adj
    (preservesSmallColimits_underlyingPullback_field _) hcons
    (hasPreservedTotalization_dmodPullback_schemeToTimesGm W)
    (exists_splitting_counit_schemeToTimesGm hm W (TwoCells.homotopyAdjunction adj)) ha hl
  refine ⟨f', g', adj₂, ?_, hcol, hc, ht, hr⟩
  refine ((hsq.comp_left (ClassicalPrestack.dmodPullback G)).trans ?_)
  have h := (h₁.comp_right (ClassicalPrestack.dmodPullback (schemeToTimesGm W))).symm
  simp only [Category.id_comp, Category.assoc] at h
  exact h

end SatakeTheory.RankOne.LanglandsSpectral

end
