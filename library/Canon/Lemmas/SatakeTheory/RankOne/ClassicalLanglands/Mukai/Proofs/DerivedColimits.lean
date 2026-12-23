import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Proofs.KFlatStable

/-!
# Colimits and pushforwards in the derived categories of quasi-coherent sheaves

In every family of derived categories of quasi-coherent sheaves over quasi-compact separated
schemes the derived category of a scheme has all small colimits, being equivalent to the derived
infinity-category of its quasi-coherent modules, and derived pullback along every morphism has a
right adjoint.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.hasColimitsOfShape_derivedQCoh`.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_derivedPullback_adjunction`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.IsDerivedQCohFamily

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- **The derived category of a quasi-compact separated scheme has all small colimits.** -/
theorem hasColimitsOfShape_derivedQCoh {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
    {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)
    (X : P.FullSubcategory) [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
    {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (familyValue q X : SSet.{u + 1}) := by
  have := h.quasicategory_derivedQCoh X
  have : Quasicategory (derivedInfinityCategory (Modules.qcProp X.obj.left).FullSubcategory) :=
    quasicategory_derivedInfinityCategory _
  obtain ⟨e, -, -, g, h₁, h₂⟩ := Modules.exists_isEquivalence_kFlat_derivedInfinityCategory
    (h.isLocalizationAt_modelLocalization X)
  exact IsEquivalence.hasColimitsOfShape (F := g)
    ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
    fun d => exists_isColimitCocone_derived_of_small hK d

/-- **Derived pullback along every morphism has a right adjoint.** -/
theorem exists_derivedPullback_adjunction [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
    {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
    {q : E ⟶ operatorBase (quasicompactSeparated S)} [InnerFibration q]
    (h : IsDerivedQCohFamily (quasicompactSeparated S) L q) (hq : IsCoCartesianFibration q)
    {X Y : (quasicompactSeparated S).FullSubcategory} (f : Y ⟶ X) :
    ∃ (F : derivedQCat (q := q) X ⟶ derivedQCat Y) (R : derivedQCat (q := q) Y ⟶ derivedQCat X),
      IsFamilyPullback q f F.hom ∧ Nonempty (InfinityCat.Adjunction F R) := by
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (operatorBase.edge f (𝟙 (FinPtd.of 1)))
  obtain ⟨R, hR⟩ := IsFamilyPullback.exists_isDerivedPushforward h.modelLocalization
    h.isLocalizationAt_modelLocalization
    (fun f F hF => IsFamilyPullback.areNaturallyEquivalent_modelLocalization hF h)
    (F := ObjectProperty.homMk F) hF
  exact ⟨_, R, hF, hR⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.IsDerivedQCohFamily
