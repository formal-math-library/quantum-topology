import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SpecEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LiftedSchemeStacks

/-!
# Line classes of schemes in the sheaves on their stacks

Equivalences of the derived categories of schemes with the sheaves on their stacks send an
invertible sheaf in degree zero to a class of sheaves, injectively, multiplicatively and naturally.

## Main results

* `LanglandsSpectral.RankOne.exists_lineClasses_schemeStack`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}

/-- **Line classes in the sheaves on stacks**: the homomorphisms, with the class of the image of
an invertible sheaf in degree zero. -/
theorem exists_lineClasses_schemeStack (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (h : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    {u : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.familyValue q X : SSet.{u + 1}) ⟶
      (QCoh (F.obj X.obj) : SSet.{u + 1})}
    {Φ : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (QCohTensor (F.obj X.obj) : SSet.{u + 1})}
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ pullback (F.map f.hom)))
    (huc : ∀ X, ∃ w : (Scheme.familyValue q X : SSet.{u + 1}) ⟶
        (Scheme.schemeFibre q X : SSet.{u + 1}),
      w ≫ (Scheme.schemeFibre q X).ι = (Scheme.familyValue q X).ι ∧
        u X ≫ (QCoh (F.obj X.obj)).ι = w ≫ Φ X) :
    ∃ ψ : ∀ X : (qcsSchemes k).FullSubcategory,
        X.obj.left.LineClass →* SheafClasses (F.obj X.obj),
      (∀ X, Function.Injective (ψ X)) ∧
      (∀ (X : (qcsSchemes k).FullSubcategory) (N : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (F.obj X.obj) N →
        ∃ a, ψ X a = sheafClass N) ∧
      (∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
        ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a)) ∧
      ∀ (X : (qcsSchemes k).FullSubcategory) (M : X.obj.left.Modules) (hMi : M.IsInvertible)
        (c : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌),
        Scheme.IsPlacedSheaf q L M 0 c →
          sheafClass ((u X).app _ c) = ψ X (Scheme.LineClass.mk M hMi) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψ, hψs, hψn, hψu⟩ := exists_lineClassHom hM F η
    (fun R => exists_isEquivalence_spec R (isDerivedStack_spec hT _) _ (hη _)) h Φ hΦ hn
  refine ⟨ψ, hψ, hψs, hψn, fun X M hMi c hc => ?_⟩
  obtain ⟨w, hw, hwu⟩ := huc X
  exact hψu X M hMi c ((w.app (op ⦋0⦌)) c) _ hc
    (congrArg (fun g => g.app (op ⦋0⦌) c) hw) (congrArg (fun g => g.app (op ⦋0⦌) c) hwu)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
