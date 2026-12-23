import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.AffineDerivedPushforward
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.AffinePushforward

/-!
# Pushforward along an affine morphism on stacks, in derived categories

When sheaves on the stack of a scheme are its derived category, their homotopy category is the
derived category of quasi-coherent modules.  Under these equivalences pushforward along the stack
map of an affine morphism is the functor of the exact direct image of quasi-coherent modules.

## Main definitions and results

* `DerivedGeometry.Prestack.homotopyEquivalenceOfScheme`: the equivalence.
* `DerivedGeometry.Prestack.nonempty_iso_pushforward_of_isAffineHom`: pushforward on complexes.
* `DerivedGeometry.Prestack.nonempty_iso_mapDerivedCategory`: pushforward on derived categories.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  {S : Scheme.{u}} {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated S)}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated S)) ⟶ E}
  (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated S) L q)

/-- The homotopy category of the sheaves on the stack of a scheme is the derived category of
quasi-coherent modules. -/
def homotopyEquivalenceOfScheme {Z : Prestack k}
    (X : (Scheme.quasicompactSeparated S).FullSubcategory) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left]
    [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
    {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hX : InfinityCat.IsEquivalence uX) :
    hoFunctor.obj (QCoh Z : SSet.{u + 1}) ≌
      DerivedCategory (Scheme.Modules.qcProp X.obj.left).FullSubcategory :=
  haveI := isEquivalence_hoFunctor_map hX
  (hoFunctor.map uX).toFunctor.asEquivalence.symm.trans (h.homotopyEquivalence X)

variable [InnerFibration q] (hM : IsCoCartesianFamily (moduleFamilyProj k))
  (F : Over S ⥤ Prestack k) {X Y : (Scheme.quasicompactSeparated S).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
  [CompactSpace Y.obj.left]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp Y.obj.left).FullSubcategory]
  (f : Y ⟶ X) [IsAffineHom f.hom.left]

variable {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
  {uY : (Scheme.familyValue q Y : SSet.{u + 1}) ⟶ (QCoh (F.obj Y.obj) : SSet.{u + 1})}
  (hX : InfinityCat.IsEquivalence uX) (hY : InfinityCat.IsEquivalence uY)
  {F₁ : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ Scheme.familyValue q Y}
  (hF₁ : Scheme.IsFamilyPullback q f F₁)
  (hp : AreNaturallyEquivalent (F₁ ≫ uY) (uX ≫ underlyingPullback (F.map f.hom)))
  {G : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
    underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) G)

include hF₁ hp adj in
/-- **Pushforward along an affine morphism on stacks is direct image**, on complexes of
quasi-coherent modules. -/
theorem nonempty_iso_pushforward_of_isAffineHom :
    Nonempty (DerivedCategory.Q ⋙ (homotopyEquivalenceOfScheme h Y hY).inverse ⋙
        (hoFunctor.map G.hom).toFunctor ⋙ (homotopyEquivalenceOfScheme h X hX).functor ≅
      (Scheme.Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q) := by
  obtain ⟨R, ⟨aR⟩, hR⟩ := exists_rightAdjoint_schemes hM F h f hX hY
    (F₁ := ObjectProperty.homMk F₁) hp adj
  have := h.quasicategory_derivedQCoh X
  have := h.quasicategory_derivedQCoh Y
  have := fun Z : Prestack k => (underlyingQCat (qcohMonoidal hM Z)).property
  have := isEquivalence_hoFunctor_map hX
  have := isEquivalence_hoFunctor_map hY
  obtain ⟨i⟩ := h.nonempty_iso_pushforward_of_isAffineHom f (ObjectProperty.homMk F₁) R aR hF₁
  obtain ⟨j⟩ := hR.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at j
  let U := (hoFunctor.map uX).toFunctor.asEquivalence
  exact ⟨Functor.isoWhiskerLeft DerivedCategory.Q
    (Functor.isoWhiskerLeft (h.homotopyEquivalence Y).inverse
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight j.symm (U.inverse ⋙ (h.homotopyEquivalence X).functor) ≪≫
        Functor.associator (hoFunctor.map R.hom).toFunctor U.functor _ ≪≫
        Functor.isoWhiskerLeft (hoFunctor.map R.hom).toFunctor
          ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight U.unitIso.symm _ ≪≫ Functor.leftUnitor _))) ≪≫ i⟩

include hF₁ hp adj in
/-- **Pushforward along an affine morphism on stacks is direct image**, on derived categories. -/
theorem nonempty_iso_mapDerivedCategory
    [PreservesFiniteLimits (Scheme.Modules.qcPushforward f.hom.left)]
    [PreservesFiniteColimits (Scheme.Modules.qcPushforward f.hom.left)] :
    Nonempty ((homotopyEquivalenceOfScheme h Y hY).inverse ⋙
        (hoFunctor.map G.hom).toFunctor ⋙ (homotopyEquivalenceOfScheme h X hX).functor ≅
      (Scheme.Modules.qcPushforward f.hom.left).mapDerivedCategory) := by
  obtain ⟨i⟩ := nonempty_iso_pushforward_of_isAffineHom h hM F f hX hY hF₁ hp adj
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    (DerivedCategory.Q ⋙ (homotopyEquivalenceOfScheme h Y hY).inverse ⋙
      (hoFunctor.map G.hom).toFunctor ⋙ (homotopyEquivalenceOfScheme h X hX).functor)
    ((Scheme.Modules.qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q) _ _ i⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
