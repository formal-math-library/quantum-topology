import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.NaturalLineOperation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.DescentWeight

/-!
# The classes at torsors on a curve are the lines or their inverses

The classes of the pullbacks of a generating line bundle of the classifying stack at the torsors
of schemes are natural in the lines of the torsors, so they are one power of the line on a curve;
every class being of this form up to inversion, the power is the first or its inverse.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 09NT.

## Main results

* `LanglandsSpectral.RankOne.exists_sign_classifiedClasses`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.Smooth k (LaurentPolynomial k)]
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) {Z : Prestack k}
  {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (LaurentPolynomial k) ζ)
  {ψt : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
  (hψt : AreNaturallyEquivalentOver Z.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψt).left
      ζ.left)
  {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
  (hψi : ∀ X, Function.Injective (ψ X))
  (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
    ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L)
  {β : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass → X.obj.left.LineClass}
  (hβ : ∀ (X : (qcsSchemes k).FullSubcategory) (P : SchemeTorsor (multiplicativeGroup k) X.obj)
    (g : F.obj X.obj ⟶ Z), IsTorsorMap η ψt P g →
      ψ X (β X (Scheme.LineClass.mk _ P.isInvertible_characterLine)) =
        pullbackClass g (sheafClass L))
  (hβn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
    β Y (Scheme.LineClass.along f.hom a) = Scheme.LineClass.along f.hom (β X a))
  (hβ1 : ∀ X : (qcsSchemes k).FullSubcategory, β X 1 = 1)

include hη hζ hψt hψi hψn hL hβ hβn hβ1 in
/-- **On a curve the classes are the lines or their inverses.** -/
theorem exists_sign_classifiedClasses (X : (qcsSchemes k).FullSubcategory)
    [IsSmoothProjectiveCurve X.obj.hom] (x : 𝟙_ (qcsSchemes k).FullSubcategory ⟶ X) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∀ a : X.obj.left.LineClass, β X a = a ^ n := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.obj.hom
  obtain ⟨n, hn⟩ := exists_zpow_of_natural hβn hβ1 X x
  refine ⟨n, ?_, hn⟩
  obtain ⟨a, ha⟩ := exists_lineClass_forall_zpow_eq X.obj.hom
  obtain ⟨P, g, hg, h⟩ := exists_isTorsorMap_pullbackClass_eq hη hζ hψt hψn hL X a
  refine ha (Scheme.LineClass.mk _ P.isInvertible_characterLine) n ?_
  rcases h with h | h
  · exact Or.inl ((hn _).symm.trans (hψi X ((hβ X P g hg).trans h)))
  · exact Or.inr ((hn _).symm.trans (hψi X ((hβ X P g hg).trans h)))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
