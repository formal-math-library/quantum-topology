import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PairTorsorsPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.TorsorClasses

/-!
# The transported family restricts to the torsor

Paired with the points of `A × V`, the map to the classifying stack of the transported torsors of
a formal section is the map of the torsor on `A × V` itself.

Original citation: Mazur, Messing, Universal extensions and one dimensional crystalline cohomology.
See more: Gaitsgory, Rozenblyum, Crystals and D-modules, arXiv:1111.2087, 6.1.1; Cais, Canonical
extensions of Néron models of Jacobians, arXiv:0909.1849, Section 2.

## Main results

* `LanglandsSpectral.RankOne.isTorsorMap_reductionPair`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open LanglandsSpectral (SchemePoint)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.Smooth k (LaurentPolynomial k)]
  {A V : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
  [IsCommMonObj A]
  [Smooth A.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _} {Z : Prestack k}
  {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}

/-- **The transported family at the pairs of points of `A × V` is the map of the torsor.** -/
theorem isTorsorMap_reductionPair
    {fT : Prestack.prod (F.obj V) (LanglandsStatement.schemeDeRham A) ⟶ Z}
    (hfT : AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) (θ.app V) ≫ fT.hom).left
      (pairTorsorsMap S he₀ ≫ ψ).left)
    {g : F.obj A ⟶ LanglandsStatement.schemeDeRham A} (hg : IsReduction θ g) :
    IsTorsorMap θ ψ E (reductionPair V g ≫ fT) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have hq := leftFibrations.isCoCartesianFibration Z.property
  obtain ⟨τ, hτ⟩ := exists_pairTorsors_natTrans S he₀
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (pointPairs A V)) hfT
  have hL : nerveMap (pointPairs A V) ≫ (pairPointsMap (A := A) (θ.app V) ≫ fT.hom).left =
      (θ.app (A ⊗ V) ≫ (reductionPair V g ≫ fT).hom).left :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fT.hom.left)
      (comp_reductionPair hg).symm)).trans (Category.assoc _ _ _)
  have hR : nerveMap (pointPairs A V) ≫ (pairTorsorsMap S he₀ ≫ ψ).left =
      (nerveMap (pointPairs A V) ≫ nerveMap (pairTorsors S he₀)) ≫ ψ.left :=
    (Category.assoc _ _ _).symm
  have h₂ : AreNaturallyEquivalentOver Z.obj.hom
      ((nerveMap (pointPairs A V) ≫ nerveMap (pairTorsors S he₀)) ≫ ψ.left)
      (nerveMap (pointTorsors E) ≫ ψ.left) :=
    LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_of_natTrans
      (LocallyTrivialTorsor.forget k _) Z.property ψ τ
      (d := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj (A ⊗ V))) rfl rfl
      (hτ.trans (eqToHom_refl _ rfl).symm)
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    ((congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) hL hR).mp h₁) h₂

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
