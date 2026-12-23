import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.CurveClassifying
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.LocalSystemsModel

/-!
# The multiplicative bundle of a formal section restricts to the universal bundle

Let a formal section on `A × V` restrict along a curve `f : X ⟶ A` to a connection, and let a map
from the derived stack of `V` to the local systems classify the bundles of the connection.  Then
a line bundle on `pt/𝔾ₘ` gives a multiplicative line bundle on `V̂ × A_dR` whose restriction along
`f` is the universal bundle along the map.

See more: Laumon, *Transformation de Fourier généralisée*, §2; Gaitsgory–Raskin, Proof of the
geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.pullbackClass_transportedFamily_curve`: the restriction along the curve.
* `LanglandsSpectral.exists_multiplicativeBundle_curve`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration DeRhamCrystal
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A V : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  {S : Φ.FormalSection}
  {f : X ⟶ A} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
  {m : SchemeTorsor.MapOver (f ▷ V) P E} {c : P.ConnectionAlongFst}
  {Q Z : Prestack k} {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}
  {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f₁ : (schemeOrdinaryPoints k).obj V ⟶ (localSystems X Z).obj}
  {a : Q ⟶ localSystems X Z}

/-- **The transported family restricts along the curve to the universal bundle along a map
classifying the connection.** -/
theorem pullbackClass_transportedFamily_curve (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    (hc : IsCurveConnection S m c) (hZ : IsDerivedStack Z.obj)
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {fT : Prestack.prod Q (schemeDeRham A) ⟶ Z}
    (hfT : AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) θ ≫ fT.hom).left
      (pairTorsorsMap S he₀ ≫ ψ).left)
    (hf₁ : IsClassifyingFamily (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f₁)
    (ha : AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ ≫ a.hom).left f₁.left)
    (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (prodDeRhamMap Q f) (pullbackClass fT (sheafClass L)) =
      pullbackClass (Prestack.prod.map a (𝟙 (schemeDeRham X)))
        (sheafClass (universalBundle L)) := by
  have h₁ := DFunLike.congr_fun (Prestack.pullbackClass_eq_of_areNaturallyEquivalentOver
    (f := (ObjectProperty.homMk (uncurry a.hom) : Prestack.prod Q (schemeDeRham X) ⟶ Z))
    (g := prodDeRhamMap Q f ≫ fT)
    (areNaturallyEquivalentOver_uncurry_curveFamily (ρ := ρ) (hρ := hρ) he₀ hc hρc hθ hZ
      hfT hf₁ ha)) (sheafClass L)
  rw [← prodMap_comp_universalLocalSystem, ← Prestack.pullbackClass_pullbackClass,
    ← Prestack.pullbackClass_pullbackClass] at h₁
  exact h₁.symm.trans (congrArg _ (Prestack.pullbackClass_sheafClass _ L))

/-- **The bundle on `V̂ × A_dR`**: a multiplicative line bundle that restricts along the curve to
the universal bundle along a map classifying the connection. -/
theorem exists_multiplicativeBundle_curve (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    (hc : IsCurveConnection S m c) (hζ : IsClassifyingStack k (LaurentPolynomial k) ζ)
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψ).left
        ζ.left)
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hf₁ : IsClassifyingFamily (CategoryOfElements.π
      ((Scheme.schemePoints (CommRingCat.of k)).obj V)) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (familyTorsors P c) f₁)
    (ha : AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ ≫ a.hom).left f₁.left)
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L) :
    ∃ T, Prestack.IsLineBundle (Prestack.prod Q (schemeDeRham A)) T ∧
      pullbackClass (prodDeRhamMap Q μ[A]) (sheafClass T) =
        pullbackClass (prodDeRhamMap Q (fst A A)) (sheafClass T) *
          pullbackClass (prodDeRhamMap Q (snd A A)) (sheafClass T) ∧
      pullbackClass (prodDeRhamMap Q f) (sheafClass T) =
        pullbackClass (Prestack.prod.map a (𝟙 (schemeDeRham X)))
          (sheafClass (universalBundle L)) := by
  obtain ⟨fT, hfT, hlines⟩ := exists_multiplicative_transportedFamily S he₀ hζ hθ ψ hψ
  obtain ⟨hline, hmul⟩ := hlines L hL
  refine ⟨(Prestack.underlyingPullback fT).app (op ⦋0⦌) L, hline, ?_, ?_⟩
  · rw [← Prestack.pullbackClass_sheafClass fT L]
    exact hmul
  · rw [← Prestack.pullbackClass_sheafClass fT L]
    exact pullbackClass_transportedFamily_curve he₀ hc hζ.2.1 hθ hρc hfT hf₁ ha L

end SatakeTheory.RankOne.LanglandsSpectral

end
