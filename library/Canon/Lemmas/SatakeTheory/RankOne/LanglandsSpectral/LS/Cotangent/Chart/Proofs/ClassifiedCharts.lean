import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategoryFibres
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategoryMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ChartFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.GluedDeformations

/-!
# Deformations on opens classified through the point

On an open of a curve the maps to the points of local systems through a given point classify the
deformations of the bundle: the deformations of the inverse image of a bundle with connection are
cofibred in groupoids over vector spaces and map to the deformations of the restricted point by a
weak equivalence on fibres, compatibly with restriction to smaller opens.

## Main results

* `LanglandsSpectral.leftFibrations_nerveMap_forget_bundles`
* `LanglandsSpectral.IsPointFamily.isWeakEquivalence_classify`
* `LanglandsSpectral.IsPointFamily.exists_classify_restriction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]

/-- Bundles with connection are cofibred in groupoids over algebras. -/
theorem leftFibrations_bundleAlgebras : SSet.leftFibrations (nerveMap (bundleAlgebras U H)) :=
  leftFibrations_nerveMap_of_existsUnique _ (fun a _ f => a.exists_lift f)
    fun φ _ g w h => LocalSystemPoint.existsUnique_factor φ g w h

/-- **Deformations of a bundle with connection are cofibred in groupoids over modules.** -/
theorem leftFibrations_nerveMap_forget_bundles {K : CommAlgCat.{u} k}
    {B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (hB : (bundleAlgebras U H).obj B = K) :
    SSet.leftFibrations (nerveMap (ObjectDeformation.forget K (bundleAlgebras U H) B)) :=
  ObjectDeformation.leftFibrations_nerveMap_forget hB (fun a _ f => a.exists_lift f)
    fun φ _ g w h => LocalSystemPoint.existsUnique_factor φ g w h

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : PointLift A BG ψ hρX} {i : U ⟶ X}

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- The restricted point lies over the constant simplicial algebra. -/
theorem PointLift.proj_restrictPoints (S : PointLift A BG ψ hρX) (i : U ⟶ X) :
    (localSystems U BG).proj.app _ ((restrictPoints BG i).app _ S.point) =
      CotangentSpacePoint.pointVertex A.toBunPoint.algebra :=
  (congrArg (fun φ : (localSystems X BG).points ⟶ animatedAlgebras k => φ.app (op ⦋0⦌) S.point)
    (restrictPoints_proj BG i)).trans S.proj_point

variable [IsOpenImmersion i.left]
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U BG).points} (hg : IsPointFamily hρXc S i g)

/-- The map to the deformations of the restricted point. -/
abbrev IsPointFamily.classify :=
  ObjectDeformation.classify A.toBunPoint.algebra (bundleAlgebras U H)
    (LocalSystemPoint.restrictObj i A) hg.proj hg.app_point rfl

/-- **It is a weak equivalence on fibres over modules.** -/
theorem IsPointFamily.isWeakEquivalence_classify
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (a : (nerve (ModuleCat.{u} A.toBunPoint.algebra) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (bundleAlgebras U H)
        (LocalSystemPoint.restrictObj i A))))
      (F := deformationsOver A.toBunPoint.algebra (localSystems U BG)
        ((restrictPoints BG i).app _ S.point))
      (w := nerveMap (constModules A.toBunPoint.algebra))
      hg.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U H)
        (LocalSystemPoint.restrictObj i A) hg.proj hg.app_point rfl) rfl (a := a)) :=
  ObjectDeformation.isWeakEquivalence_fibrePushforward_classify rfl hg.proj hg.app_point
    leftFibrations_bundleAlgebras (hg.isWeakEquivalence_fibrePushforward hψ) a

variable {U' : Over (Spec (CommRingCat.of k))} [IsSeparated U'.hom]
  [SmoothOfRelativeDimension 1 U'.hom] (j : U' ⟶ U) [IsOpenImmersion (j ≫ i).left]
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points} (hg' : IsPointFamily hρXc S (j ≫ i) g')

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 U'.hom] [IsOpenImmersion i.left] [IsOpenImmersion (j ≫ i).left] in
/-- The restrictions of the point to nested opens agree. -/
theorem PointLift.restrictPoints_app (S : PointLift A BG ψ hρX) :
    (restrictPoints BG j).app _ ((restrictPoints BG i).app _ S.point) =
      (restrictPoints BG (j ≫ i)).app _ S.point :=
  congrArg (fun φ : (localSystems X BG).points ⟶ (localSystems U' BG).points =>
    φ.app (op ⦋0⦌) S.point) (restrictPoints_comp BG j i)

/-- **The maps on nested opens are compatible**: restriction of deformations of the points
follows restriction of deformations of the bundles, changed at the inverse image of `A`, up to a
homotopy over simplicial modules. -/
theorem IsPointFamily.exists_classify_restriction :
    ∃ (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
        LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
      (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
      (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj (j ≫ i) A)
      (hr : L ⋙ bundleAlgebras U' H = bundleAlgebras U H),
      θ.hom.app (LocalSystemPoint.restrictObj i A) =
        (restrictTransIso j i A).hom ≫ eqToHom hL.symm ∧
      (∀ c, ∃ h, (bundleAlgebras U' H).map (θ.hom.app c) = eqToHom h) ∧
      ∃ h : (nerve (ObjectDeformation A.toBunPoint.algebra (bundleAlgebras U H)
            (LocalSystemPoint.restrictObj i A)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
            ((restrictPoints BG (j ≫ i)).app _ S.point)).left,
        SSet.ι₀ ≫ h = hg.classify ≫ (deformationsMap
          (mappingFibration.precomp (chartDeRhamMap j) BG.obj) (S.restrictPoints_app j)).left ∧
        SSet.ι₁ ≫ h = nerveMap (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hr hL) ≫
          hg'.classify ∧
        h ≫ (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
            ((restrictPoints BG (j ≫ i)).app _ S.point)).hom =
          fst _ _ ≫ nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (bundleAlgebras U H)
            (LocalSystemPoint.restrictObj i A)) ≫ nerveMap (constModules A.toBunPoint.algebra) := by
  obtain ⟨L, θ, hL, hr, hθ, hover, Hh, h₀, h₁, hH, hstat⟩ := hg.exists_restriction j hg'
  exact ⟨L, θ, hL, hr, hθ, hover, ObjectDeformation.exists_classify_homotopy L hr hL hg.proj
    hg'.proj hg.app_point hg'.app_point (mappingFibration.precomp (chartDeRhamMap j) BG.obj)
    (S.restrictPoints_app j) Hh h₀ h₁ hH hstat rfl rfl⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
