import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ClassifiedCharts

/-!
# Restriction of classified deformations to an open of two opens

An open inside another is reached by the inclusion and by the composite, which agree.  The maps
to the deformations of the restricted points are compatible with restriction along the inclusion,
and the isomorphism of inverse images there commutes with the maps to the bundle.

## Main results

* `LanglandsSpectral.IsPointFamily.exists_classify_restriction_of_eq`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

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
  {S : PointLift A BG ψ hρX} {i : U ⟶ X} [IsOpenImmersion i.left]
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U BG).points} (hg : IsPointFamily hρXc S i g)
  {U' : Over (Spec (CommRingCat.of k))} [IsSeparated U'.hom]
  [SmoothOfRelativeDimension 1 U'.hom] (j : U' ⟶ U) {i' : U' ⟶ X} [IsOpenImmersion i'.left]
  (h : j ≫ i = i')
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points} (hg' : IsPointFamily hρXc S i' g')

include h in
omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U'.hom]
    [SmoothOfRelativeDimension 1 U'.hom] [IsOpenImmersion i.left] [IsOpenImmersion i'.left] in
/-- Restriction in two steps of the point is its restriction. -/
theorem PointLift.restrictPoints_app_of_eq (S : PointLift A BG ψ hρX) :
    (restrictPoints BG j).app _ ((restrictPoints BG i).app _ S.point) =
      (restrictPoints BG i').app _ S.point := by
  subst h
  exact S.restrictPoints_app j

/-- **The maps on an open and a smaller one are compatible**, with an isomorphism of inverse
images that commutes with the maps to the bundle. -/
theorem IsPointFamily.exists_classify_restriction_of_eq :
    ∃ (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
        LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
      (θ : LocalSystemPoint.restrict U' U j _ ≅ L)
      (hL : L.obj (LocalSystemPoint.restrictObj i A) = LocalSystemPoint.restrictObj i' A)
      (hr : L ⋙ bundleAlgebras U' H = bundleAlgebras U H),
      (∀ c, ∃ h, (bundleAlgebras U' H).map (θ.hom.app c) = eqToHom h) ∧
      (θ.hom.app (LocalSystemPoint.restrictObj i A) ≫ eqToHom hL).toBunHom.torsor.hom ≫
          (LocalSystemPoint.restrictMap j (LocalSystemPoint.restrictObj i A)).hom ≫
            (LocalSystemPoint.restrictMap i A).hom =
        (LocalSystemPoint.restrictMap i' A).hom ∧
      ∃ h' : (nerve (ObjectDeformation A.toBunPoint.algebra (bundleAlgebras U H)
            (LocalSystemPoint.restrictObj i A)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
            ((restrictPoints BG i').app _ S.point)).left,
        SSet.ι₀ ≫ h' = hg.classify ≫ (deformationsMap
          (mappingFibration.precomp (chartDeRhamMap j) BG.obj)
            (S.restrictPoints_app_of_eq j h)).left ∧
        SSet.ι₁ ≫ h' = nerveMap (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hr hL) ≫
          hg'.classify ∧
        h' ≫ (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
            ((restrictPoints BG i').app _ S.point)).hom =
          fst _ _ ≫ nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (bundleAlgebras U H)
            (LocalSystemPoint.restrictObj i A)) ≫
              nerveMap (constModules A.toBunPoint.algebra) := by
  subst h
  obtain ⟨L, θ, hL, hr, hθ, hover, h'⟩ := hg.exists_classify_restriction j hg'
  refine ⟨L, θ, hL, hr, hover, ?_, h'⟩
  have e : θ.hom.app (LocalSystemPoint.restrictObj i A) ≫ eqToHom hL =
      (restrictTransIso j i A).hom := by
    rw [hθ]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))
  exact (congrArg (fun m : LocalSystemPoint.restrictObj j (LocalSystemPoint.restrictObj i A) ⟶
    LocalSystemPoint.restrictObj (j ≫ i) A => m.toBunHom.torsor.hom ≫ _ ≫ _) e).trans
      (restrictTransIso_hom j i A)

end SatakeTheory.RankOne.LanglandsSpectral

end
