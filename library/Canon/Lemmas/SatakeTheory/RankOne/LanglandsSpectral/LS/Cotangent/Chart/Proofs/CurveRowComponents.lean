import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ChartComponentsRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.CurveRowCharts

/-!
# Components of the deformations on two charts through a point

On two coordinate charts and their intersection the deformations of the restricted point over a
vector space `V` have as components the rows of the adjoint bundle modulo derivatives tensored
with `V`, and restriction acts on them by restriction of rows.

## Main results

* `LanglandsSpectral.Internal.CurveRowCharts.exists_components`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat DeRhamCrystal
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open HopfAlgebra (AffineTorsor adjointComodule antipode)
open scoped TensorProduct

attribute [local instance] SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.rowsModule

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.Internal

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {S : PointLift A BG ψ hρX}
  {U U' : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom]
  {i : U ⟶ X} [IsOpenImmersion i.left] {i' : U' ⟶ X} [IsOpenImmersion i'.left]
  {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Algebra (Polynomial k) B] {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ U}
  {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ U'}
  {γ : B →ₐ[k] B'} {D : Derivation k B B} {D' : Derivation k B' B'} {e : B'}
  {r : AffineRestriction (restrictObj i A).toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  {r' : AffineRestriction (restrictObj i' A).toBunPoint.torsor
    (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U BG).points}
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points}
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)}
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
    r.torsor r'.torsor}

/-- **Restriction to an open inside another acts on components by restriction of rows.** -/
theorem isTensorComponentsMap_of_restriction [Algebra.FinitePresentation k H]
    [IsScalarTower k (Polynomial k) B] [Algebra.FormallyEtale (Polynomial k) B] [IsIso j]
    (jU : U' ⟶ U)
    (h : jU ≫ i = i') (hg : IsPointFamily hρXc S i g) (hg' : IsPointFamily hρXc S i' g')
    (w : algHomEquivSpec γ ≫ j = j' ≫ jU) (hD : D (algebraMap (Polynomial k) B Polynomial.X) = 1)
    (he : ∀ a, D' (γ a) = e * γ (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hA : (restrictObj i A).connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
    (hFr : F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ')
    (hb : ∀ j, HopfAlgebra.adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hres : IsRestrictionDatum jU h hg hg' F)
    {φ φ'}
    (hφ : IsRowComponents (A := restrictObj i A) D δ hb hδ hg.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U H) _ hg.proj
        hg.app_point rfl) φ)
    (hφ' : IsRowComponents (A := restrictObj i' A) D' δ' hb hδ' hg'.classify
      (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras U' H) _ hg'.proj
        hg'.app_point rfl) φ') :
    IsTensorComponentsMap (deformationsMap (mappingFibration.precomp (chartDeRhamMap jU) BG.obj)
        (S.restrictPoints_app_of_eq jU h))
      (ModuleCat.ofHom (rowClassesMap F (fun i l => antipode k (d l i)) hδ hδ' hFr)) φ φ' := by
  refine hres.elim fun L p => p.elim fun θ p => p.elim fun hL p => p.elim fun hr p =>
    p.2.2.elim fun h₀ h₀' => ?_
  exact isTensorComponentsMap_rowComponents (A := restrictObj i A) hD hδ hA hb hg.classify _
    (leftFibrations_nerveMap_forget_bundles rfl) hδ' L hr hL hg'.classify _
    (leftFibrations_deformationsOver (S.proj_restrictPoints i')) _ h₀ h₀'.1 h₀'.2.1 h₀'.2.2 w he
    p.1 p.2.1 hFr hφ hφ'

end Restriction

attribute [local instance] isSeparated_specHom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {S : PointLift A BG ψ hρX} {C : TwoChartCover X.hom}
  [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra (Polynomial k) C.toTwoChartCurve.A]

namespace CurveRowCharts

variable (P : CurveRowCharts hρXc S C) {n : ℕ} (d : Fin n → Fin n → H)

/-- The rows modulo derivatives on the first chart. -/
abbrev classes₀ : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra ((P.r₀.torsor.rows fun i l => antipode k (d l i)) ⧸
    LinearMap.range (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ₀))

/-- The rows modulo derivatives on the second chart. -/
abbrev classes₁ : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra ((P.r₁.torsor.rows fun i l => antipode k (d l i)) ⧸
    LinearMap.range (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ₁))

/-- The rows modulo derivatives on the intersection. -/
abbrev classes : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra ((P.r.torsor.rows fun i l => antipode k (d l i)) ⧸
    LinearMap.range (rowsDerivativeLinear (m := fun i l => antipode k (d l i)) P.hδ))

end CurveRowCharts

/-- The deformations of the point on the first chart. -/
abbrev deformationsFst (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom) :
    Over (nerve (SimplicialObject (ModuleCat.{u} A.toBunPoint.algebra)) : SSet.{u + 1}) :=
  deformationsOver A.toBunPoint.algebra
    (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) BG)
    ((restrictPoints BG C.ι₀).app _ S.point)

/-- The deformations of the point on the second chart. -/
abbrev deformationsSnd (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom) :
    Over (nerve (SimplicialObject (ModuleCat.{u} A.toBunPoint.algebra)) : SSet.{u + 1}) :=
  deformationsOver A.toBunPoint.algebra
    (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) BG)
    ((restrictPoints BG C.ι₁).app _ S.point)

/-- The deformations of the point on the intersection. -/
abbrev deformationsInter (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom) :
    Over (nerve (SimplicialObject (ModuleCat.{u} A.toBunPoint.algebra)) : SSet.{u + 1}) :=
  deformationsOver A.toBunPoint.algebra
    (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG)
    ((restrictPoints BG (chartInter C)).app _ S.point)

/-- Restriction of deformations from the first chart. -/
abbrev deformationsInl (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom) :
    deformationsFst S C ⟶ deformationsInter S C :=
  deformationsMap (mappingFibration.precomp (chartDeRhamMap (chartInl C)) BG.obj)
    (S.restrictPoints_app_of_eq (chartInl C) rfl)

/-- Restriction of deformations from the second chart. -/
abbrev deformationsInr (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom) :
    deformationsSnd S C ⟶ deformationsInter S C :=
  deformationsMap (mappingFibration.precomp (chartDeRhamMap (chartInr C)) BG.obj)
    (S.restrictPoints_app_of_eq (chartInr C) C.isPullback_ι.w.symm)

set_option maxHeartbeats 1600000 in
/-- **Components on the charts**, characterised by rows and compatible with restriction. -/
theorem CurveRowCharts.exists_components
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
    [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
    [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A] (P : CurveRowCharts hρXc S C) {n : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H))
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    let d := FDComod.coeff (adjointComodule k H) b
    ∃ (φ₀ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra, P.classes₀ d ⊗[A.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre (deformationsFst S C) ((constModules A.toBunPoint.algebra).obj V)))
      (φ₁ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra, P.classes₁ d ⊗[A.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre (deformationsSnd S C) ((constModules A.toBunPoint.algebra).obj V)))
      (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra, P.classes d ⊗[A.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre (deformationsInter S C) ((constModules A.toBunPoint.algebra).obj V))),
      IsTensorComponents (constModules A.toBunPoint.algebra) (P.classes₀ d) φ₀ ∧
      IsTensorComponents (constModules A.toBunPoint.algebra) (P.classes₁ d) φ₁ ∧
      IsTensorComponents (constModules A.toBunPoint.algebra) (P.classes d) φ ∧
      IsRowComponents (A := restrictObj C.ι₀ A) P.D₀ P.δ₀
        (FDComod.coact_basis (adjointComodule k H) b) P.hδ₀ P.hg₀.classify
        (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg₀.proj
          P.hg₀.app_point rfl)
        φ₀ ∧
      IsRowComponents (A := restrictObj C.ι₁ A) P.D₁ P.δ₁
        (FDComod.coact_basis (adjointComodule k H) b) P.hδ₁ P.hg₁.classify
        (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg₁.proj
          P.hg₁.app_point rfl)
        φ₁ ∧
      IsRowComponents (A := restrictObj (chartInter C) A) P.D P.δ
        (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
        (ObjectDeformation.classify_comp A.toBunPoint.algebra (bundleAlgebras _ H) _ P.hg.proj
          P.hg.app_point rfl)
        φ ∧
      IsTensorComponentsMap (deformationsInl S C)
        (ModuleCat.ofHom (rowClassesMap P.F₀ (fun i l => antipode k (d l i)) P.hδ₀ P.hδ P.hF₀r))
        φ₀ φ ∧
      IsTensorComponentsMap (deformationsInr S C)
        (ModuleCat.ofHom (rowClassesMap P.F₁ (fun i l => antipode k (d l i)) P.hδ₁ P.hδ P.hF₁r))
        φ₁ φ := by
  intro d
  let K := A.toBunPoint.algebra
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hd : FDComod.IsComatrix (k := k) d := FDComod.isComatrix_coeff _ b
  have hP₀ := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints C.ι₀)
  have hP₁ := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints C.ι₁)
  have hP := leftFibrations_deformationsOver (K := K) (S.proj_restrictPoints (chartInter C))
  refine (exists_isRowComponents (A := restrictObj C.ι₀ A)
    (FDComod.coact_basis (adjointComodule k H) b) P.hδ₀ P.hg₀.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg₀.proj P.hg₀.app_point rfl)
    P.hD₀ P.hA₀ hd (leftFibrations_nerveMap_forget_bundles rfl) hP₀
    (P.hg₀.isWeakEquivalence_classify hψ)).elim fun φ₀ hh₀ => hh₀.elim fun hφ₀ hφ₀r => ?_
  refine (exists_isRowComponents (A := restrictObj C.ι₁ A)
    (FDComod.coact_basis (adjointComodule k H) b) P.hδ₁ P.hg₁.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg₁.proj P.hg₁.app_point rfl)
    P.hD₁ P.hA₁ hd (leftFibrations_nerveMap_forget_bundles rfl) hP₁
    (P.hg₁.isWeakEquivalence_classify hψ)).elim fun φ₁ hh₁ => hh₁.elim fun hφ₁ hφ₁r => ?_
  refine (exists_isRowComponents (A := restrictObj (chartInter C) A)
    (FDComod.coact_basis (adjointComodule k H) b) P.hδ P.hg.classify
    (ObjectDeformation.classify_comp K (bundleAlgebras _ H) _ P.hg.proj P.hg.app_point rfl)
    P.hD P.hA hd (leftFibrations_nerveMap_forget_bundles rfl) hP
    (P.hg.isWeakEquivalence_classify hψ)).elim fun φ hh => hh.elim fun hφ hφr => ?_
  exact ⟨φ₀, φ₁, φ, hφ₀, hφ₁, hφ, hφ₀r, hφ₁r, hφr,
    isTensorComponentsMap_of_restriction (chartInl C) (i' := chartInter C) rfl P.hg₀ P.hg
      (j := 𝟙 _) (j' := 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) P.hD₀ P.he₀
      P.hδ₀ P.hA₀ P.hδ P.hF₀r (FDComod.coact_basis (adjointComodule k H) b) P.restriction₀ hφ₀r hφr,
    isTensorComponentsMap_of_restriction (chartInr C) (i' := chartInter C) C.isPullback_ι.w.symm
      P.hg₁ P.hg (j := 𝟙 _) (j' := 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      P.hD₁ P.he₁ P.hδ₁ P.hA₁ P.hδ P.hF₁r (FDComod.coact_basis (adjointComodule k H) b)
      P.restriction₁ hφ₁r hφr⟩

end SatakeTheory.RankOne.LanglandsSpectral.Internal

end
