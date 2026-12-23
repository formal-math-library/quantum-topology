import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartConnection

/-!
# Local systems from torsors with derivations on two charts

A family over `R` of torsors on the two charts of a curve is a bundle on `X × Spec R`. Equivariant
derivations over the vector fields of étale coordinates of the charts that agree on the overlap are
a connection on it along `X`, so the family is an `R`-point of the stack of local systems.

## Main definitions

* `SatakeTheory.CoarseFunctor.Krichever.restriction₀`, `restriction₁`: the restrictions of the bundle
  to the charts, which are the torsors of the family.

## Main results

* `SatakeTheory.CoarseFunctor.Krichever.exists_connection_of_model`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction MapOver)
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Krichever

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- An affine torsor with a map to a torsor describes its restriction. -/
def restrictionOfMapOver {S : Type u} [CommRing S] [Algebra k S]
    {Y : Over (Spec (CommRingCat.of k))} {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (T : AffineTorsor k H S)
    (m : MapOver j T.torsor P) : AffineRestriction P j :=
  haveI := T.isTorsor.finitePresentation
  let m' : MapOver (𝟙 _) (SchemeTorsor.ofAlgebra T.isAlgebraCoaction T.isTorsor) (P.pullback j) :=
    (MapOver.ofPullback P j).lift m (𝟙 _) (Category.id_comp _)
  haveI := m'.isIso_hom
  ⟨T, _, SchemeTorsor.isModel_of_mapOver T m'⟩

/-- Its point is the map. -/
theorem restrictionOfMapOver_point {S : Type u} [CommRing S] [Algebra k S]
    {Y : Over (Spec (CommRingCat.of k))} {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (T : AffineTorsor k H S)
    (m : MapOver j T.torsor P) : (restrictionOfMapOver T m).point = m.hom :=
  MapOver.lift_hom_fst (MapOver.ofPullback P j) m (𝟙 _) (Category.id_comp _)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C.toTwoChartCurve R}

/-- The restriction of the bundle of a family to the first chart. -/
def restriction₀ (M : Model T) : AffineRestriction M.E (prodChart C.ι₀ R) :=
  restrictionOfMapOver T.P₀
    ⟨M.q₀, M.isRealisation.isBaseChange₀.isPullback, M.isRealisation.isBaseChange₀.act⟩

/-- The restriction of the bundle of a family to the second chart. -/
def restriction₁ (M : Model T) : AffineRestriction M.E (prodChart C.ι₁ R) :=
  restrictionOfMapOver T.P₁
    ⟨M.q₁, M.isRealisation.isBaseChange₁.isPullback, M.isRealisation.isBaseChange₁.act⟩

/-- **A family on two charts with compatible equivariant derivations is a family of bundles with
connection along the curve.** -/
theorem exists_connection_of_model (M : Model T) {F : C.toTwoChartCurve.CoordinateFields}
    {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀} {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁}
    (hφ₀ : φ₀.toRingHom.Etale) (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1) {δ₀ : Derivation k T.P₀.A T.P₀.A}
    {δ₁ : Derivation k T.P₁.A T.P₁.A} {δ : Derivation k T.P.A T.P.A}
    (hδ₀ : T.P₀.IsConnectionOver (baseDerivation R F.D₀) δ₀)
    (hδ₁ : T.P₁.IsConnectionOver (baseDerivation R F.D₁) δ₁)
    (h₀ : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.toTwoChartCurve.A)) δ₀ δ)
    (h₁ : T.ι₁.IsRestriction 1 δ₁ δ) :
    ∃ c : M.E.ConnectionAlongFst,
      c.HasDerivation (restriction₀ M) δ₀ ∧ c.HasDerivation (restriction₁ M) δ₁ := by
  let _ : Algebra (Polynomial k) C.toTwoChartCurve.A₀ := φ₀.toRingHom.toAlgebra
  let _ : Algebra (Polynomial k) C.toTwoChartCurve.A₁ := φ₁.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ :=
    .of_algebraMap_eq' φ₀.comp_algebraMap.symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁ :=
    .of_algebraMap_eq' φ₁.comp_algebraMap.symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := hφ₀
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁ := hφ₁
  have e : algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R =
      prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R := by
    rw [show (C.toTwoChartCurve.res₀ R).restrictScalars k =
      Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₀ from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl]
    exact (algHomEquivSpec_map_prodChart _ rfl).trans (by
      rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id])
  have hb := T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀
  rw [e] at hb
  let r := restrictionOfMapOver T.P ⟨_, hb.isPullback, hb.act⟩
  have hr : r.point = T.ι₀.specMap ≫ M.q₀ := restrictionOfMapOver_point T.P _
  exact exists_connection_of_isOpenPair (r₀ := restriction₀ M) (r₁ := restriction₁ M) (r := r)
    (φ₀ := T.ι₀) (φ₁ := T.ι₁) C.isOpenPair_ι C.isPullback_ι hF₀ hF₁ hδ₀ hδ₁
    ((congrArg (_ ≫ ·) (restrictionOfMapOver_point T.P₀ _)).trans hr.symm)
    ((congrArg (_ ≫ ·) (restrictionOfMapOver_point T.P₁ _)).trans
      (M.isRealisation.comm.symm.trans hr.symm))
    (F.g.isUnit.map Algebra.TensorProduct.includeRight) isUnit_one h₀ h₁

end SatakeTheory.CoarseFunctor.Krichever

end
