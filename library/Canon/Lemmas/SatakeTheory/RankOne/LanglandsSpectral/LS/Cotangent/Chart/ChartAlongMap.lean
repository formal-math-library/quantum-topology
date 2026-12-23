import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts

/-!
# Charts of a bundle with connection on an open as charts on the curve

A chart of a torsor on `U × Spec R` that maps to a torsor on `X × Spec R` over `i : U ⟶ X` is a
chart of the latter along the composite, with the same algebra; if the map commutes with the
connections its derivation is that of the connection on `X`.

## Main definitions

* `LanglandsSpectral.chartAlongMap`: the chart on the curve.

## Main results

* `LanglandsSpectral.chartAlongMap_point`
* `LanglandsSpectral.hasDerivation_chartAlongMap`
* `LanglandsSpectral.hasDerivation_restrictedChart`: for the inverse image of a local system.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstMap)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.SchemeTorsor (ConnectionAlongFst MapOver)
open ClassicalLanglands (LocalSystemPoint)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Copy

variable {B : Type u} [CommRing B] [Algebra k B] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {c c' : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}

/-- An affine restriction along an equal map, with the same algebra. -/
def restrictionCongr (r : AffineRestriction P c) (h : c = c') : AffineRestriction P c' where
  torsor := r.torsor
  iso := eqToIso (by rw [h]) ≪≫ r.iso
  isModel := by
    subst h
    simpa using r.isModel

/-- Its point is the point. -/
theorem restrictionCongr_point (r : AffineRestriction P c) (h : c = c') :
    (restrictionCongr r h).point = r.point := by
  subst h
  simp [restrictionCongr, AffineRestriction.point]
  rfl

end Copy

variable {X U : Over (Spec (CommRingCat.of k))} {i : U ⟶ X}
  {S : Type u} [CommRing S] [Algebra k S] {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U}
  {R : Type u} [CommRing R] [Algebra k R]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (U ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (m : MapOver (i ▷ (Spec (.of R)).asOver (Spec (.of k))) Q P)

/-- The chart of the product along a composite. -/
theorem prodChart_whiskerRight :
    prodChart j R ≫ i ▷ (Spec (.of R)).asOver (Spec (.of k)) = prodChart (j ≫ i) R := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- **A chart on the open as a chart on the curve**, with the same algebra. -/
def chartAlongMap (r : AffineRestriction Q (prodChart j R)) :
    AffineRestriction P (prodChart (j ≫ i) R) :=
  restrictionCongr (r.alongMap m) prodChart_whiskerRight

/-- Its point is the image of the point. -/
theorem chartAlongMap_point (r : AffineRestriction Q (prodChart j R)) :
    (chartAlongMap m r).point = r.point ≫ m.hom :=
  (restrictionCongr_point _ _).trans (r.alongMap_point m)

/-- A map of charts on opens over maps to one torsor is one of the charts on the curve. -/
theorem point_chartAlongMap_of_comp {U' : Over (Spec (CommRingCat.of k))} {i' : U' ⟶ X}
    {S' : Type u} [CommRing S'] [Algebra k S']
    {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U'}
    {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (U' ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {m' : MapOver (i' ▷ (Spec (.of R)).asOver (Spec (.of k))) Q' P}
    {r : AffineRestriction Q (prodChart j R)} {r' : AffineRestriction Q' (prodChart j' R)}
    {φ : r.torsor.A →ₐ[k] r'.torsor.A} {h : Q'.tot ⟶ Q.tot} (hm : h ≫ m.hom = m'.hom)
    (hφ : algHomEquivSpec φ ≫ r.point = r'.point ≫ h) :
    algHomEquivSpec φ ≫ (chartAlongMap m r).point = (chartAlongMap m' r').point := by
  rw [chartAlongMap_point, chartAlongMap_point, reassoc_of% hφ, hm]

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] {D : Derivation k S S}
  {C : P.ConnectionAlongFst} {C' : Q.ConnectionAlongFst}

omit [SmoothOfRelativeDimension 1 X.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- **If the map commutes with the connections the derivation is that of the curve.** -/
theorem hasDerivation_chartAlongMap
    {w₂ : firstMap i ▷ (Spec (.of R)).asOver (Spec (.of k)) ≫ firstSnd X ▷ _ =
      firstSnd U ▷ _ ≫ i ▷ (Spec (.of R)).asOver (Spec (.of k))}
    {w₁ : firstMap i ▷ (Spec (.of R)).asOver (Spec (.of k)) ≫ firstFst X ▷ _ =
      firstFst U ▷ _ ≫ i ▷ (Spec (.of R)).asOver (Spec (.of k))}
    (hm : m.Commutes (firstMap i ▷ _) w₂ w₁ C'.iso C.iso)
    {r : AffineRestriction Q (prodChart j R)} {δ : Derivation k r.torsor.A r.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) (hC : C'.HasDerivation r δ) :
    C.HasDerivation (chartAlongMap m r) δ := by
  obtain ⟨δ₁, ⟨-, hb₁, hC₁⟩, -⟩ := SchemeTorsor.ConnectionAlongFst.existsUnique_chartDerivation
    (C := C)
    (r := chartAlongMap m r) (d := baseDerivation R D) fun s => by simp
  have h : δ₁ = δ := Derivation.ext fun a => by
    refine Eq.symm ((SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq m hm (r :=
      chartAlongMap m r)
      (r' := r) (AlgHom.id k r.torsor.A)
      (((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)).trans
        (chartAlongMap_point m r))
      (AlgHom.id k (R ⊗[k] S)) (fun _ => rfl) hb₁ (d' := baseDerivation R D) (fun s => by simp)
      hδ.apply_algebraMap 1 (fun b => (one_mul _).symm) hC₁ hC a).trans ?_)
    rw [map_one, one_mul]
    rfl
  exact h ▸ hC₁

/-- **The derivation of a chart of the inverse image of a local system is that of the system.** -/
theorem hasDerivation_restrictedChart
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (i : U ⟶ X)
    {r : AffineRestriction (LocalSystemPoint.restrictObj i A).toBunPoint.torsor
      (prodChart j A.toBunPoint.algebra)}
    {δ : Derivation k r.torsor.A r.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : (LocalSystemPoint.restrictObj i A).connection.HasDerivation r δ) :
    A.connection.HasDerivation (chartAlongMap (LocalSystemPoint.restrictMap i A) r) δ :=
  hasDerivation_chartAlongMap _ (LocalSystemPoint.restrictMap_commutes i A) hδ hC

end SatakeTheory.RankOne.LanglandsSpectral

end
