import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.LanglandsSpectral.ICN.PartMaps
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.UnionLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiDescent.Proofs.BasicCovers
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Dictionary.TorsorSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.ChartConnectivity
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.Proofs.ChartTransports
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DerivedHalf.ConstantsChart

/-!
# Local systems are the zero locus of the polar part of connections with poles

For adapted charts with poles on a scheme and the classifying stack of an affine group of finite
type, local systems are the connections with poles whose polar part is zero: on the second chart
and on the overlap both are the sections over the diagram of a field dual to an étale coordinate,
and on the first chart the field of the poles is the multiple of such a field by a regular
equation.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Corollary 10.5.11.

## Main results

* `LanglandsSpectral.injectiveOnShift_localSystems_of_etale`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : DerivedGeometry.Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {A : Type u} [CommRing A]
  [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (φ : Polynomial k →ₐ[k] A)
  (hφ : φ.toRingHom.Etale)

include hη hφ in
/-- **Deformations of local systems on an affine curve with an étale coordinate are connected.** -/
theorem injectiveOnShift_localSystems_of_etale {n : ℤ} (hn : 1 ≤ n) :
    InjectiveOnShift (localSystems ((Spec (.of A)).asOver (Spec (.of k))) BG).obj n := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k A
  let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) A := hφ
  let _ : Algebra (Polynomial k) R := inferInstanceAs (Algebra (Polynomial k) A)
  have : IsScalarTower k (Polynomial k) R := ‹IsScalarTower k (Polynomial k) A›
  have : Algebra.FormallyEtale (Polynomial k) R :=
    inferInstanceAs (Algebra.FormallyEtale (Polynomial k) A)
  have : IsDomain R := ‹IsDomain A›
  have : Algebra.FiniteType k R := ‹Algebra.FiniteType k A›
  obtain ⟨c, hmap, t, ht, -⟩ := hasConstantsChart_of_formallyEtale R
    (V := (Spec (.of A)).asOver (Spec (.of k))) (Iso.refl _)
  have : LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k A›)
  have : IsSeparated ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  exact injectiveOnShift_localSystems_chart hmap ht hη hn

end SatakeTheory.RankOne.LanglandsSpectral

end
