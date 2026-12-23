import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts

/-!
# Local systems on an affine curve with a coordinate

On an affine curve with an étale coordinate a bundle with connection over an algebra is an affine
torsor with a derivation over the vector field, and its morphisms are the maps of affine torsors
that carry the one derivation to the other.

## Main results

* `LanglandsSpectral.exists_chartSystem_of_derivation`
* `LanglandsSpectral.exists_hom_of_isRestriction`
* `LanglandsSpectral.localSystem_hom_ext`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open HopfAlgebra (AffineTorsor)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j]

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- The chart of the product is an isomorphism. -/
theorem isIso_prodChart (R : CommAlgCat.{u} k) :
    IsIso (prodChart j R : _ ⟶ U ⊗ (algSpec (CommRingCat.of k)).obj (op R)) :=
  (isPullback_prodChart j R).isIso_fst_of_isIso

variable {P Q : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction P.toBunPoint.torsor (prodChart j P.toBunPoint.algebra)}
  {r' : AffineRestriction Q.toBunPoint.torsor (prodChart j Q.toBunPoint.algebra)}

/-- **Morphisms are determined by their algebras and their points** on a chart that is all of the
curve. -/
theorem localSystem_hom_ext (r' : AffineRestriction Q.toBunPoint.torsor
      (prodChart j Q.toBunPoint.algebra)) {m m' : P ⟶ Q} (h : m.toBunHom.map = m'.toBunHom.map)
    (ht : r'.point ≫ m.toBunHom.torsor.hom = r'.point ≫ m'.toBunHom.torsor.hom) : m = m' := by
  have hiso := isIso_prodChart (j := j) Q.toBunPoint.algebra
  have := @AffineRestriction.isIso_point _ _ _ _ _ _ _ _ _ _ _ hiso r'
  exact LocalSystemPoint.Hom.ext (BunPoint.Hom.ext h
    ((@cancel_epi _ _ _ _ _ r'.point (@IsIso.epi_of_iso _ _ _ _ _ this) _ _).1 ht))

omit [IsIso j] in
/-- A morphism of bundles with connection gives a map of the torsors in a chart. -/
theorem exists_chartHom (r : AffineRestriction P.toBunPoint.torsor
      (prodChart j P.toBunPoint.algebra)) (r' : AffineRestriction Q.toBunPoint.torsor
      (prodChart j Q.toBunPoint.algebra)) (m : P ⟶ Q) :
    ∃ f : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
        r.torsor r'.torsor,
      algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ m.toBunHom.torsor.hom :=
  r.exists_hom r' m.toBunHom.torsor (algHomEquivSpec_map_prodChart m.toBunHom.map.hom
    (g := AlgHom.id k S) (by rw [algHomEquivSpec_id, Category.id_comp]))

variable [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] {D : Derivation k S S}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}

/-- **A map intertwining the derivations is one of bundles with connection.** -/
theorem exists_hom_of_isRestriction (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
    (hP : P.connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation Q.toBunPoint.algebra D) δ')
    (hQ : Q.connection.HasDerivation r' δ') (ψ : P.toBunPoint.algebra ⟶ Q.toBunPoint.algebra)
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map ψ.hom (AlgHom.id k S)) r.torsor r'.torsor)
    (hf : f.IsRestriction 1 δ δ') :
    ∃ m : P ⟶ Q, m.toBunHom.map = ψ ∧
      algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ m.toBunHom.torsor.hom := by
  obtain ⟨e, he⟩ := @AffineRestriction.exists_mapOver k H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (isIso_prodChart (j := j) Q.toBunPoint.algebra) r r' _ f (U ◁ (algSpec (.of k)).map ψ.op)
    (algHomEquivSpec_map_prodChart ψ.hom (g := AlgHom.id k S)
      (by rw [algHomEquivSpec_id, Category.id_comp]))
  exact ⟨⟨⟨ψ, e⟩, commutes_of_isRestriction hD hδ' hP hQ e he hf⟩, rfl, he⟩

omit [SmoothOfRelativeDimension 1 U.hom] in
/-- **Every affine torsor with a connection is the chart of a bundle with connection.** -/
theorem exists_chartSystem_of_derivation [Algebra.FinitePresentation k H]
    (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1) {R : CommAlgCat.{u} k}
    (T : AffineTorsor k H (R ⊗[k] S)) {δ : Derivation k T.A T.A}
    (hδ : T.IsConnectionOver (baseDerivation R D) δ) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (U ⊗ (Spec (.of R)).asOver (Spec (.of k))))
      (r : AffineRestriction P (prodChart j R)) (δ₁ : Derivation k r.torsor.A r.torsor.A)
      (C : P.ConnectionAlongFst),
      r.torsor = T ∧ HEq δ₁ δ ∧ r.torsor.IsConnectionOver (baseDerivation R D) δ₁ ∧
        C.HasDerivation r δ₁ := by
  have : IsIso (prodChart j R) := isIso_prodChart (j := j) R
  obtain ⟨P, r, rfl⟩ := SchemeTorsor.exists_affineRestriction_torsor_eq
    (j := prodChart j R) T
  obtain ⟨C, hC⟩ := exists_hasDerivation (r := r) hD hδ
  exact ⟨P, r, δ, C, rfl, HEq.rfl, hδ, hC⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
