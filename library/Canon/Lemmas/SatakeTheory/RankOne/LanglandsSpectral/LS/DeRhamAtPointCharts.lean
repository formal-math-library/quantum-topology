import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.TwoChartHypercohomology
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.ChartHypercohomology
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.CurveDuality

/-!
# De Rham cohomology at a field point on two charts of the curve

Let `U₀`, `U₁` be affine opens covering a curve `X` and `A` a bundle with connection on `X_K`
over a field `K`.  The de Rham cohomology of an associated bundle of `A` is the cohomology of
`E(W₀) × E(W₁) → E(W) × (Ω(W₀) × Ω(W₁)) → Ω(W)`, with `W₀`, `W₁`, `W` the preimages in `X_K` of
the opens and their intersection and `Ω` the one-forms with values in `E`.

## Main definitions

* `LanglandsSpectral.chartPreimage`: the preimage in `X_R` of an open of `X`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The preimage in `X_R` of an open of `X`, for a point over `R`. -/
abbrev chartPreimage [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (U : X.left.Opens) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left.Opens :=
  (CartesianMonoidalCategory.fst X ((algSpec (CommRingCat.of k)).obj
    (op A.toBunPoint.algebra))).left ⁻¹ᵁ U

variable [IsSmoothProjectiveCurve X.hom]

variable (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H)

/-- The sheaf of sections of the associated bundle, over the ring of the point. -/
abbrev bundleTerm : TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space :=
  (ConnectionAlongFst.scalars (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
    (A.toBunPoint.torsor.associatedBundle V)

/-- The sheaf of one-forms with values in the associated bundle. -/
abbrev formsTerm : TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space :=
  ConnectionAlongFst.oneForms A.toBunPoint.torsor
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V

end SatakeTheory.RankOne.LanglandsSpectral
