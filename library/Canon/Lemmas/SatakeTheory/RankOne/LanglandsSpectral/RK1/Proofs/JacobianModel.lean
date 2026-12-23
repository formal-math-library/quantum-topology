import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.Proofs.SchemePostnikovLocal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStackCover.Proofs.Cover
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModuliModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.UniversalExtensionBundle

/-!
# The model in degree zero with its bundle

The stack of the universal extension is a perfect Postnikov local stack that maps to the local
systems of rank one rigidified at the point by a weak equivalence over discrete algebras, and it
carries multiplicative bundles with the Picard prestack restricting to the universal bundles
along the map.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.isSeparated_and_compactSpace_of_isAffineHom_point`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration DeRhamCrystal
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open LanglandsStatement
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SSet (overFibreMap)
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- What is affine over an abelian variety is separated and quasi-compact. -/
theorem isSeparated_and_compactSpace_of_isAffineHom_point {D : Over (Spec (CommRingCat.of k))}
    [GrpObj D] [IsAbelianVariety D] (V : Over D.left)
    [IsAffineHom (ClassicalLanglands.point V).left] :
    IsSeparated ((Over.map D.hom).obj V).hom ∧
      CompactSpace ((Over.map D.hom).obj V).left := by
  have hV : IsAffineHom V.hom := ‹IsAffineHom (point V).left›
  have hs : IsSeparated (V.hom ≫ D.hom) := inferInstance
  have hq : QuasiCompact (V.hom ≫ D.hom) := inferInstance
  exact ⟨hs, QuasiCompact.compactSpace_of_compactSpace (V.hom ≫ D.hom)⟩

attribute [local instance] DivisionRing.toRatAlgebra

end SatakeTheory.RankOne.LanglandsSpectral

end
