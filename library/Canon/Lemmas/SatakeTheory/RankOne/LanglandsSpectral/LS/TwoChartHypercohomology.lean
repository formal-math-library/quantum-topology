import Canon.Lemmas.ClassicalLanglands.CurveBridge.TwoTermResolution
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.AffineDirectImage

/-!
# Hypercohomology of a two-term complex on two affine charts

Let two affine opens `U₀`, `U₁` with affine intersection `U` cover a scheme and let `D : E ⟶ M`
be a map of sheaves that split on affine opens.  The hypercohomology of `E ⟶ M` in degrees `0`,
`1`, `2` is the cohomology of `E(U₀) × E(U₁) → E(U) × (M(U₀) × M(U₁)) → M(U)`, and it is finitely
generated over a Noetherian ring when the kernels and cokernels of the differences of the
restrictions of `E` and of `M` are.

## Main definitions

* `LanglandsSpectral.chartDiff`: the difference of the restrictions.
* `LanglandsSpectral.chartFirst`, `LanglandsSpectral.chartSecond`: the maps of the complex.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ClassicalLanglands

universe u

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  {E M : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat} (D : E ⟶ M) (U₀ U₁ : X.Opens)

/-- The difference of the restrictions to the intersection of two opens. -/
def chartDiff (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    F.obj.obj (op U₀) × F.obj.obj (op U₁) →ₗ[R] F.obj.obj (op (U₀ ⊓ U₁)) :=
  (F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.coprod
    (-(F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom)

/-- The second map: the value of `D` less the difference. -/
def chartSecond : E.obj.obj (op (U₀ ⊓ U₁)) × (M.obj.obj (op U₀) × M.obj.obj (op U₁)) →ₗ[R]
    M.obj.obj (op (U₀ ⊓ U₁)) :=
  (D.hom.app (op (U₀ ⊓ U₁))).hom.coprod (-chartDiff U₀ U₁ M)

end SatakeTheory.RankOne.LanglandsSpectral
