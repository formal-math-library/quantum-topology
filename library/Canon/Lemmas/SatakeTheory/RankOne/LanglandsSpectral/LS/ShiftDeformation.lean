import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Deformations of a point over `K ⊕ V[1]`

A deformation over `K ⊕ V[1]` of a point `σ` over an algebra `K` is a point over the model of
`K ⊕ V[1]` with a map to `σ` whose evaluation is the projection to `K`.

## Main definitions

* `LanglandsSpectral.shiftEvaluation`: the projection on `H₀`;
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet (hoObj edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] (K : CommAlgCat.{u} k)
  (V : Type u) [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

/-- The projection to `K` of the model of `K ⊕ V[1]`, on `H₀`. -/
def shiftEvaluation :
    (resolvedAlgebra (squareZeroShift k K V 1)).1.zeroHomology →ₐ[k] K :=
  (zeroHomologyOfAlgebraEquiv k K).toAlgHom.comp
    (zeroHomologyMap (DerivedGeometry.resolutionProj _ ≫ splitAugment k K V 1))

variable {Y : Prestack k}

/-- The dg point of a point over the model of a dg algebra. -/
abbrev resolvedDGPoint {A : CommDGAlgCat.{u} k} (x : (algebraFibre Y.obj A) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((pullback.fst _ _ : _ ⟶ Y.points).app _ x, algebraVertex (resolvedAlgebra A)), hom_app_fst x⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
