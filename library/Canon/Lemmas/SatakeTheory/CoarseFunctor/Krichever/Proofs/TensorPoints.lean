import Canon.DerivedGeometry.PrestackProduct
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TensorArrows

/-!
# Points of a product with a de Rham prestack over tensor products

Let `S` be the affine prestack of an algebra `R`.  The tensor products of `R` with the algebras of
the classical points of `X_dR` have points in `S × X_dR`: the first component is the universal point
of `S` and the second the classical point.  For a map `Y ⟶ X_dR` from the affine prestack of a
classical point they lift to the product `S × Y`, which is affine.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsTensorPoints`: the points of `S × X_dR`.
* `SatakeTheory.CoarseFunctor.IsChartPoint`: the points of `S × Y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack LanglandsStatement
open LanglandsTheory.CrystalPoint (finiteTypePoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section

variable (X) (R : CommAlgCat.{u} k)

/-- The tensor products of an algebra with those of the classical points. -/
abbrev tensorAlgebra : ReductionPoint X ⥤ CommAlgCat.{u} k :=
  ((Functor.const _).obj R).prod' (ReductionPoint.forget X) ⋙
    MonoidalCategory.tensor (CommAlgCat.{u} k)

/-- The inclusions of the algebra in the tensor products. -/
def includeLeft : (Functor.const (ReductionPoint X)).obj R ⟶ tensorAlgebra X R :=
  Functor.whiskerLeft (((Functor.const _).obj R).prod' (ReductionPoint.forget X))
    (DerivedGeometry.tensorLeft k)

/-- The inclusions of the algebras of the classical points in the tensor products. -/
def includeRight : ReductionPoint.forget X ⟶ tensorAlgebra X R :=
  Functor.whiskerLeft (((Functor.const _).obj R).prod' (ReductionPoint.forget X))
    (DerivedGeometry.tensorRight k)

end

variable {S : Prestack k} (R : CommAlgCat.{u} k)
  (P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1}))

/-- The dg points `P` of `S × X_dR` over the tensor products are the pairs of the universal point of
`S` and the classical points. -/
structure IsTensorPoints : Prop where
  /-- The first components. -/
  exists_fst : ∃ x : nerve (ReductionPoint X) ⊗ Δ[1] ⟶ (dgPoints S : SSet.{u + 1}),
    (∀ q : ReductionPoint X, IsStronglyInitial ((ι₀ ≫ x).app (op ⦋0⦌) (nerveEquiv.symm q))) ∧
      ι₁ ≫ x = P ≫ dgPointsMap (prod.fst _ _) ∧
        x ≫ dgPoints.algebra S = InfinityCat.nerveHomotopy (includeLeft X R) ≫ resolvedPoints k
  /-- The second components. -/
  exists_snd : ∃ y : nerve (ReductionPoint X) ⊗ Δ[1] ⟶ (dgPoints (schemeDeRham X) : SSet.{u + 1}),
    ι₀ ≫ y = finiteTypePoints X ∧ ι₁ ≫ y = P ≫ dgPointsMap (prod.snd _ _) ∧
      y ≫ dgPoints.algebra (schemeDeRham X) =
        InfinityCat.nerveHomotopy (includeRight X R) ≫ resolvedPoints k

variable (q : ReductionPoint X) {Y : Prestack k} (c : Y ⟶ schemeDeRham X)
  (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌)

/-- The initial dg point `v` of `S × Y` over the tensor product at `q`, for a map `c : Y ⟶ X_dR`
that carries the initial point `y` of `Y` to the classical point `q`. -/
structure IsChartPoint : Prop where
  isStronglyInitial : IsStronglyInitial v
  map_eq : (dgPointsMap (prod.map (𝟙 S) c)).app _ v = P.app (op ⦋0⦌) (nerveEquiv.symm q)
  /-- The second component. -/
  exists_edge : ∃ e : Edge y ((dgPointsMap (prod.snd S Y)).app _ v),
    (dgPoints.algebra Y).app _ e.edge =
      (resolvedPoints k).app _ (nerve.edgeMk ((includeRight X R).app q)).edge

end SatakeTheory.CoarseFunctor

end
