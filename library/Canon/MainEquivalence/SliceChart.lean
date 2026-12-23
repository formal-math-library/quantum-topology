import Canon.DerivedGeometry.CoordinateSystem
import Canon.MainEquivalence.ContractingChart
import Canon.MainEquivalence.UniversalPoints

/-!
# Slices of a prestack

Let `p : P → B` and `q : P → M` be morphisms of prestacks in groupoids, for instance from bundles
for a parabolic subgroup to bundles for the group and for its Levi subgroup. Near some points of `M`
the points of `P` are a slice of `B`: they form a contracting chart, smooth over `B`, whose zero
section is the complement of a given open part of `B`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.SliceChart`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  (p : P.toBasedCategory ⥤ᵇ B.toBasedCategory) (q : P.toBasedCategory ⥤ᵇ M.toBasedCategory)
  (U : ObjectProperty B.obj)

/-- A chart of `M` such that the points of `P` over it are a contracting chart, smooth over `B`,
with the complement of `U` as zero section. -/
structure SliceChart where
  /-- The chart of `M`. -/
  base : M.obj
  /-- The points of `P` over it. -/
  chart : P.ContractingChart
  /-- The universal point. -/
  hom : base ⟶ q.obj chart.point
  isInitial : Limits.IsInitial (StructuredArrow.mk hom : StructuredArrow base q.toFunctor)
  /-- The coefficients of the coordinates are the functions on the chart of `M`. -/
  equiv : M.p.obj base ≃ₐ[k] chart.base
  coordinates_hom (s : M.p.obj base) :
    chart.coordinates ((algebraMapOver (StructuredArrow.mk hom)).hom s) = MvPolynomial.C (equiv s)
  isDomain : IsDomain chart.base
  /-- Coordinates on the chart of `M`. -/
  system : Σ n : ℕ, CoordinateSystem k chart.base (Fin n)
  hasInfinitesimalLifting : B.HasInfinitesimalLifting (p.obj chart.point)
  iff_map_eq_top {y : P.obj} (f : chart.point ⟶ y) :
    U (p.obj y) ↔ chart.zeroIdeal.map (P.p.map f).hom = ⊤

end DerivedGeometry.ClassicalPrestack

end
