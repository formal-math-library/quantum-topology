import Canon.ClassicalLanglands.BorelTorus
import Canon.DerivedGeometry.CoordinateSystem
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusAction
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightComponents

/-!
# Charts at the bundles induced from torsors of a torus

Let a family of torsors of a split torus on a curve have positive degrees at the positive roots. The
induced torsors of the group move in the first cohomology of the negative roots. The families here
have these torsors and all their deformations, as products of exponentials of rows that are a basis
of this cohomology at each point.

## Main definitions

* `SatakeTheory.CoarseFunctor.DeepFamily`
* `SatakeTheory.CoarseFunctor.DeepFamily.family`: the point of the prestack of families.
-/

noncomputable section

open TensorProduct CategoryTheory
open HopfAlgebra (PointDerivation adjointCoact antipode BorelTorus)
open ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]

/-- A smooth family of torsors of a group on a curve: torsors of a torus that are different for
different parameters, the induced torsors of the group, and their twists by exponentials of rows of
negative roots. -/
structure DeepFamily (C : TwoChartCurve k) (P : BorelTorus k H Λ) {n : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) where
  /-- The functions on the parameters of the torsors of the torus. -/
  Base : Type u
  [commRing : CommRing Base]
  [isDomain : IsDomain Base]
  [algebra : Algebra k Base]
  [smooth : Algebra.Smooth k Base]
  /-- The number of these parameters. -/
  dim : ℕ
  coordinates : CoordinateSystem k Base (Fin dim)
  /-- The torsors of the torus. -/
  torus : TwoChartTorsor (AddMonoidAlgebra k Λ) C Base
  eq_of_nonempty_hom : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ ψ : Base →ₐ[k] R)
    (V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R), Nonempty (TwoChartTorsor.Hom φ torus V) →
      Nonempty (TwoChartTorsor.Hom ψ torus V) → φ = ψ
  /-- The degrees of the line bundles of the characters. -/
  degree : Λ →+ ℤ
  degree_pos : ∀ α ∈ P.positiveRoots, 0 < degree α
  hasNoMaps : ∀ (F : Type u) [Field F] [Algebra k F] (φ ψ : Base →ₐ[k] F)
    (U₁ U₂ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F), Nonempty (TwoChartTorsor.Hom φ torus U₁) →
      Nonempty (TwoChartTorsor.Hom ψ torus U₂) → ∀ χ χ', degree χ' < degree χ →
        HasNoMaps U₁ U₂ χ χ'
  /-- The induced torsors of the group. -/
  split : TwoChartTorsor H C Base
  reduction : FamilyAlong P.torus split torus
  /-- The number of rows. -/
  rank : ℕ
  weight : Fin rank → Λ
  neg_weight_mem : ∀ i, -weight i ∈ P.positiveRoots
  weight_ne_zero : ∀ i, weight i ≠ 0
  row : Fin rank → split.P.rows fun i j ↦ antipode k (d j i)
  row_mem : ∀ i, row i ∈ weightRows reduction.hom _ (weight i)
  /-- At each point the rows are a basis of the first cohomology of the negative roots. -/
  existsUnique_sub_sum_mem : ∀ (φ : Base →ₐ[k] k) {T : TwoChartTorsor H C k}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r : FamilyAlong P.torus T U)
    (p : TwoChartTorsor.Hom φ split T) (u : TwoChartTorsor.Hom φ torus U),
    reduction.Commutes r p u → ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r.hom _ ψ,
      ∃! a : Fin rank → k, (∀ i, weight i ≠ ψ → a i = 0) ∧
        w - ∑ i, a i • p.homOverlap.mapRows (row i) ∈ LinearMap.range (T.cech _ 0)
  /-- The induced torsors, constant along the other parameters. -/
  constant : TwoChartTorsor H C (MvPolynomial (Fin rank) Base)
  inclusion : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k Base (MvPolynomial (Fin rank) Base))
    split constant
  field : Fin rank → nilpotentDerivations constant.P
  field_map : ∀ i a, (field i).1 (inclusion.map a) =
    inclusion.map ((weightDerivation reduction hd (weight_ne_zero i) (row_mem i)).1 a)
  hasInfinitesimalLifting : (chartFamilies H C).HasInfinitesimalLifting
    ⟨.of k (MvPolynomial (Fin rank) Base),
      constant.twist (paramWord (List.ofFn fun i ↦ (.X i, field i)))⟩

namespace DeepFamily

variable {C : TwoChartCurve k} {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} (D : DeepFamily C P hd)

instance : CommRing D.Base := D.commRing

instance : IsDomain D.Base := D.isDomain

instance : Algebra k D.Base := D.algebra

instance : Algebra.Smooth k D.Base := D.smooth

/-- The induced torsors twisted by exponentials. -/
def family : ChartFamily H C :=
  ⟨.of k (MvPolynomial (Fin D.rank) D.Base),
    D.constant.twist (paramWord (List.ofFn fun i ↦ (.X i, D.field i)))⟩

end DeepFamily

end SatakeTheory.CoarseFunctor
