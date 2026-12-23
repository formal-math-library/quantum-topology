import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.LocalSystemsZeroLocus
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.Cover

/-!
# Connected deformations of local systems on a curve

On a chart with an étale coordinate the deformations of local systems over `T ⊕ N[n]` are
connected for positive `n`.  A smooth projective curve has two such charts meeting in a third, so
on the curve they are connected for `n` at least two.

## Main results

* `LanglandsSpectral.finiteType_of_isCoordinateChart`,
  `LanglandsSpectral.locallyOfFiniteType_of_isCoordinateChart`.
* `LanglandsSpectral.injectiveOnShift_localSystems_of_isCoordinateChart`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement ClassicalLanglands.Picard DeRhamCrystal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

omit [CharZero k] [IsAlgClosed k] in
/-- The functions on a coordinate chart are of finite type. -/
theorem finiteType_of_isCoordinateChart {A : Type u} [CommRing A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) :
    Algebra.FiniteType k A := by
  obtain ⟨-, φ, hφ⟩ := hj
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) A := hφ
  exact Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance

omit [CharZero k] [IsAlgClosed k] in
/-- A coordinate chart is locally of finite type. -/
theorem locallyOfFiniteType_of_isCoordinateChart {A : Type u} [CommRing A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) :
    LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 (finiteType_of_isCoordinateChart hj))

/-- **Deformations on a coordinate chart are connected.** -/
theorem injectiveOnShift_localSystems_of_isCoordinateChart (hη : IsClassifyingStack k H η)
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) {n : ℤ}
    (hn : 1 ≤ n) :
    InjectiveOnShift (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).obj n := by
  have := finiteType_of_isCoordinateChart hj
  obtain ⟨-, φ, hφ⟩ := hj
  exact injectiveOnShift_localSystems_of_etale hη φ hφ hn

end SatakeTheory.RankOne.LanglandsSpectral
