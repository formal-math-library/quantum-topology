import Canon.Lemmas.MainEquivalence.Covectors.AtiyahFields
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwistedCharts
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPoints

/-!
# Symbols of infinitesimal automorphisms of families of bundles

A vector field on a smooth chart of the stack of bundles that lifts to the bundles is tangent to the
fibres of the chart. So its symbol vanishes on the characteristic variety of each half-twisted
crystal.

## Main results

* `SatakeTheory.MainEquivalence.sum_eq_zero_of_atiyah`: the points of the characteristic variety.
* `SatakeTheory.MainEquivalence.sum_mem_of_atiyah`: the characteristic variety.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open TensorProduct AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Picard
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) {w : SquareRootPoint L}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n))

include hw in
/-- Symbols of infinitesimal automorphisms vanish at the points of the characteristic variety. -/
theorem sum_eq_zero_of_atiyah (W : Restriction C w.point) (t : Atiyah W.family) (i : ℤ)
    {K : Type u} [Field K] [Algebra k K] (q : A ⊗[k] (squareRootGerbe L).p.obj w →ₐ[k] K)
    {η : Fin n → K} (hη : c.IsCharacteristic (chartAction α w i) q.toRingHom η) :
    ∑ l, q (1 ⊗ₜ t.base (c.coord l)) * η l = 0 := by
  obtain ⟨y, g, e, hg⟩ := (squareRootGerbe L).exists_lift_iso w (S := .of k K)
    (CommAlgCat.ofHom (q.comp Algebra.TensorProduct.includeRight))
  have hy : IsField ((squareRootGerbe L).p.obj y) :=
    (CommAlgCat.algEquivOfIso e).toRingEquiv.symm.toMulEquiv.isField (Field.toIsField K)
  have : IsDomain ((squareRootGerbe L).p.obj y) := hy.isDomain
  have h₂ := hη.comp_ringHom e.hom.hom.toRingHom
  have h₃ : e.hom.hom.toRingHom.comp q.toRingHom = (Algebra.TensorProduct.productMap
      (e.hom.hom.comp (q.comp Algebra.TensorProduct.includeLeft))
        ((squareRootGerbe L).p.map g).hom).toRingHom := by
    have : e.hom.hom.comp q = Algebra.TensorProduct.productMap
        (e.hom.hom.comp (q.comp Algebra.TensorProduct.includeLeft))
          ((squareRootGerbe L).p.map g).hom :=
      Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left _ _).symm
        ((Algebra.TensorProduct.productMap_right _ _).trans (congrArg CommAlgCat.Hom.hom hg)).symm
    exact congrArg AlgHom.toRingHom this
  rw [h₃] at h₂
  obtain ⟨ξ, hξ, -⟩ := exists_isCovectorOf α hy hw c g h₂
  refine (CommAlgCat.algEquivOfIso e).injective (Eq.trans ?_
    ((W.sum_coordinates_eq_zero t ξ g.point c).trans (map_zero (CommAlgCat.algEquivOfIso e)).symm))
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hg) (t.base (c.coord l))).symm
  · exact (congrFun hξ l).symm

include hw in
/-- **Symbols of infinitesimal automorphisms** of the bundles of a chart vanish on the
characteristic variety of a half-twisted crystal. -/
theorem sum_mem_of_atiyah (W : Restriction C w.point) (t : Atiyah W.family) (i : ℤ) :
    letI := coefficientModule (chartAction α w i)
    ∀ P ∈ (c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a)
      A).characteristicPrimes ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
      ∑ l, MvPolynomial.C ((1 : A) ⊗ₜ[k] t.base (c.coord l)) * MvPolynomial.X l ∈ P.asIdeal := by
  let := coefficientModule (chartAction α w i)
  exact fun P hP ↦ DifferentialFrame.sum_mem_of_forall_isCharacteristic (k := k)
    (fun K _ _ q η h ↦ sum_eq_zero_of_atiyah α hw c W t i q h) hP

end SatakeTheory.MainEquivalence
