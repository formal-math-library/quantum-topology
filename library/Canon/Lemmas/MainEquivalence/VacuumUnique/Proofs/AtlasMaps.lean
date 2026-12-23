import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.CommonAtlas
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ShiftedInverses

/-!
# Twisted cohomology as maps on an atlas

Twisted de Rham cohomology on a prestack with a free atlas is maps out of a shifted inverse of the
twist on the atlas.

## Main results

* `MainEquivalence.VacuumUnique.isMapsAlong_of_isFreeAtlas`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat DerivedGeometry
  LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf toPoint)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k]

/-- Maps along a morphism, for equivalent functors. -/
theorem IsMapsAlong.congr {W B : Prestack k} {p : W ⟶ B} (hp : HasPushforward p)
    {x y : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh W) (SSet.const (structureSheaf W)))
    {Y : SSet.{u + 1}} {Q Q' : Y ⟶ QCoh W} {c : Y ⟶ QCoh B} (h : IsMapsAlong p y Q c)
    (hQ : AreNaturallyEquivalent Q Q') : IsMapsAlong p y Q' c := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh B
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  obtain ⟨G, ⟨adj⟩⟩ := hp
  obtain ⟨Ψ, hΨ, hc⟩ := h
  obtain ⟨V, hV⟩ := exists_isTensorWith hW x (𝟙 _)
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj hxy hΨ hV
  exact ⟨Ψ, hΨ, (isRightAdjointOn_iff b Q' c).2
    (((isRightAdjointOn_iff b Q c).1 hc).trans (hQ.comp_right _))⟩

variable {N G : ClassicalPrestack k} {a : N.obj} [Algebra.Smooth k (N.p.obj a)]

/-- **Twisted cohomology is computed on a free atlas**: it is maps out of a shifted inverse of the
twist. -/
theorem isMapsAlong_of_isFreeAtlas (hN : HasSmallFillers.{u} (QCoh N.deRham : SSet.{u + 1}))
    (ha : IsFreeAtlas N.p a) {x x' : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh N.deRham)
      (SSet.const (structureSheaf N.deRham))) {n : ℤ} {Y : SSet.{u + 1}} {Q : Y ⟶ QCoh N.deRham}
    {c : Y ⟶ QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c)
    {y : (QCoh (schemePointsPrestack (pointSpec a)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShiftedInverse ((pointRestriction N a).app _ x) n y)
    {Q' : Y ⟶ QCoh (schemePointsPrestack (pointSpec a)).deRham}
    (hQ : AreNaturallyEquivalent (Q ≫ pointRestriction N a) Q') :
    IsMapsAlong (toPoint _) y Q' c := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have h := isTwistedCohomology_pullback hN (hasSmallFillers_pointSpec a)
    (deRhamMap (pointFunctor N (𝟙 (pointSpec a))))
    (Joint.isHomotopyEquivalence_pointRestriction_structureSheaf ha) hc
  obtain ⟨y', hy'⟩ := hy.exists_inverse
  have := Prestack.quasicategory_qcoh (schemeDeRham (pointSpec a))
  have := Prestack.quasicategory_qcoh (Prestack.point k)
  exact (hy.isMapsAlong (hasSmallFillers_pointSpec a) (isTensorWith_pullback_unit hx _) h).congr
    (exists_adjunction_toPoint (hasSmallFillers_pointSpec a)) hy' hQ

end MainEquivalence.VacuumUnique

end
