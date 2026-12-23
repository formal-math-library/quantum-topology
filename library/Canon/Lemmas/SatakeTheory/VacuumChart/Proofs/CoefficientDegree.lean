import Canon.Lemmas.LanglandsStatement.Whittaker.SliceDimension
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientKoszul
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.Concentration
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.IsolatedCovectors

/-!
# Coefficients and covectors

The coefficient of a crystal along the bundles with a fixed torus bundle is zero in one degree if
and only if the twisted restriction of its cohomology in this degree to a chart is exact, and if and
only if this cohomology does not have the covector of the character.

## Main results

* `SatakeTheory.MainEquivalence.forall_eq_zero_iff_exactAt`
* `SatakeTheory.MainEquivalence.forall_eq_zero_iff_forall_isCharacteristic`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial HopfAlgebra ClassicalLanglands
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement TensorProduct
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X}
  {L : StackLine (bunStack X (hopfGroup k H))} {V : ModuleCat.{u} k} [Module.Invertible k V]
  {i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F))}
  {ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  (S : CharacterSlice i ψ) {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e) {d : ℤ}
  (hd : (BorelTorus.BunFixedTorus.toBase (P := P) (C := X) (F := F)).IsSmoothOfDimension d)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i)))
    ((underlyingPullback (deRhamMap ψ)).app _ e) d coeff)
  {M : HoHalfTwisted L} {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
  {α : K →ₐ[k] End ((onGerbe L).obj M)}
  (hα : ∀ ⦃x : (squareRootGerbe L).obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic)
  (h : ∀ ⦃x : (squareRootGerbe L).obj⦄ (ξ : Covector x), IsConstantCovectorOf α ξ →
    S.chart.Isolates S.value S.index ξ)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hα h in
/-- The twisted restriction of a cohomology module to the chart is exact outside one degree, and in
this degree if and only if the module does not have the covector of the character. -/
theorem exactAt_sliceKoszul_iff_of_isolates (j m : ℤ) :
    haveI := S.chart.smooth
    (S.chart.sliceKoszul S.value_eq_zero
      ((chartCohomology S.chart.point j).obj ((onGerbe L).obj M))).ExactAt m ↔
      m ≠ -S.fibreDim ∨
        ∀ (E : Type u) [Field E] (q : K ⊗[k] (squareRootGerbe L).p.obj S.chart.point →+* E)
          (η : Fin S.dim → E),
          S.chart.coordinates.IsCharacteristic (chartAction α S.chart.coordinates j) q η →
            ∃ l, if 0 < S.chart.weight l then η l ≠ q (algebraMap k _ (S.value l)) else
              q (1 ⊗ₜ S.chart.coordinates.coord l) ≠ 0 := by
  have hY := hasFibreProducts_squareRootGerbe_bunStack L
  rw [← S.card_index, ← Finset.filter_true_of_mem S.weight_le]
  exact exactAt_sliceKoszul_iff hY S.value_eq_zero S.isDualFrame α
    (fun x ξ hξ => isolates_of_isConstantCovectorOf hY hα S.chart h hξ) j m

include hG he hd hcoeff hα h

/-- **The coefficient in one degree** is a Koszul complex on a chart. -/
theorem forall_eq_zero_iff_exactAt (j : ℤ) :
    haveI := S.chart.smooth
    (∀ φ : unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
      (S.chart.sliceKoszul S.value_eq_zero
        ((chartCohomology S.chart.point j).obj ((onGerbe L).obj M))).ExactAt (-S.fibreDim) := by
  refine forall_eq_zero_iff_exactAt_sliceKoszul hG i he hcoeff S.exists_coproduct S.chart
    S.value_eq_zero S.lineValue_eq
      (fun q l hl => (exactAt_sliceKoszul_iff_of_isolates S hα h q l).2 (.inl hl)) ?_
  rw [BunUnipotentPoint.eq_sub_of_isSmoothOfDimension S.chart.bijective_aeval S.exists_coproduct hd,
    Fintype.card_subtype]
  ring

/-- **The coefficient in one degree** is zero if and only if the cohomology modules of the crystal
in this degree do not have the covector of the character. -/
theorem forall_eq_zero_iff_forall_isCharacteristic (j : ℤ) :
    haveI := S.chart.smooth
    (∀ φ : unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
      ∀ (E : Type u) [Field E] (q : K ⊗[k] (squareRootGerbe L).p.obj S.chart.point →+* E)
        (η : Fin S.dim → E),
        S.chart.coordinates.IsCharacteristic (chartAction α S.chart.coordinates j) q η →
          ∃ l, if 0 < S.chart.weight l then η l ≠ q (algebraMap k _ (S.value l)) else
            q (1 ⊗ₜ S.chart.coordinates.coord l) ≠ 0 :=
  (forall_eq_zero_iff_exactAt hG S he hd hcoeff hα h j).trans
    ((exactAt_sliceKoszul_iff_of_isolates S hα h j _).trans (or_iff_right (not_not.2 rfl)))

end SatakeTheory.MainEquivalence

end
