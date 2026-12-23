import Canon.Lemmas.ClassicalLanglands.Koszul.FiniteArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.FiniteKoszul

/-!
# Finitely generated coefficients

Let a noetherian algebra act on a half-twisted crystal.  On a slice around the bundles induced from
a fixed torus bundle, the crystal becomes a complex of modules over the differential operators, and
its coefficient is computed by a Koszul complex.  If the chart isolates the covectors of the
crystal, then this complex has cohomology in one degree only, and there it is finitely generated
over the algebra whenever the modules on the chart are.

## Main results

* `SatakeTheory.MainEquivalence.hasFiniteArrows_of_isolates`: the maps into every translate of the
  crystal, from the object that corepresents the coefficient, are finitely generated.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement Simplicial SSet BunUnipotent
  TensorProduct SatakeTheory.CoarseFunctor DerivedCategory
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartCohomology chartComplex chartRestriction chartAction
  toComplex)
open SatakeTheory.MainEquivalence (onGerbe IsCovectorOf)
open scoped ModuleCat

namespace SatakeTheory.MainEquivalence

attribute [local instance] TensorProduct.Algebra.module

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
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i)))
    ((underlyingPullback (deRhamMap ψ)).app _ e) d coeff)
  {y : HoHalfTwisted L}
  (hy : Nonempty (coyoneda.obj (.op y) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
      coyoneda.obj (.op (unitObject (Prestack.point k)))))
  {M : HoHalfTwisted L} {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
  {α : K →ₐ[k] End ((onGerbe L).obj M)}
  (h : ∀ ⦃x : (squareRootGerbe L).obj⦄ (ξ : Covector x), IsCovectorOf α ξ →
    S.chart.Isolates S.value S.index ξ)

include hG he hcoeff hy h

/-- **Finitely generated coefficients** on a chart that isolates the covectors. -/
theorem hasFiniteArrows_of_isolates {ν : K → (M ⟶ M)} (hν : ∀ r, (onGerbe L).map (ν r) = α r)
    (hfin : haveI := S.chart.smooth
      ∀ i : ℤ, letI := ModuleCat.actionModule (chartAction α S.chart.coordinates i)
        haveI := ModuleCat.isScalarTower_actionModule (chartAction α S.chart.coordinates i)
        haveI := ModuleCat.smulCommClass_actionModule (chartAction α S.chart.coordinates i)
        Module.Finite (K ⊗[k] differentialOperators k ((squareRootGerbe L).p.obj S.chart.point))
          ((chartCohomology S.chart.point i).obj ((onGerbe L).obj M))) (j : ℤ) :
    HasFiniteArrows y fun r => (ν r)⟦j⟧' := by
  have := S.chart.smooth
  have hX := hasFibreProducts_squareRootGerbe_bunStack L
  let p := S.dim - (S.index.filter fun l => S.chart.weight l ≤ 0).card
  have hp : p + (S.index.filter fun l => S.chart.weight l ≤ 0).card = S.dim :=
    Nat.sub_add_cancel ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  let q : ℤ := (Finset.univ.filter fun l => 0 < S.chart.weight l).card - S.dim - d - j
  have h1 := haveSameArrows_chart hG i he hcoeff S.exists_coproduct S.chart S.lineValue_eq hy
    (j := j) (q := q) (by omega)
  have h2 := Koszul.hasFiniteArrows_freeObject _
    (commute_sliceOperator (c := S.chart.coordinates) {l | 0 < S.chart.weight l} S.value)
    (L := (chartComplex S.chart.point).obj ((onGerbe L).obj M))
    (fun r => (chartComplex S.chart.point).map (α r))
    (fun i l hl => Joint.isExactAt_chartCohomology hX S.value_eq_zero S.isDualFrame α h i hp hl)
    (i := - p - q) (q := q) (by omega)
    (Joint.isFiniteAt_chartCohomology hX S.value_eq_zero S.isDualFrame α h _ (hfin _) hp)
  have h3 {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Additive := inferInstance
  have : (chartRestriction S.chart.point).Additive := h3 _
  have : (toComplex S.chart.point).Additive :=
    have := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts (toComplex S.chart.point)
    Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (preservesSmallColimits_halfTwisted_ι L)
  have : (onGerbe L ⋙ chartComplex S.chart.point).Additive :=
    inferInstanceAs ((onGerbe L ⋙ chartRestriction _) ⋙ toComplex S.chart.point).Additive
  refine HasFiniteArrows.of_haveSameArrows (F := onGerbe L ⋙ chartComplex S.chart.point) h1.symm ?_
  simpa only [Functor.comp_map, hν] using h2

end SatakeTheory.MainEquivalence

end
