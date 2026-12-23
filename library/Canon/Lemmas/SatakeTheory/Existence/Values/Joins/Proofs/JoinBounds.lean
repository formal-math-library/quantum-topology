import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.StrataBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.SeparatedValues

/-!
# Bounds at charts for joins of values

The restrictions of all joins of values of a functor of one label to the Beilinson–Drinfeld
Grassmannians satisfy a bound at charts as soon as this holds where the labels are disjoint, for
joins of one value at each label.

## Main results

* `SatakeTheory.LocalHecke.hasChartBound_of_isValueJoin`
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A bound at charts may be raised. -/
theorem HasChartBound.mono {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} {s t : ℤ} {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : HasChartBound P s F) (hst : s ≤ t) : HasChartBound P t F :=
  fun d z hz n hn => h d z hz n (by omega)

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C (twistedIndex k H X)}

include hL hH hA in
/-- **The restrictions of joins of values to the Grassmannians satisfy a bound at charts** if this
holds where the labels are disjoint, for joins of one value at each label. -/
theorem hasChartBound_of_isValueJoin (h : ∀ {l : ℕ} (W : Fin (l + 1) → C),
      ∃ (o : Equiv.Perm (Fin (l + 1))) (N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
        (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l))),
        F.IsValueJoin W (joinSteps l o) (HomotopyCategory.mk N) ∧
          HasChartBound (disjointGrassmannian k H X l) (l + 1) ((ClassicalPrestack.dmodPullback
            (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N.1 hN)))
    {n p : ℕ} {V : Fin p → C} {f : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))) :
    HasChartBound (grassmannianGerbe k H X n) (n + 1) (grassmannianRestriction M.1 hM) := by
  have hP := hasTuples_automorphicFamily hH hA
  refine hasChartBound_of_identifyLabels hL hH hA hM fun {l q} hq => ?_
  obtain ⟨z, θ, hθ⟩ := hP.hasImages (identifyLabels q hq) (HomotopyCategory.mk M) hJ.obj_eq
  obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective z
  have hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l)) :=
    ComposableArrows.ext₀ (IsHomLift.codomain_eq (twistedIndex k H X) (identifyLabels q hq) θ)
  refine ⟨N, hN, θ, hθ, ?_⟩
  obtain ⟨y, ζ, hζ⟩ := hP.hasImages (separateLabels l) (HomotopyCategory.mk N)
    (IsHomLift.codomain_eq (twistedIndex k H X) (identifyLabels q hq) θ)
  have hN' : F.IsValueJoin V (f ≫ identifyLabels q hq) (HomotopyCategory.mk N) := by
    obtain ⟨T, a, hT, ha⟩ := hJ
    exact ⟨T, a ≫ θ, hT, isStronglyCocartesian_comp ha hθ rfl⟩
  obtain ⟨W, hW⟩ := hN'.exists_separate hP hζ
  obtain ⟨o, T, hT, hTW, hb⟩ := h W
  obtain ⟨ζ', hζ'⟩ := hW hTW
  have e := sheafClass_disjointGrassmannian_eq hL hH hA hζ' hζ hT hN
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (e.trans (pullbackClass_sheafClass _ _)))
  refine (hb.of_retract i.symm.retract).mono ?_
  have := Fintype.card_le_of_surjective q hq
  simp only [Fintype.card_fin] at this
  omega

end LocalHecke

end SatakeTheory
