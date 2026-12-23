import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.MovedFrame

/-!
# Frames moved at a point of the second chart

Let a torus bundle on a curve be glued on two charts by a point of the torus. We multiply this point
by a cocharacter of a coordinate at a point of the curve off the first chart. This changes the
divisor of a split pair at this point. If the cocharacter is not negative on a character, then the
line of this character has fewer trivial cocycles.

## Main results

* `SatakeTheory.MainEquivalence.exists_zeros_eq_zero`: a split pair has no zeros at some point.
* `LanglandsStatement.TorusFrame.IsPair.movePoint`: the split pairs of the changed bundle.
* `LanglandsStatement.TorusFrame.coboundaries_movePoint_le`: its trivial cocycles.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)
open SatakeTheory.MainEquivalence (IsChartCoordinate RootPair movePoint)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ ι Y : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {C : TwoChartCover X.hom} {τ : C.toTwoChartCurve.Aˣ}

namespace SatakeTheory.MainEquivalence

/-- **A split pair has no zeros at some point.** -/
theorem exists_zeros_eq_zero [CharZero k] [Finite ι] (p : RootPair X D b) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      ∀ i, p.zeros i (FunctionField.place x) = 0 := by
  have := infinite_place (k := k) (K := FunctionField X)
  have h : (⋃ i, {y | p.zeros i y ≠ 0}).Finite := Set.finite_iUnion fun i =>
    ((finite_setOf_formOrder_ne_zero (p.form i)).union p.divisor.hasFiniteSupport).subset
      fun y hy => by
        by_contra h
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Function.mem_support] at h
        exact hy (by simp [SplitPair.zeros, h.1, h.2])
  obtain ⟨y, hy⟩ := h.infinite_compl.nonempty
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
  exact ⟨x, by simpa using hy⟩

/-- A coordinate at a point off the first chart is a function on the second chart. -/
theorem IsChartCoordinate.exists_eq (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ) :
    ∃ a, C.toTwoChartCurve.i₁ a = τ := by
  have hψ := isFunctionField_ofOverlap C
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain ⟨b, hb⟩ := (hψ.mem_range_iff₁ (FunctionField.ofOverlap C (1 ⊗ₜ τ.1))).2 fun y hy => by
    by_cases h : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring
    · exact (hψ.mem_range_iff _).1 ⟨_, rfl⟩ y h hy
    have hτ' : FunctionField.ofOverlap C (1 ⊗ₜ τ.1) ≠ 0 :=
      ((τ.isUnit.map Algebra.TensorProduct.includeRight).map (FunctionField.ofOverlap C)).ne_zero
    refine (mem_ring_iff _ hτ').2 ?_
    by_cases hx : y = FunctionField.place x
    · rw [hx, hτ.eq_ofGerm, FunctionField.ord_ofGerm ht]
      exact zero_le_one
    · exact (hτ.ord_eq_zero h hx).ge
  have h (b) : C.toTwoChartCurve.i₁ (Algebra.TensorProduct.lid k _ b) =
      Algebra.TensorProduct.lid k _ (C.toTwoChartCurve.res₁ k b) := by
    induction b with
    | zero => simp
    | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
    | tmul r a => simp
  exact ⟨_, (h b).trans ((congrArg (Algebra.TensorProduct.lid k _) (hψ.injective hb)).trans
    (one_smul k _))⟩

/-- **The orders of a changed point of a torus** off the first chart. -/
theorem IsChartCoordinate.ord_movePoint (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ)
    (γ : Multiplicative Λ →* C.toTwoChartCurve.A) (κ : Λ →+ ℤ) {y : Place k (FunctionField X)}
    (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring) (m : Λ) :
    ord y (FunctionField.ofOverlap C (1 ⊗ₜ movePoint γ τ κ (ofAdd m))) =
      ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd m))) +
        Finsupp.single (FunctionField.place x) κ y m := by
  let ψ : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    (FunctionField.ofOverlap C).comp Algebra.TensorProduct.includeRight
  have h : ψ (movePoint γ τ κ (ofAdd m)) = ψ (γ (ofAdd m)) * ψ τ ^ κ m := by
    refine (map_mul ψ _ _).trans (congrArg (_ * ·) ?_)
    exact (congrArg Units.val (map_zpow (Units.map (ψ : C.toTwoChartCurve.A →* FunctionField X))
      τ (κ m))).trans (Units.val_zpow_eq_zpow_val _ _)
  refine (congrArg (ord y) h).trans ?_
  rw [ord_mul _ (((Group.isUnit (ofAdd m)).map γ).map ψ).ne_zero
    (zpow_ne_zero _ (τ.isUnit.map ψ).ne_zero), ord_zpow]
  refine congrArg (ord y (ψ (γ (ofAdd m))) + ·) ?_
  by_cases hx : y = FunctionField.place x
  · rw [hx, Finsupp.single_eq_same]
    refine Eq.trans (congrArg (κ m * ·) ?_) (mul_one _)
    exact (congrArg _ hτ.eq_ofGerm).trans (FunctionField.ord_ofGerm ht)
  · rw [Finsupp.single_eq_of_ne hx]
    exact (congrArg (_ * ·) (hτ.ord_eq_zero hy hx)).trans (mul_zero _)

end SatakeTheory.MainEquivalence

namespace LanglandsStatement.TorusFrame

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {γ : Multiplicative Λ →* C.toTwoChartCurve.A} {κ : Λ →+ ℤ}

/-- **The split pairs of a bundle changed at a point** differ in the divisor at this point. -/
theorem IsPair.movePoint [CharZero k] [Algebra.FiniteType k H]
    {l : ι → Module.Dual k C.toTwoChartCurve.A} {p q : RootPair X D b}
    (h : (ofPoint P C γ).IsPair l p) (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ)
    (hq : q.divisor = p.divisor - .single (FunctionField.place x) κ) (hq' : q.form = p.form) :
    (ofPoint P C (movePoint γ τ κ)).IsPair l q where
  divisor_eq_zero {y} hy := by
    have hx : y ≠ FunctionField.place x := by
      rintro rfl
      exact hτ.notMem ((SatakeTheory.MainEquivalence.coord_mem_ring_iff C x).1.1 hy)
    rw [hq, Finsupp.sub_apply, Finsupp.single_eq_of_ne hx, sub_zero]
    exact h.divisor_eq_zero hy
  divisor_eq {y} hy m := by
    refine Eq.trans ?_ (congrArg Neg.neg (hτ.ord_movePoint ht γ κ hy m).symm)
    rw [neg_add, hq, Finsupp.sub_apply, AddMonoidHom.sub_apply, h.divisor_eq hy m, sub_eq_add_neg]
    rfl
  eq_finsum i a := hq' ▸ h.eq_finsum i a

/-- **The first cohomology grows**: there are fewer trivial cocycles of the line of a character that
is not negative on the cocharacter. -/
theorem coboundaries_movePoint_le (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ) {α : Λ}
    (hα : 0 ≤ κ α) :
    (ofPoint P C (movePoint γ τ κ)).coboundaries α ≤ (ofPoint P C γ).coboundaries α := by
  obtain ⟨c, hc⟩ := hτ.exists_eq ht
  refine sup_le_sup_left ?_ _
  rintro _ ⟨a : C.toTwoChartCurve.A₁, rfl⟩
  refine ⟨c ^ (κ α).toNat * a, ?_⟩
  change γ (ofAdd α) * C.toTwoChartCurve.i₁ (c ^ (κ α).toNat * a) =
    γ (ofAdd α) * (τ ^ κ α : C.toTwoChartCurve.Aˣ) * C.toTwoChartCurve.i₁ a
  rw [map_mul, map_pow, hc, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    Int.toNat_of_nonneg hα]

end LanglandsStatement.TorusFrame
