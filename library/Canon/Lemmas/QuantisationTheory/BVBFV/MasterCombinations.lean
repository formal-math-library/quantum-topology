/-
The operator of the master equation as a finite combination of values.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleFormalImage

/-!
# Finite combinations

The operator of the master equation is a finite combination of values up to each order.

## Main results

* `QuantisationTheory.BVBFV.hasCombinations_boundaryOperator`
* `QuantisationTheory.BVBFV.hasCombinations_masterOperator`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Combinations

variable {W : GradedSpace.{0}}

/-- The value at a longer list is a combination. -/
theorem isCombination_insertion {P : List W.Point → Prop}
    {Φ : (List W.Point → StateRing) → StateRing} (h : IsCombination P Φ) (x : W.Point) :
    IsCombination (fun _ => True) fun g => Φ (insertion x g) := by
  obtain ⟨q, -, hq⟩ := h
  refine ⟨q.map fun c => (c.1, x :: c.2), fun _ _ => trivial, fun g => ?_⟩
  simp [hq, listKernelValue, insertion, Function.comp_def]

/-- A value is a combination. -/
theorem isCombination_apply (m : List W.Point) :
    IsCombination (fun _ => True) fun g : List W.Point → StateRing => g m :=
  ⟨[(1, m)], fun _ _ => trivial, fun g => by simp [listKernelValue]⟩

/-- A derivation is a combination of values. -/
theorem isCombination_derivation_apply {d : ℤ} (L : GradedMap W W d) (l : List W.Point) :
    IsCombination (fun _ => True) fun g : List W.Point → StateRing => derivation L g l := by
  induction l with
  | nil => exact ⟨[], fun _ _ => trivial, fun g => by simp [listKernelValue]⟩
  | cons x l ih =>
    have h := (IsCombination.list_sum (L.apply x)
      fun y _ => isCombination_apply (y :: l)).add
      ((isCombination_insertion ih x).const_mul (koszulSign StateRing d (W.degree x.1)))
    simpa only [derivation_cons] using h

/-- The operator of a collapsing field is a combination of values. -/
theorem isCombination_collapseField_apply (κ : List W.Point → List (StateRing × List W.Point))
    (l : List W.Point) :
    IsCombination (fun _ => True) fun g : List W.Point → StateRing => collapseField κ g l :=
  IsCombination.list_sum (splits StateRing l) fun s _ =>
    ((IsCombination.listKernelValue (P := fun _ => True) (κ s.1)
      fun c _ => isCombination_apply (c.2 ++ s.2.1)).const_mul s.2.2)

end Combinations

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The boundary operator is a finite combination up to each order.** -/
theorem hasCombinations_boundaryOperator (hn : n ≠ 0) (hA : IsClopen G.aPart) :
    HasCombinations (boundaryOperator V G oN) := by
  intro K l
  obtain ⟨q, -, hq⟩ := ((isCombination_derivation_apply (boundaryMap G hA) l).const_mul
    (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)).add
      (isCombination_collapseField_apply (operatorKernel V G oN K) l)
  exact ⟨q, fun F j hj => (agreeUpTo_boundaryOperator G hA V hn oN K F l j hj).trans
    (congrArg (PowerSeries.coeff j) (hq F))⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The operator of the master equation is a finite combination up to each order.** -/
theorem hasCombinations_masterOperator (hn : n ≠ 0) (hA : IsClopen G.aPart) :
    HasCombinations (masterOperator V G oN) := by
  intro K l
  obtain ⟨q, -, hq⟩ := (IsCombination.list_sum (P := fun _ => True)
      (((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset G.Res)).toList) fun ir _ =>
        (isCombination_apply
          (residualPoint G false ir.1 ir.2 :: residualPoint G true ir.1 ir.2 :: l)).const_mul
            (koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg ir.2 : ℤ))))).const_mul
      (constantCoefficient 1 2)
  obtain ⟨q', hq'⟩ := hasCombinations_boundaryOperator (V := V) oN hn hA K l
  refine ⟨q ++ q', fun F j hj => ?_⟩
  rw [masterOperator, Pi.add_apply, map_add, hq' F j hj, listKernelValue_append, map_add, ← hq F]
  simp only [residualLaplacian, Finset.sum_map_toList, Finset.sum_product]

end QuantisationTheory.BVBFV
