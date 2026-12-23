/-
The ribbon structure of the quantum group of a simple Lie algebra does not depend on choices.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.QuantumGroup.UhDrinfeldJimboRibbon

/-!
# The ribbon structure does not depend on choices

The universal R-matrix and the ribbon element of `U_h(𝔤)`, normalised by the Killing form, are
given along a reduced word of the longest element of the Weyl group and through a simple root. They
are the same for all words and all roots.

## Main results

* `QuantumGroup.UhB.heq_drinfeldJimboRibbon_of_isLongestWord`
-/

namespace QuantumGroup.UhB

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsSimple K 𝔤]
  {𝔥 : LieSubalgebra K 𝔤}

/-- **The ribbon quantum group is well defined.** The universal R-matrix and the ribbon element
along a reduced word `w`, normalised at the root `i`, are those along `w'`, normalised at `j`. -/
theorem heq_drinfeldJimboRibbon_of_isLongestWord (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') (i j : I) :
    HEq (drinfeldJimboRibbon b C hb hC hC' w hw i).1
      (drinfeldJimboRibbon b C hb hC hC' w' hw' j).1 := by
  let pair (t : PowerSeries K) (R : Hadic.completedTensor K (UhB K C t) (UhB K C t)) :
      Hadic.completedTensor K (UhB K C t) (UhB K C t) × UhB K C t :=
    (R, Hadic.ribbonFormula K (antipode K C t) R (rootK K C t (-C.twoRho)))
  have word : pair _ (rMatrixOp K C (killingParameter b C i) hC w) =
      pair _ (rMatrixOp K C _ hC w') :=
    congrArg _ (rMatrixOp_C_eq_of_isLongestWord K C hC
      (KillingRibbon.inv_d_mul_killingForm_ne_zero b C i).isUnit hw hw')
  have index {s t : PowerSeries K} (h : s = t) :
      HEq (pair s (rMatrixOp K C s hC w')) (pair t (rMatrixOp K C t hC w')) := by
    subst h
    rfl
  exact (heq_of_eq word).trans
    (index (congrArg (fun c : K => PowerSeries.C c⁻¹)
      (KillingRibbon.d_mul_killingForm_eq b C hb hC' j i)))

end QuantumGroup.UhB
