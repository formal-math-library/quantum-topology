/-
The ribbon element of the h-adic quantum group of type A₁ in its presentation by components.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixHopf
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.Hadic.BalancedRibbon
import Canon.Hadic.Core

/-!
# The ribbon element in type `A₁`

For the Cartan datum of type `A₁` and the constant family `1/2`, the sum `∑ S(R₁) K⁻¹ R₂` of the
universal R-matrix of `UhComp.ofSeries` is a ribbon element: `K⁻¹ = K_{-2ρ}` is the balanced
group-like element.

* `QuantumGroup.UhComp.ofSeries.isRibbonElement_ribbonElement_typeA_one`
-/

open PowerSeries

namespace QuantumGroup.UhComp.ofSeries

open UhB (halfParameter)

/-- In `U_h(𝔰𝔩₂)` at `v = e^{h/2}`, over a field of characteristic zero, the sum
`∑ S(R₁) K⁻¹ R₂` of the universal R-matrix is a ribbon element. -/
theorem isRibbonElement_ribbonElement_halfParameter (k : Type*) [Field k] [Algebra ℚ k]
    (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.IsRibbonElement k (UhB.comul k (CartanDatum.typeA 1) (halfParameter k))
      (UhB.counit k (CartanDatum.typeA 1) (halfParameter k))
      (UhB.antipode k (CartanDatum.typeA 1) (halfParameter k))
      (UhB.rMatrixOp k (CartanDatum.typeA 1) (halfParameter k) hC [0])
      (Hadic.ribbonFormula k (UhB.antipode k (CartanDatum.typeA 1) (halfParameter k))
        (UhB.rMatrixOp k (CartanDatum.typeA 1) (halfParameter k) hC [0])
        (((UhB.K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
            (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k))) := by
  have hS := UhB.isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)
  have hR : Hadic.IsUniversalRMatrix k (UhB.comul k (CartanDatum.typeA 1) (halfParameter k))
      (UhB.rMatrixOp k (CartanDatum.typeA 1) (halfParameter k) hC [0]) :=
    UhB.isUniversalRMatrix_rMatrixOp_C k (CartanDatum.typeA 1) _
      ((isUnit_iff_ne_zero.2 (by norm_num : (1 / 2 : ℚ) ≠ 0)).map (algebraMap ℚ k))
      CartanDatum.isLongestWord_typeA_one
  have hbal := UhB.K_inv_mul_typeA_one k (halfParameter k)
  have hu := hbal (Hadic.drinfeldElement k (UhB.antipode k (CartanDatum.typeA 1) (halfParameter k))
    (UhB.rMatrixOp k (CartanDatum.typeA 1) (halfParameter k) hC [0]))
  rw [hR.antipode_antipode_drinfeldElement k hS] at hu
  have hKu := (Commute.units_inv_left_iff.mp hu).eq
  have hlift := hS.completionLinearLift_antipode_mul_mul k hbal
    (UhB.rMatrixOp k (CartanDatum.typeA 1) (halfParameter k) hC [0])
  rw [show Hadic.ribbonFormula k (UhB.antipode k (CartanDatum.typeA 1) (halfParameter k)) _ _ = _
    from hlift]
  refine hR.isRibbonElement_antipode_drinfeldElement_mul k hS (Units.isUnit _)
    (UhB.comul_K_inv k _ _ 0) hbal ?_
  rw [UhB.antipode_drinfeldElement_typeA_one, ← hKu]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← hKu, Units.inv_mul_cancel_left]


/-- In type `A₁` at the constant `1/2`, over a field of characteristic zero, the sum
`∑ S(R₁) K⁻¹ R₂` of the universal R-matrix along the one-letter word is a ribbon element. -/
theorem isRibbonElement_ribbonElement_typeA_one (k : Type*) [Field k] [Algebra ℚ k]
    (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.IsRibbonElement k (comul k (CartanDatum.typeA 1) fun _ => halfParameter k)
      (counit k (CartanDatum.typeA 1) fun _ => halfParameter k)
      (antipode k (CartanDatum.typeA 1) fun _ => halfParameter k)
      (rMatrixOp.ofSeries k (CartanDatum.typeA 1) (fun _ => halfParameter k) hC [0])
      (Hadic.ribbonFormula k (antipode k (CartanDatum.typeA 1) fun _ => halfParameter k)
        (rMatrixOp.ofSeries k (CartanDatum.typeA 1) (fun _ => halfParameter k) hC [0])
        (((K k (CartanDatum.typeA 1) (fun _ => halfParameter k) 0)⁻¹ :
            (ofSeries k (CartanDatum.typeA 1) fun _ => halfParameter k)ˣ) :
          ofSeries k (CartanDatum.typeA 1) fun _ => halfParameter k)) := by
  rw [comul_const, counit_const, antipode_const, K_inv_const, rMatrixOp_const]
  exact isRibbonElement_ribbonElement_halfParameter k hC

end QuantumGroup.UhComp.ofSeries
