/-
The universal R-matrix of the h-adic quantum group with a parameter for each component, and its
antipode; the structure maps of a constant family of parameters.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix
import Canon.Lemmas.QuantumGroup.UhComp.Antipode
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.DrinfeldGroupLike

/-!
# The universal R-matrix of `UhComp.ofSeries` and the antipode

* `QuantumGroup.UhComp.ofSeries.isUniversalRMatrix_rMatrixOp_of_isUnit`: for a family of constant
  units and a reduced word of the longest element, the product of the R-matrices of the components
  is a universal R-matrix, over every commutative `ℚ`-algebra.
* `QuantumGroup.UhComp.ofSeries.completionLinearMap_map_antipode_rMatrixOp`: it is fixed by
  `S ⊗̂ S`.
* `QuantumGroup.UhComp.ofSeries.comul_const`, `QuantumGroup.UhComp.ofSeries.counit_const`,
  `QuantumGroup.UhComp.ofSeries.antipode_const`: for a constant family the structure maps are those
  of `UhB`.
-/

open PowerSeries

namespace QuantumGroup.UhComp.ofSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

section Universal

variable [Fintype I] [DecidableEq I] (t : C.Component → k⟦X⟧)

/-- For a family of constant units and a reduced word of the longest element, the product of the
R-matrices of the components is a universal R-matrix, over every commutative `ℚ`-algebra. -/
theorem isUniversalRMatrix_rMatrixOp_of_isUnit (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (ht : ∀ κ, ∃ c : k, IsUnit c ∧ t κ = PowerSeries.C c) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp.ofSeries k C t hC w) :=
  isUniversalRMatrix_rMatrixOp k C t hC w fun κ => by
    obtain ⟨c, hc, h⟩ := ht κ
    rw [h]
    exact UhB.isUniversalRMatrix_rMatrixOp_C k C hC hc hw

/-- `(S ⊗̂ S) R = R` for the universal R-matrix of a family of constant units. -/
theorem completionLinearMap_map_antipode_rMatrixOp (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (ht : ∀ κ, ∃ c : k, IsUnit c ∧ t κ = PowerSeries.C c) :
    Hadic.completionLinearMap k (TensorProduct.map (antipode k C t) (antipode k C t))
        (rMatrixOp.ofSeries k C t hC w) = rMatrixOp.ofSeries k C t hC w :=
  (isUniversalRMatrix_rMatrixOp_of_isUnit k C t hC hw ht).completionLinearMap_map_antipode k
    (isAntipode_antipode k C t)

end Universal

section Const

variable (τ : k⟦X⟧)

/-- For a constant family the element `K_i` is that of `UhB`. -/
theorem K_const (i : I) :
    ((K k C (fun _ => τ) i : (ofSeries k C fun _ => τ)ˣ) : ofSeries k C fun _ => τ) =
      ((UhB.K k C τ i : (UhB k C τ)ˣ) : UhB k C τ) :=
  rfl

/-- For a constant family the element `K_i⁻¹` is that of `UhB`. -/
theorem K_inv_const (i : I) :
    (((K k C (fun _ => τ) i)⁻¹ : (ofSeries k C fun _ => τ)ˣ) : ofSeries k C fun _ => τ) =
      (((UhB.K k C τ i)⁻¹ : (UhB k C τ)ˣ) : UhB k C τ) :=
  rfl

/-- For a constant family of parameters the coproduct is that of `UhB`. -/
theorem comul_const : comul k C (fun _ => τ) = UhB.comul k C τ :=
  UhB.hom_ext (fun i => (comul_E k C _ i).trans (UhB.comul_E k C τ i).symm)
    (fun i => (comul_F k C _ i).trans (UhB.comul_F k C τ i).symm)
    fun i => (comul_H k C _ i).trans (UhB.comul_H k C τ i).symm

/-- For a constant family of parameters the counit is that of `UhB`. -/
theorem counit_const : counit k C (fun _ => τ) = UhB.counit k C τ :=
  UhB.hom_ext (fun i => (counit_E k C _ i).trans (UhB.counit_E k C τ i).symm)
    (fun i => (counit_F k C _ i).trans (UhB.counit_F k C τ i).symm)
    fun i => (counit_H k C _ i).trans (UhB.counit_H k C τ i).symm

/-- For a constant family of parameters the antipode is that of `UhB`. -/
theorem antipode_const : antipode k C (fun _ => τ) = UhB.antipode k C τ := by
  have h : antipodeHom k C (fun _ => τ) = UhB.antipodeHom k C τ :=
    UhB.hom_ext
      (fun i => (lift_E (antipodeE k C fun _ => τ) _ _ (antipode_relations k C fun _ => τ) i).trans
        (UhB.lift_E _ _ _ (UhB.antipode_relations k C τ) i).symm)
      (fun i => (lift_F (antipodeE k C fun _ => τ) _ _ (antipode_relations k C fun _ => τ) i).trans
        (UhB.lift_F _ _ _ (UhB.antipode_relations k C τ) i).symm)
      fun i => (lift_H (antipodeE k C fun _ => τ) _ _ (antipode_relations k C fun _ => τ) i).trans
        (UhB.lift_H _ _ _ (UhB.antipode_relations k C τ) i).symm
  exact congrArg (fun f : UhB k C τ →ₐ[k⟦X⟧] (UhB k C τ)ᵐᵒᵖ =>
    (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ f.toLinearMap) h

end Const

end QuantumGroup.UhComp.ofSeries
